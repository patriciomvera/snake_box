import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2693024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 57349) (lf 57349)) (lf 55528894341157) (lf 12101532526851584983048) (lf 127008828350631)) (node (node (lf 92919001325701) (lf 3342703) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 101553901283135817486237712) (lf 131957436235950)) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (lf 8120705077) (lf 16711950549) (lf 16980599003)) (node (node (lf 51129505521677) (lf 117661166649416) (lf 51129505521677) (lf 51129505521677)) (lf 35738356260913) (lf 6510338135) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 7315529805) (lf 66527500754985)) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (lf 8781505959783715618958) (lf 8855446076609772716176) (lf 1153054011731837136)) (node (node (lf 7822230218758660702340) (lf 116558836432926) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550824091) (lf 6376104027) (lf 141304224653501)) (node (node (lf 86441664369572614550798358) (lf 126458199326806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1613893) (lf 1008928926708908190) (lf 3326235))) (node (node (node (lf 4764917767) (lf 3277149) (lf 4764917767) (lf 4764917767)) (lf 792726454291169416) (lf 5436465223) (lf 62129722662957)) (node (node (lf 82209907429028706310520840) (lf 3539327) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132504104607919) (lf 1531270608053633044) (lf 13651140118577370775602)) (node (node (lf 963857191810515078) (lf 136350717116456) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723570745373) (lf 68725987057749) (lf 14093861976347205419070)) (node (node (lf 53328528793625) (lf 138554572243056) (lf 53328528793625) (lf 53328528793625)) (lf 1026932878649892996) (lf 17248821457) (lf 3244331))) (node (node (node (lf 40133315338245) (lf 3424613) (lf 40133315338245) (lf 40133315338245)) (lf 7315267629) (lf 14966972559) (lf 1080994217999302828)) (node (node (lf 7748434236364146507923) (lf 86871619387416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 14430134471) (lf 974935)) (node (node (lf 720660063086346376) (lf 1835104) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100905971869) (lf 123709890928797) (lf 3195139)) (node (lf 123705863954585) (lf 127007083520135) (lf 13134568226422339960868) (lf 3211583)))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 14027399365) (lf 1071983720075411622)) (node (node (lf 110512261177481) (lf 3457393) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 132506252353743) (lf 62129856946225)) (node (node (lf 117110136283283) (lf 116558702215196) (lf 117110136283283) (lf 117110136283283)) (lf 4362412057) (lf 16711852185) (lf 2072701)) (node (node (lf 103914386137229) (lf 131954818023496) (lf 103914386137229) (lf 103914386137229)) (lf 11806208975238779502624) (lf 6510338079) (lf 3326229))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 100344827939109294114897932) (lf 62129454227497)) (node (node (lf 9961593105863934074886) (lf 3375485) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 26941055115281) (lf 5704933395) (lf 1153054011731607728)) (node (node (lf 47830433718279) (lf 126454441230366) (lf 47830433718279) (lf 47830433718279)) (lf 35738222026805) (lf 16846135515) (lf 1153060609606910140)) (node (node (lf 105014032031887) (lf 126458870415456) (lf 105014032031887) (lf 105014032031887)) (lf 46734143692805) (lf 53332690051105) (lf 3244321))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (lf 96768365985928) (lf 7449731143) (lf 68726792429613)) (node (node (lf 7674638256168252850316) (lf 98965710602256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833321) (lf 14832803989) (lf 2056419)) (node (node (lf 2214797335) (lf 116560312827956) (lf 2214797335) (lf 2214797335)) (lf 139101174472891) (lf 68725987057693) (lf 141304224686305)) (node (lf 53328528777241) (lf 56630151028807) (lf 6913040483) (lf 3178801))) (node (node (node (lf 40134926016521) (lf 3408231) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 53331750412361) (lf 7584211047)) (node (node (lf 46731190509587) (lf 105563317338136) (lf 46731190509587) (lf 46731190509587)) (lf 29140480991253) (lf 9076798001593970114710) (lf 16577781975)) (node (node (lf 120407194837147) (lf 2031736) (lf 120407194837147) (lf 120407194837147)) (lf 1564735) (lf 139103053717661) (lf 3293443)) (node (lf 106113677893785) (lf 127008023044231) (lf 129757741858980) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3260747) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 181425459019852) (lf 62129454243941)) (node (node (lf 7379454317793297612932) (lf 3391859) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879702671) (lf 132506252353741) (lf 13577312605488510992432)) (node (node (lf 99516071190661) (lf 126454307012636) (lf 99516071190661) (lf 99516071190661)) (lf 1405189057927249944) (lf 16711753881) (lf 1711436586065690684)) (node (node (lf 8117414157133615939732) (lf 123159530176596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 141300197728433) (lf 52232641437727) (lf 3293463))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (lf 126455515504774) (lf 14027432077) (lf 66528037642313)) (node (node (lf 96217938927759) (lf 3506557) (lf 96217938927759) (lf 96217938927759)) (lf 62125695639569) (lf 14295916691) (lf 974931)) (node (node (lf 10256777027746147745798) (lf 1376296) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 68723570860061) (lf 1810525) (lf 8255299679)) (node (node (lf 8191210140627843104910) (lf 126459138850916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 11953940561512800755716) (lf 1585320401457348640) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 100949364644900102929432590) (lf 139104396091621)) (node (node (lf 1543675923) (lf 116557896908816) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 1761367) (lf 1859763)) (node (node (lf 2214797321) (lf 126455917625396) (lf 2214797321) (lf 2214797321)) (lf 106115557138605) (lf 68725718491165) (lf 141303956250817)) (node (lf 53330676293657) (lf 56630687948871) (lf 1876069) (lf 3309875))) (node (node (node (lf 92918464454791) (lf 3260777) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 53331750395977) (lf 7584210991)) (node (node (lf 46730922074117) (lf 123155503644696) (lf 46730922074117) (lf 46730922074117)) (lf 103915996995749) (lf 14430150809) (lf 17249018103)) (node (node (lf 981886983952629915) (lf 117660629778496) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228341791) (lf 9298167940976811344028) (lf 3416479)) (node (lf 106113677861009) (lf 1035945575865442438) (lf 1892455) (lf 3522881)))) (node (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (lf 810742502202318980) (lf 14631420108) (lf 66528037642343)) (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 132506252353681) (lf 141303419363565)) (node (node (lf 117108525670533) (lf 98966650126366) (lf 117108525670533) (lf 117108525670533)) (lf 12685107355) (lf 1117010369560772760) (lf 1711436585126035516)) (node (node (lf 34636831121435) (lf 136353669906516) (lf 34636831121435) (lf 34636831121435)) (lf 1153027620231151776) (lf 122610245099679) (lf 3522841))) (node (node (node (lf 1543577607) (lf 3359067) (lf 1543577607) (lf 1543577607)) (lf 89464347790445215167578120) (lf 15906611405) (lf 108807751488355205487820840)) (node (node (lf 927837190414786694) (lf 3408255) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783081) (lf 51132995625029) (lf 1007667)) (node (node (lf 118208171548823) (lf 123156577386536) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311901) (lf 68725718605909) (lf 1720442135784570942)) (node (node (lf 18144022470681) (lf 131956831289446) (lf 18144022470681) (lf 18144022470681)) (lf 125907571875973) (lf 15101321377) (lf 3326247))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 14966972615) (lf 139104396091565)) (node (node (lf 10134659219) (lf 131951059927056) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 12618104422856248672278) (lf 991351)) (node (node (lf 10268893321) (lf 1572928) (lf 10268893321) (lf 10268893321)) (lf 139101174472877) (lf 139103322218715) (lf 1157563658807279808)) (node (lf 88521357631633) (lf 12027736550504854511622) (lf 13134568226422340206660) (lf 3506485))) (node (node (node (lf 110512261111943) (lf 3211631) (lf 110512261111943) (lf 110512261111943)) (lf 15906349229) (lf 62128917192777) (lf 132507192058063)) (node (node (lf 46732801187861) (lf 136349643374616) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 16711868617) (lf 8389615707)) (node (node (lf 33537319477275) (lf 131954281152576) (lf 33537319477275) (lf 33537319477275)) (lf 106115691307167) (lf 53332690034775) (lf 3522821)) (node (lf 8265006124671490523280) (lf 57729796874311) (lf 108203214782563847118798918) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3408201) (lf 155653) (lf 155653)) (lf 55528357404677) (lf 12101532530700077023240) (lf 131407143297191)) (node (node (lf 110512261111941) (lf 3375473) (lf 110512261111941) (lf 110512261111941)) (lf 4228259887) (lf 101553901350691461298487312) (lf 131957436039342)) (node (node (lf 117108257235091) (lf 1277980) (lf 117108257235091) (lf 117108257235091)) (lf 3557105689) (lf 15101239449) (lf 16980598971)) (node (node (lf 85837127663781805736230924) (lf 123158724870216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356260897) (lf 53332690001951) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (lf 56628003266567) (lf 6241755205) (lf 57731273269289)) (node (node (lf 918828891648401540) (lf 3539321) (lf 918828891648401540) (lf 918828891648401540)) (lf 1450033) (lf 1728595) (lf 1153054011731837104)) (node (node (lf 1237015) (lf 117658348077086) (lf 1237015) (lf 1237015)) (lf 16845856923) (lf 8255152219) (lf 141304224522429)) (node (node (lf 86441664369572614550798350) (lf 131955757547606) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 46734412161093) (lf 1008928926440472734) (lf 3522845))) (node (node (node (lf 4765048839) (lf 3342685) (lf 4765048839) (lf 4765048839)) (lf 96768366002340) (lf 6376005711) (lf 68727060930637)) (node (node (lf 6493974569610265067656) (lf 83572547584016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849681) (lf 12544200348022960848916) (lf 2056439)) (node (node (lf 1253401) (lf 1474612) (lf 1253401) (lf 1253401)) (lf 95507501207548606221221916) (lf 53332555767837) (lf 141304224751857)) (node (node (lf 53328528793617) (lf 138555109113976) (lf 53328528793617) (lf 53328528793617)) (lf 1026937276964839556) (lf 17248821409) (lf 3260715))) (node (node (node (lf 40133852209157) (lf 3457381) (lf 40133852209157) (lf 40133852209157)) (lf 4094009381) (lf 16040714383) (lf 1135039063399170220)) (node (node (lf 1220629) (lf 92369177608216) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 14967038151) (lf 7986798679)) (node (node (lf 10404369013426366930962) (lf 1867876) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905906333) (lf 139103322218701) (lf 3227907)) (node (lf 106113677910161) (lf 127008023109831) (lf 130307497681061) (lf 3244351)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 13490495625) (lf 1108012517094375590)) (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 132505178595473) (lf 62129856913489)) (node (node (lf 86321931657349) (lf 117658213859356) (lf 86321931657349) (lf 86321931657349)) (lf 8120705065) (lf 16711950537) (lf 68727732019293)) (node (node (lf 121506572181645) (lf 136352864600136) (lf 121506572181645) (lf 121506572181645)) (lf 141300197744829) (lf 6376087639) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 14027432133) (lf 66527500738633)) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605713) (lf 6107619411) (lf 1153054011597390000)) (node (node (lf 47830836371475) (lf 131951999451166) (lf 47830836371475) (lf 47830836371475)) (lf 68723839311931) (lf 14832853147) (lf 1153060609606779068)) (node (node (lf 7010483411371519295630) (lf 131956428636256) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 55530236715013) (lf 53332689952801) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (lf 385069) (lf 5302181903) (lf 13429734148748914294828)) (node (node (lf 7674638256168252850312) (lf 1179664) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 14295802005) (lf 2056403)) (node (node (lf 1677910025) (lf 117659824472116) (lf 1677910025) (lf 1677910025)) (lf 103916399665309) (lf 68725718556749) (lf 141304224686273)) (node (lf 53328528777233) (lf 56630687899719) (lf 194620404039779) (lf 3211569))) (node (node (node (lf 40134926082057) (lf 3424615) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 62127843434569) (lf 62129856897103)) (node (node (lf 46732801122323) (lf 109961363914776) (lf 46732801122323) (lf 46732801122323)) (lf 4094074901) (lf 15101255893) (lf 136356019618006)) (node (node (lf 102814874558611) (lf 2064508) (lf 102814874558611) (lf 102814874558611)) (lf 4362592315) (lf 139103053652125) (lf 3318163)) (node (lf 123705863938201) (lf 1035945575865450695) (lf 125909249589412) (lf 3375425)))) (node (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 1695949) (lf 66527500755045)) (node (node (lf 15944059559941) (lf 3506547) (lf 15944059559941) (lf 15944059559941)) (lf 16040468655) (lf 132505178579089) (lf 13577312605488510795824)) (node (node (lf 117108257235077) (lf 131951865233436) (lf 117108257235077) (lf 117108257235077)) (lf 4228358203) (lf 1117015867253227720) (lf 1711436586065559612)) (node (node (lf 8117414157133615939724) (lf 125358553464916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 141300197728417) (lf 6376054815) (lf 3326231))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 14832738501) (lf 66528037642281)) (node (node (lf 113810124972175) (lf 3539325) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 14698602707) (lf 974899)) (node (node (lf 87421443301523) (lf 105564391079976) (lf 87421443301523) (lf 87421443301523)) (lf 35738221977645) (lf 53332555817045) (lf 8255299647)) (node (node (lf 8191210140627843072142) (lf 131956697071716) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 11953940565911115702276) (lf 12986944728738600452128) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 14027448519) (lf 132507057823949)) (node (node (lf 3422724115) (lf 117657408552976) (lf 3422724115) (lf 3422724115)) (lf 132503030800529) (lf 52232641372183) (lf 1728691)) (node (node (lf 10330320810210796666888) (lf 131953475846196) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557138589) (lf 105180088500219139439820828) (lf 141303956119745)) (node (lf 53330676293649) (lf 56630687883271) (lf 59930162520133) (lf 3375413))) (node (node (node (lf 110510650499207) (lf 3178861) (lf 110510650499207) (lf 110510650499207)) (lf 11611185293) (lf 62127843418185) (lf 7449927759)) (node (node (lf 46732801155093) (lf 125354526933016) (lf 46732801155093) (lf 46732801155093)) (lf 103366241173668) (lf 15101255881) (lf 17181909238)) (node (node (lf 981886983818403986) (lf 123158187999296) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228243487) (lf 9298167940976811278492) (lf 3449251)) (node (lf 123708011454617) (lf 1646665) (lf 61029942616135) (lf 3547567)))) (node (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (lf 1026915284316102788) (lf 1679437) (lf 62129454243913)) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (lf 12819226767) (lf 8855446076609906966728) (lf 132507192107217)) (node (node (lf 117110136348821) (lf 1294366) (lf 117110136348821) (lf 117110136348821)) (lf 16845873339) (lf 1117015867253129368) (lf 141304224768189)) (node (node (lf 34636831121431) (lf 138552693194836) (lf 34636831121431) (lf 34636831121431)) (lf 9445602264933595480224) (lf 122609976598687) (lf 3244315))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (lf 97318121824421) (lf 14832738445) (lf 1941613)) (node (node (lf 927837191354310790) (lf 3441023) (lf 927837191354310790) (lf 927837191354310790)) (lf 97318524493969) (lf 51132995510293) (lf 811091)) (node (node (lf 118207768879239) (lf 125355600674856) (lf 118207768879239) (lf 118207768879239)) (lf 33538661785629) (lf 51133398294557) (lf 1720442135784439870)) (node (node (lf 18144022470673) (lf 136354877866086) (lf 18144022470673) (lf 18144022470673)) (lf 125908377247941) (lf 15101305041) (lf 3522857))) (node (node (node (lf 13745036271623) (lf 3342691) (lf 13745036271623) (lf 13745036271623)) (lf 3288703013) (lf 16040714439) (lf 139104127590605)) (node (node (lf 10403094675) (lf 136349106503696) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 12618104419007622332438) (lf 8121147495)) (node (node (lf 10805780629) (lf 1638472) (lf 10805780629) (lf 10805780629)) (lf 139101174472861) (lf 139103053766869) (lf 1157561459784024256)) (node (lf 106113677910173) (lf 118211393167559) (lf 13134568226422340206628) (lf 3522869))) (node (node (node (lf 84122371432581) (lf 3244399) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 53331750363153) (lf 132507192058031)) (node (node (lf 46732801122309) (lf 138548666662936) (lf 46732801122309) (lf 46732801122309)) (lf 103366241058964) (lf 14430052505) (lf 8389615675)) (node (node (lf 51129237069845) (lf 136352327729216) (lf 51129237069845) (lf 51129237069845)) (lf 105565935583406) (lf 6510338139) (lf 3547567)) (node (lf 1351717) (lf 57729796874309) (lf 108203214782563847118798886) (lf 3211591))))) (node (node (node (node (node (lf 141838207991812) (lf 3424585) (lf 141838207991812) (lf 141838207991812)) (lf 10773132750418941878276) (lf 12101532530700077006856) (lf 1108016365720846534)) (node (node (lf 92919001391241) (lf 3408241) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 132505178595529) (lf 1974385)) (node (node (lf 99516339626131) (lf 105563585773596) (lf 99516339626131) (lf 99516339626131)) (lf 8120606761) (lf 16711852233) (lf 16846119099)) (node (node (lf 86322065875085) (lf 125357748158536) (lf 86322065875085) (lf 86322065875085)) (lf 4362592289) (lf 6510338127) (lf 3522833))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (lf 1324083581899038726) (lf 7315497029) (lf 66528037642341)) (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695688745) (lf 5839167571) (lf 1085498367919390896)) (node (node (lf 47830433718291) (lf 123155906297886) (lf 47830433718291) (lf 47830433718291)) (lf 9224227824150620029082) (lf 104576584825608357357961242) (lf 139104127525053)) (node (node (lf 86441664369572614550765582) (lf 136353804124246) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 55530505183301) (lf 1843297) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3211615) (lf 9597689991) (lf 9597689991)) (lf 92919873962120) (lf 7449747535) (lf 68727060930605)) (node (node (lf 7674566190327676371080) (lf 85771570872336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766697) (lf 1531274456545656852) (lf 2023651)) (node (node (lf 18143619768341) (lf 105565196386356) (lf 18143619768341) (lf 18143619768341)) (lf 106115557187765) (lf 68725987057741) (lf 141304224751841)) (node (lf 53330676293663) (lf 1630279) (lf 9445746397716005126304) (lf 3309867))) (node (node (node (lf 40134925950981) (lf 3506533) (lf 40134925950981) (lf 40134925950981)) (lf 7315234853) (lf 8781650092566125265038) (lf 1135037413527748780)) (node (node (lf 46730922074131) (lf 98966247473176) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 16577716439) (lf 16712130791)) (node (node (lf 87421711769747) (lf 1884262) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808194401697964) (lf 139103322218653) (lf 3252619)) (node (lf 123708011454623) (lf 118211393151111) (lf 130307497435301) (lf 3309887)))) (node (node (node (node (lf 9798992004) (lf 3195211) (lf 9798992004) (lf 9798992004)) (lf 99517145063557) (lf 14027399305) (lf 1108016365720617126)) (node (node (lf 7379382255801213173892) (lf 3506545) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702695) (lf 132505178579145) (lf 62129856716849)) (node (node (lf 99516339658901) (lf 123155772080156) (lf 99516339658901) (lf 99516339658901)) (lf 8120705049) (lf 15101141145) (lf 68726792364093)) (node (node (lf 6936696433977169445004) (lf 138551887888456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 141300197744817) (lf 6376087583) (lf 3227927))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (lf 127005338427527) (lf 14832771277) (lf 66527500738601)) (node (node (lf 96216999387271) (lf 3416479) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 5839151123) (lf 1007735)) (node (node (lf 47830836371463) (lf 136350046027806) (lf 47830836371463) (lf 47830836371463)) (lf 33539064504349) (lf 14967070875) (lf 1139548160517701820)) (node (node (lf 8191075032088930599054) (lf 136354475212896) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 55531042086981) (lf 53332555735073) (lf 3227941))) (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (lf 483373) (lf 7449862223) (lf 13429788193594314162220)) (node (node (lf 7674638256168252833928) (lf 105562780467216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 121510330671253) (lf 2056371)) (node (node (lf 2214797333) (lf 123157382692916) (lf 2214797333) (lf 2214797333)) (lf 139100906021045) (lf 51132995575837) (lf 141304224555201)) (node (lf 53330676293661) (lf 47833655336967) (lf 15504023779) (lf 3326257))) (node (node (node (lf 79790579942186610048679940) (lf 3457383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686285) (lf 62128917192783) (lf 62129856897071)) (node (node (lf 29139004497941) (lf 116558433779736) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 14430150857) (lf 2039929)) (node (node (lf 102815008776339) (lf 109964048269376) (lf 102815008776339) (lf 102815008776339)) (lf 4362592303) (lf 9298167940976811344076) (lf 3326211)) (node (lf 106113677893777) (lf 963883583378350214) (lf 1062975421309026468) (lf 3408193)))) (node (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (lf 125906229502117) (lf 1794253) (lf 57731273498697)) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (lf 12819226791) (lf 132506252353737) (lf 13577312605488242360368)) (node (node (lf 117110136316053) (lf 136349911810076) (lf 117110136316053) (lf 117110136316053)) (lf 4228341811) (lf 1008923978503880856) (lf 14020088513050138345532)) (node (node (lf 8117414157133615890572) (lf 126458065109076) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 869299194305052832) (lf 6375989279) (lf 3375385))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542605918217) (lf 15906480325) (lf 62129453998121)) (node (node (lf 113811198713999) (lf 3359103) (lf 113811198713999) (lf 113811198713999)) (lf 91880723694654925561987088) (lf 14430134419) (lf 1007715)) (node (node (lf 118207768879251) (lf 109962437656616) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311925) (lf 68725987057755) (lf 7986864223)) (node (node (lf 8191210140077751713934) (lf 136354743648356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 125907840344261) (lf 1585320401457250336) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 14966989007) (lf 132507057823917)) (node (node (lf 1812127763) (lf 123154966773776) (lf 1812127763) (lf 1812127763)) (lf 132504104607889) (lf 12618104422856248672326) (lf 1126035161941164210)) (node (node (lf 10268893333) (lf 136351522422836) (lf 10268893333) (lf 10268893333)) (lf 139101174472885) (lf 105181121531399715726917660) (lf 141303419248833)) (node (lf 87045020344130017658339344) (lf 12027664488512367419398) (lf 59930162520101) (lf 3391797))) (node (node (node (lf 92919001325703) (lf 3309933) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 62128917192781) (lf 7449927727)) (node (node (lf 29139004465157) (lf 126454038577176) (lf 29139004465157) (lf 29139004465157)) (lf 103366241173652) (lf 16711950551) (lf 2056315)) (node (node (lf 981886983952621714) (lf 125357211287616) (lf 981886983952621714) (lf 981886983952621714)) (lf 11732417495893935505438) (lf 9298167940976408625308) (lf 3482023)) (node (lf 123708011454609) (lf 44535120453701) (lf 61029808365639) (lf 3178821)))) (node (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (lf 1026919682631049348) (lf 5436448837) (lf 62129454243881)) (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 8265082710607389065360) (lf 141303419363505)) (node (node (lf 117110136283269) (lf 105563719991326) (lf 117110136283269) (lf 117110136283269)) (lf 12819325083) (lf 1117015867118911640) (lf 139105067180221)) (node (node (lf 34636696870935) (lf 123159664394326) (lf 34636696870935) (lf 34636696870935)) (lf 1153027620231053472) (lf 1008928926708973774) (lf 3277083))) (node (node (node (lf 1543626759) (lf 3440987) (lf 1543626759) (lf 1543626759)) (lf 97318121824393) (lf 15906480269) (lf 68727060930661)) (node (node (lf 44533509398543) (lf 3473791) (lf 44533509398543) (lf 44533509398543)) (lf 132503030849705) (lf 1531274456545771588) (lf 811059)) (node (node (lf 118208171532435) (lf 126455112319016) (lf 118208171532435) (lf 118208171532435)) (lf 68723570810925) (lf 68725718605853) (lf 1720442135247568958)) (node (node (lf 53328528793629) (lf 138553901154406) (lf 53328528793629) (lf 53328528793629)) (lf 125908377182341) (lf 17248821469) (lf 3162411))) (node (node (node (lf 40133852209159) (lf 3375461) (lf 40133852209159) (lf 40133852209159)) (lf 4094042157) (lf 13893165199) (lf 139104127590573)) (node (node (lf 10403111059) (lf 138548129792016) (lf 10403111059) (lf 10403111059)) (lf 1378133375302656018) (lf 12618104422856248573974) (lf 8121147479)) (node (node (lf 10268876937) (lf 1736788) (lf 10268876937) (lf 10268876937)) (lf 103915996946589) (lf 139103053766813) (lf 3162371)) (node (lf 88521357598865) (lf 127007486189767) (lf 13134550210374361710628) (lf 3227961))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 62127843385361) (lf 132507191861423)) (node (node (lf 83417800140907063963435012) (lf 86871887822876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4362510377) (lf 16711868569) (lf 1007707)) (node (node (lf 33537319477269) (lf 138551351017536) (lf 33537319477269) (lf 33537319477269)) (lf 105015844126878) (lf 53332690034719) (lf 3383707)) (node (lf 55528357437477) (lf 12101532530700077023300) (lf 108203214755541699262988326) (lf 3227975))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (lf 10773348923201055662084) (lf 13490512009) (lf 1108016365720846502)) (node (node (lf 110511187435657) (lf 3441009) (lf 110511187435657) (lf 110511187435657)) (lf 4228243495) (lf 114912858284177) (lf 62129856946257)) (node (node (lf 117108525670547) (lf 109961632350236) (lf 117108525670547) (lf 117108525670547)) (lf 8120606745) (lf 14295834777) (lf 138555311210682)) (node (node (lf 121506840682645) (lf 126457259802696) (lf 121506840682645) (lf 121506840682645)) (lf 35738356162593) (lf 53332689936415) (lf 3178773))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (lf 96218610196615) (lf 7315628109) (lf 62129454227529)) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 47830836387863) (lf 125354929586206) (lf 47830836387863) (lf 47830836387863)) (lf 1548349) (lf 14967087323) (lf 1153060609606910172)) (node (node (lf 87421577519247) (lf 125359358771296) (lf 87421577519247) (lf 87421577519247)) (lf 55531042054213) (lf 53332690051153) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (lf 96768366002312) (lf 6375989319) (lf 68726792429645)) (node (node (lf 7674638247921714299016) (lf 86871082516496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 14832804037) (lf 2023603)) (node (node (lf 1677910037) (lf 109963242962996) (lf 1677910037) (lf 1677910037)) (lf 106115557187741) (lf 53332555702301) (lf 141304224751809)) (node (lf 35736342732825) (lf 47834058006599) (lf 1859683) (lf 3326251))) (node (node (node (lf 40133852274697) (lf 3359079) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 1712209) (lf 1957999)) (node (node (lf 29139004465171) (lf 1245208) (lf 29139004465171) (lf 29139004465171)) (lf 33538661834773) (lf 14430036119) (lf 16712130775)) (node (node (lf 102815008792731) (lf 1966192) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808194401632412) (lf 139103053717709) (lf 3260675)) (node (lf 88521223381137) (lf 127007486173319) (lf 129757741859012) (lf 3326271)))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 936859236700815496) (lf 9076870067985174806694)) (node (node (lf 7379454313395251101828) (lf 3359091) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 114912724066449) (lf 13577312605488510992464)) (node (node (lf 117108525703317) (lf 125354795368476) (lf 117108525703317) (lf 117108525703317)) (lf 8120508441) (lf 16711950489) (lf 1711436586065690716)) (node (node (lf 8117288054694580748428) (lf 117661971955796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557105825) (lf 6376054863) (lf 3277079))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (lf 95668787273862) (lf 15906513101) (lf 57731139051561)) (node (node (lf 113809185431687) (lf 3441021) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446953) (lf 14430150867) (lf 974947)) (node (node (lf 10256524826167014998022) (lf 98967321215016) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 68723570860085) (lf 9224371956933029675162) (lf 1153060608667254972)) (node (node (lf 8191210140627843104918) (lf 138553498501216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042021381) (lf 1585320401457348688) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (lf 163831125229612) (lf 7449731087) (lf 13429788191944442740780)) (node (node (lf 1204243) (lf 109960827043856) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 990909030104334484) (lf 1859795)) (node (node (lf 1677893641) (lf 125356405981236) (lf 1677893641) (lf 1677893641)) (lf 139100906021021) (lf 68725718556701) (lf 141303956250849)) (node (lf 53328528744465) (lf 56629748359175) (lf 15436906723) (lf 3227955))) (node (node (node (lf 84122371432583) (lf 3506535) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 53331750412305) (lf 7584211023)) (node (node (lf 46731190542357) (lf 117657945423896) (lf 46731190542357) (lf 46731190542357)) (lf 11363464594523139899412) (lf 16711868629) (lf 206716307161192)) (node (node (lf 120407194820755) (lf 116561118134336) (lf 120407194820755) (lf 120407194820755)) (lf 4362592287) (lf 8265136760400524181660) (lf 3350935)) (node (lf 123708011454621) (lf 1035945575462789254) (lf 129757741613220) (lf 3506497)))) (node (node (node (node (lf 2483134469) (lf 3391821) (lf 2483134469) (lf 2483134469)) (lf 125906229436549) (lf 1794255) (lf 57731273498665)) (node (node (lf 86321394720901) (lf 3375481) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 132505178546321) (lf 13577312604388730732592)) (node (node (lf 99516339626117) (lf 138548935098396) (lf 99516339626117) (lf 99516339626117)) (lf 12819341499) (lf 1117015867253227672) (lf 14020088513050138345532)) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (lf 1153027620231151792) (lf 105784551419033653416149022) (lf 3473689))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (lf 3288670245) (lf 13758931085) (lf 66527500509225)) (node (node (lf 113810124955783) (lf 3383707) (lf 113810124955783) (lf 113810124955783)) (lf 91882494582086001678942224) (lf 1744981) (lf 1007699)) (node (node (lf 87421443301511) (lf 117659019165736) (lf 87421443301511) (lf 87421443301511)) (lf 68723839311917) (lf 53332555816989) (lf 1720442135784570974)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (lf 125908377215173) (lf 1585320401323032608) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12483674284) (lf 16040730831) (lf 139104396091597)) (node (node (lf 3422740499) (lf 125353990062096) (lf 3422740499) (lf 3422740499)) (lf 8855301943827497320616) (lf 12617996332616565440534) (lf 2023543)) (node (node (lf 10805780631) (lf 138550545711156) (lf 10805780631) (lf 10805780631)) (lf 106115557073053) (lf 105181121517887267174711324) (lf 1157563659344281824)) (node (lf 88521357631641) (lf 12027736546106405347334) (lf 59930430971973) (lf 3424565))) (node (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (lf 12684992653) (lf 53331750395921) (lf 13503521126143398363182)) (node (node (lf 46731190509573) (lf 131951596797976) (lf 46731190509573) (lf 46731190509573)) (lf 99517749035156) (lf 15101255833) (lf 1024123)) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (lf 106115691405471) (lf 1826911) (lf 3514795)) (node (lf 8264866511433774596240) (lf 57729259987013) (lf 61029808136231) (lf 3227973)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3293521) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1368103) (lf 6241787981) (lf 66527500755017)) (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (lf 16040452239) (lf 8855446076609906933904) (lf 141303419347121)) (node (node (lf 7822122132367603810436) (lf 109961766567966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16845889723) (lf 1794139) (lf 141304224653533)) (node (node (lf 34636696838159) (lf 125358687682646) (lf 34636696838159) (lf 34636696838159)) (lf 1153027620096835744) (lf 1008928926708973726) (lf 3293467))) (node (node (node (lf 2617434119) (lf 3178845) (lf 2617434119) (lf 2617434119)) (lf 97318121808009) (lf 1695823) (lf 62129722662989)) (node (node (lf 82208726765350394861289480) (lf 3506559) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 106114751783057) (lf 1531274456545771540) (lf 679987)) (node (node (lf 118208171532423) (lf 131952670539816) (lf 118208171532423) (lf 118208171532423)) (lf 68723570810909) (lf 53332555767885) (lf 1720439936224313406)) (node (node (lf 18144022437905) (lf 136355548954736) (lf 18144022437905) (lf 18144022437905)) (lf 954875284611965060) (lf 15101304993) (lf 3195179))) (node (node (node (lf 40134925950983) (lf 3391845) (lf 40134925950983) (lf 40134925950983)) (lf 3288702989) (lf 16040845519) (lf 139104127393965)) (node (node (lf 12013756563) (lf 85772107743256) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 14967038163) (lf 974951)) (node (node (lf 10805780617) (lf 1753174) (lf 10805780617) (lf 10805780617)) (lf 139100905971885) (lf 139103322218709) (lf 3187075)) (node (lf 106113677910169) (lf 127008023060679) (lf 13134568224772871192612) (lf 3178813))) (node (node (node (lf 110510650499205) (lf 3309935) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 62128917192721) (lf 131407143362735)) (node (node (lf 86321931657363) (lf 92369446043676) (lf 86321931657363) (lf 86321931657363)) (lf 4362510361) (lf 15101239497) (lf 1007675)) (node (node (lf 51129505521685) (lf 116561655005256) (lf 51129505521685) (lf 51129505521685)) (lf 1581121) (lf 53332690001999) (lf 3211529)) (node (lf 55528088969221) (lf 12101424440460528091144) (lf 108203214782563847118569510) (lf 3342663))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13524e2c30b1261 0x18644b349c78796 0xbea4e5c9651393 0x273608b821306ba) (w 0x273e08b820d05f5 0x13624e8c6f70e75 0x1adc25e49d3894a 0x22bc41389d58e1e)) (q (w 0x218443187730eea 0x18f41d386270bc2 0x1ac435b873a93af 0x276e456885e93b3) (w 0x1ac426b49dd910a 0x13762c184d789ba 0x20b24efc35305e9 0x278e40089e1916e))) (q (q (w 0x212c4f2c8ad1155 0x16c44f4c70f13cf 0x27b6323854513d7 0x31a4f7c6690e71) (w 0x27c620c80a5015e 0x12fa4f9c9e10f29 0x44400649f5894a 0x22dc45a49f78202)) (q (w 0x324fdc8a913f3 0x25c4fec133026e 0x28064f2888493ff 0x1372501c68f0e1e) (w 0x1ad43a044dd824e 0x255c328894e8e83 0x1d144b9495792a6 0x1b0c3934a058e8e)))) (q (q (q (w 0xddc1bc8256940f 0x282e2e485f89413 0x2836284851112fd 0x28344c585071331) (w 0x23ac28288ec941f 0x260a508ca0f11f2 0x262a509c5110a1e 0x284e50989ad0a1a)) (q (w 0x23e4475850b11e1 0x22dc44b4a139426 0x22dc4104a15916a 0x1d042fc4a17905a) (w 0x2866453880c8e83 0x286e0f981df1249 0x22d450ec8b71091 0x1302510c5b5143f))) (q (q (w 0x223c3604a23942e 0x222c419488f8efa 0x1aec2ee4a2590da 0x28a64568822944f) (w 0x19442f34a2b9096 0x25b4283896e945b 0x287650e882c945f 0x214c4284a3189aa)) (q (w 0xe242da87ef10a3 0x28d637b87369467 0x1cda51bc89d1049 0x28ee26a8a398d6e) (w 0x208c3b8884b0b6d 0x28fe37b8738947b 0x2572520c20904ad 0x29164ad8a438a0e))))) (q (q (q (q (w 0x4ba523c1e911f9 0x75c0d54a498f16 0x240408a89089497 0x293e1628256949b) (w 0x6b2528c2d1073d 0x10f43964a5383ae 0x241c286890c94ab 0x296645b888294af)) (q (w 0x4544ae4a5b90ce 0x1ad42ee4a5d9286 0x2986328872e94bf 0x1ca23b5c76b0f21) (w 0x83c17947918d9a 0x1f14423881294c7 0xbd2532c24f0822 0x29a60848a6785c2))) (q (q (w 0x28ea535c1090019 0xe5a51dc44b089e 0x82417d4a6d85a2 0x29c61aa872a94df) (w 0x1f1e127876f0f8d 0x95a539c3610e55 0x22543c64a758e06 0x43408789488f1b)) (q (w 0x1dbc3c94a4d949a 0x29de13482568f27 0x1cba3eac8ad0fa9 0x269253cc56b0cae) (w 0x260253dc4fb0a22 0x29ee53d898b09fa 0x218c53ec88b104d 0x2a062ee84c114ff)))) (q (q (q (w 0x2a0e47b862511e5 0x1312542c36105e9 0x214c4144a87947a 0x2a2e32e82569513) (w 0x922546c54111f5 0x7a44b94a8f85a2 0x75c4924a9183d6 0x227444d4a9383d6)) (q (w 0x2a5e5148898952b 0x1cea433c8b710cd 0x1ae439d4a998dfa 0x2a76380852e9537) (w 0x93a54fc55d0831 0x296445a47c58f8a 0x91a550c73914b3 0x1dd444f4aa38456))) (q (q (w 0x2a962b28a728eeb 0x1bba553c7550d51 0x8241244aa9952e 0xb243554aab858a) (w 0x276426c4aad8cb2 0x1df441688b5155f 0x3245ac5b51092 0x1a8a558c13b026a)) (q (w 0x22d2559c24904ea 0xb4412348b58b02 0x7a41ad839e956b 0x2ae644e88ae956f) (w 0x1c4a55dc11d14d5 0x1bdc3894abd8a92 0x2b060e585b2957f 0x1c4a561c6f70e21)))))) (q (q (q (q (q (w 0x19943524ac58d5a 0x1d4431e8996958f 0x1c442a0896f1326 0xa341ca4ac98e26) (w 0x3fc0064acb852a 0x6140614acd8216 0x2b3e21a8662830b 0x1164296c52d0b39)) (q (w 0x17aa568c1b30356 0x1c1436a4ad3876e 0x2b562c084d48e0b 0x19dc2088a1910f1) (w 0x2b6644e883095af 0x2b7626a8adb9176 0x213456fc89d1009 0x16d4571c40315c3))) (q (q (w 0x2b9e44a876295cb 0x198a574c0050f82 0x2bae2f385eb04ea 0x198c13782750491) (w 0xd341af825695db 0x14573880e95df 0x18ec3884ae78822 0x2bce42885b495e3)) (q (w 0x1c4a4f4c9e90b5d 0x1c4a57ac7711156 0x2be62db8af793ce 0xbda57dc8a90e21) (w 0x22544074afd9482 0x2c063708ad495ff 0x200a581c77d105a 0x14ba582c823115a)))) (q (q (q (w 0x95a297c1690aba 0x196c2f44b0785be 0x2c2e38186d49613 0x6ca586c1b70365) (w 0xd8c12b4b0f83b2 0x15ac54f434f869e 0x15ae50f873a86c7 0x2a7e1b785890b6a)) (q (w 0x6cc0d6831d06f5 0x1db63b7876c86f7 0x2b3a3b7c2e101c1 0x9242f5826f0d3e) (w 0xbca567c20f0bd2 0x95c16f86d50636 0x1762588c2490592 0x217c25e8b138d76))) (q (q (w 0x16ba58ac7711046 0x179a58bc8bf10a2 0x2c6e25e8b198742 0x1cda58ec9e11151) (w 0x22ec2d7870f0d0e 0x1df43b988491152 0x2c7e26a882d1062 0x299a41ac8531069)) (q (w 0x273c0068a67820a 0xda437a873a9643 0x1c4c1c189d09647 0x212445488bb0b62) (w 0x20b4418877d0ee6 0x1bdc25286e109aa 0x1bdc38743838a82 0x2c9e38086d4964b))))) (q (q (q (q (w 0x2ca62a180f9097d 0x16da595c6e50de5 0x28c42d849e793ce 0x25d41d3896c9463) (w 0x2cbe51585b0965b 0x259a598c0cb1199 0x16da599c9630c7a 0x2bdc2d84b3588f2)) (q (w 0x2ce650e85b0966f 0x6dc59dcad11235 0x137426b85b50246 0x1df43b9882d109a) (w 0x18d42018801100a 0x16941e2847900d6 0x214c40444dd8b02 0x2cfe3bd8798967b))) (q (q (w 0xe7c1ce83571411 0x11fc2da4b4183b6 0x257c1ef895a9687 0x12fc26284a5074e) (w 0x2d1e1d384bc968b 0x22ba5a4c0ef1201 0x1c3c2628b4b946e 0x17a42f5863b0742)) (q (w 0x1c4c35b84be969b 0x1ddc4578829169f 0x1dde3eb87d90ee6 0x12414cb4512c5) (w 0x12fa3b1c7650ec6 0xffa3b2c773104a 0x2b525a2c4c5160a 0x129437084bf142e)))) (q (q (q (w 0xa54146839696a3 0x2d5618188e696a7 0x19925abc4670d41 0x199635186a9085e) (w 0x1df4424814d0b61 0x16045a88ad5105a 0x248a0a6c4a50dc2 0xefa491c5810b12)) (q (w 0x17a435280330856 0x1064259870495ab 0x1c1632a865304ae 0x2d664a383a7129d) (w 0x1a92440c7c71101 0x16dc38784670c76 0x1dc43b9884b115e 0x2d6e2a08823104a))) (q (q (w 0x2d764b183a712b5 0x1a925afc4250e1d 0x83c4984b6188ce 0x2d962f58b639286) (w 0xe8418482ff16ba 0x250a5b3c3df0c02 0x95c26282df01e6 0x1a7c32a870516b6)) (q (w 0x8ec56a47058a82 0x8a438285e70bd2 0x179a382c4b70dca 0x2c3c48d4ad595aa) (w 0x16c423d85891196 0x1dc4401884b07fe 0x2b5431d870f1156 0x2d6c26280ef1206))))))) (q (q (q (q (q (q (w 0xa5c14a828d00d6 0x256c382822f1262 0x18043018055078a 0x12dc1f183df0dee) (w 0xdfc3ac81d10a82 0x138c27385a50e12 0x38c262470596ce 0x1eee3bd87ba95ab)) (q (w 0x2c42587c2ff1285 0xffa11ec23b047a 0x119c0a785b715c2 0x8f45ad86a5098a) (w 0xc24498895b0452 0x320a7c1d10a82 0xbd44e7823d85c2 0x2c3c270814e9623))) (q (q (w 0x180430186e5078a 0xdfc3ac83df0dee 0x53e5b385a50e12 0xd2c5b4c22904ad) (w 0xbec4988b6b86ba 0x177c2ec81fb0c5e 0xf7c4ad89631206 0x38c07788611286)) (q (w 0x12f426287730d76 0x1a7c3878b5b115e 0x1c1417f814f0c76 0xdfc0e8875916ce) (w 0x1c2447386030b4a 0x53e2a086f71656 0x251431e875112a5 0xda439c45df929e)))) (q (q (q (w 0x180e1518689072a 0x1c1623c86350805 0x246c12b81670325 0x7041938acb1206) (w 0x16dc17781b70392 0x10e421e84790d7e 0x3cc5758967097e 0x25644a1895b0ea2)) (q (w 0x179c2f5827503f6 0x1dcc42587d7104a 0x1c3c45588af0ee2 0x1bdc38485e70c76) (w 0x1dec3ed47d78a82 0x24c416780cc8fb7 0x1ac21584371196 0xefc0db81cf00b2))) (q (q (w 0x11e40198a87168a 0x1d440798967169a 0xe844ac894312b6 0x12dc37b83c50fae) (w 0x22bc38747d78a82 0x1d444128b330ee6 0x93a412c9591052 0x3cc412482995d2)) (q (w 0xff2574c5410dee 0x189c23c87711006 0x1d4438789531156 0x253c4a285df16b2) (w 0xf143eb8ae9128e 0x15041ef86f70c02 0x177e0a78b2b11ce 0x11ec21b80c711b1))))) (q (q (q (q (w 0xefc048846708f2 0x17a40db80330b6e 0xc9c31d8acb0bce 0x213445787130e1e) (w 0x259a048c28d052e 0x1d441e2806b0e0a 0x2443b988051262 0x1d442a084b70dee)) (q (w 0xefa048c055045e 0x1f5e0138773886a 0x83c56785e90bd6 0x1c1c12a822e95d3) (w 0x12d417084150daa 0x17a4019800d077e 0x31a5adc0550bce 0x8bc4668297051a))) (q (q (w 0x11ec013802d0122 0x10d41ff83bf08ce 0x12dc02a83c50742 0x1dc4401806b0466) (w 0x150431d870f1156 0x1d444ac40918dee 0x1c1c20a8aeb16cf 0x1b54384822f04aa)) (q (w 0x85c00684b505c2 0x24ca5b6c6e50bd6 0x198c3a8896d0122 0x2db421a822f04a2) (w 0x239c300805515d2 0x2cac38483df096e 0x2d6a048c5df029e 0x177c04885e9041e)))) (q (q (q (w 0xf7c25b86010dca 0x2b842db40918e12 0x1f063e0824e95d3 0x2d6e3878b4b097d) (w 0x26ca5b6c6b50bb1 0x203c2084b6f8c5e 0x2dc61a28256901f 0x150437b814f1049)) (q (w 0x200a412c0911656 0xe9c1fe870f13ca 0x241c31384790c7a 0x2dce2a0890f1226) (w 0x259c4ad89d712c5 0x2dcc1a982fb03f6 0x1c242d283c50eb2 0xbea5b9c6f70a82))) (q (q (w 0x2dde2ee8b7583f6 0x12f456486bb064e 0x1dc4411885f1156 0x18bc03584011006) (w 0x150425b83c51266 0x25b4596897501c6 0xd2c12b485f8ea2 0x2b26588835d86ba)) (q (w 0x1d44482885f0452 0x1bdc0a785df16e6 0x24459583df00aa 0x239c41280ef01c6) (w 0xbd4106823c8123 0xd74482414f85f6 0x1b3418d8afc8bbf 0x209635b87128637)))))) (q (q (q (q (q (w 0x1dc441188ab097a 0x22ae445888890bf 0x16dc34b8afd909e 0x16dc57083fc9623) (w 0x11e41d3862716e7 0xe9c31383fc96f3 0x2df62a18a8696f7 0x200a5bfc033077d)) (q (w 0x9c417a4b8193b6 0x2e1618489589707 0x2e264738b879262 0x95a5c5cb2b0e8e) (w 0x2c2e10482e11616 0x2c2c5c6cb0f12b1 0x180402a86e5001a 0x8345c64b0b8452))) (q (q (w 0x1d1c2708b8b1616 0x239a585c8e71656 0x1d0c3794b8f971a 0x2e4e3a386f29723) (w 0x1bcc5cac74312cd 0x1c6c36a4b978dca 0x150c5bc4b9985e6 0x2e6e4ad890312c6)) (q (w 0x53c5cd80310bd5 0xf1412b835f139a 0x273412b4b9b80aa 0x2e6c0e881c9120a) (w 0x2e6417082df001a 0x222c40349cd80aa 0x2d223cbc7971733 0x27345c64b4981e6)))) (q (q (q (w 0x8a41ef860109c2 0x233a270c6e51726 0x13824e6c47908fe 0x1bcc4738b971616) (w 0x25c0ca44e18dca 0x1dc441184c49617 0x2e4c2708b888ee3 0x19742f444e18dca)) (q (w 0x7440e489049713 0x1d7c3ae8004972f 0x244270896a8ebb 0x13862a184be8123) (w 0x2c023afcacb045d 0x150c2d84b9b894a 0x2e7e0e485b0973b 0x2c0c4244ba18a86))) (q (q (w 0xe0e2c083829607 0x257a564cac9045d 0x25ac2a0814d0122 0x2c820a6c8e7078a) (w 0x16c42a18903069e 0x2c04416877d1092 0x7444af84a50b02 0x177c5904ba3878a)) (q (w 0x1df44248ba1120a 0x12942c08b01105a 0x2e1c1148ba312e2 0xf143798747171a) (w 0x2c022efc0550dca 0x20aa3bec5811672 0x150c481477b8ef6 0x2e86093891a9643))))) (q (q (q (q (w 0x239c04885df0299 0x19dc1b588808123 0x53639b873b0516 0x24822efc09112b9) (w 0x1d1c5c74ba38b12 0x2bbc0a74b8f9656 0x8cc5c54ba58452 0x2e2c5d289309717)) (q (w 0x1542ef8b8f1576 0x133c013800c9717 0xbdc12486d305c2 0x2aec0a7820904d6) (w 0x834258800c974f 0x2c1c55d82f70daa 0x105c5648573174e 0x13bc28283ed0826))) (q (q (w 0x1b94114814f0636 0xc6e02a8abb0c02 0x2b265c585a51262 0x257a1dec3bd0bd5) (w 0x1d445c344dd89ba 0x256c59584dd12ce 0x16945c5831b11ce 0x141414a82971592)) (q (w 0xcc00644dd89de 0xc6c26e822e9593 0x25745c580550b4a 0x5940c840918122) (w 0x232c16780ca8637 0x16403381b71262 0xff41ff85b50c6a 0x2bac4ad83a108f2)))) (q (q (q (w 0x104c22e845307ba 0x21244008685078a 0x2c1e04d80c889bb 0x135c5d3ca1d0b69) (w 0x24de2c089369753 0x258a048c0911285 0x100c1d0862715d6 0x213444e880507fe)) (q (w 0x5244b384790b6a 0x104c30083c50296 0x189c0a884028293 0x137423c89630b6a) (w 0x212440083c512ce 0x52426b882d116e 0x169430083c50eb2 0x256c1f1895f0b02))) (q (q (w 0xbfc4ac875107ba 0x1bcc5c588e70122 0x13bc1f640918dca 0x24602a85df0122) (w 0x2420a4c6f70e29 0x2cc2048c5df0a0a 0x16d402c8069036e 0x22dc40088490e0a)) (q (w 0x2e6c2c08479105a 0x2cea0a8c96d12f2 0x13762d281b7038a 0x259c5cd8479174d) (w 0x177e2c0895d12b6 0x232a26ec3c509ba 0x65429885b103a6 0x5cc1b082fb0056)))))))) (q (q (q (q (q (q (q (w 0x1c160d889fd0266 0x1c1448d81c50bbd 0x32c41688b71092 0x48c0ab815909ae) (w 0x105c1e2858109ba 0x95422e845308b2 0xfb41178295051a 0x24ca26ec05513ee)) (q (w 0xf1426e896f02a2 0x1d0c22e84530a12 0xfb4117828d0e8e 0x257c02a851109fa) (w 0x1b9427e86f3174a 0x24402a894313ee 0x150c5a8415192d6 0x126a382c0f909bb))) (q (q (w 0x1c5606580c30862 0x312598c4fd0121 0x232c1bd808513fe 0x7340e9891b1206) (w 0x257c2ef81b7038a 0x11742298459078a 0x14241bf805507da 0x1b9411486f30e86)) (q (w 0x1aa222ccb310122 0xbf449845df8e86 0x5460a8845913ff 0x1bcc22cc74712b1) (w 0x144437281511677 0x28f459441518122 0x25aa5c5c4a50a86 0x29fc25f415182a2)))) (q (q (q (w 0x6f459b4ba58bb6 0x18f43874ba7867e 0x2eb627e895e9757 0x19da5d7c0910b02) (w 0x111414588819102 0x27441338687065e 0x1c3c38985af0e6e 0x227445488491176)) (q (w 0x2e6c4168831116e 0x2ec62a086f70dc2 0xf142f88baf175a 0x25725d7c1510122) (w 0x2ed60488bb38a12 0xc8436a4baf975e 0x16045d843218646 0x191419e87109763))) (q (q (w 0x2ee650e85ae976f 0x21162088a191089 0x2eaa18cc31906c9 0xf141c143659162) (w 0x244284894902a2 0x28665d78b311296 0x1bdc2c086e1163d 0x28644a2875112a6)) (q (w 0x252c4a48541094a 0x2cc45d78151078a 0x2cb24a2c0910a12 0xe840a785e70ebe) (w 0x1c3c25e83270c76 0x22dc45488210e26 0x2c043be882d036e 0x27dc1e284a50dee))))) (q (q (q (q (w 0x53e2a0851100aa 0x257a3afc35116e1 0x2444a28601029e 0x14244ae81511662) (w 0xe0c4af40918122 0x2cc40488bb5078a 0x15244f4409182a2 0x160423c863d0dee)) (q (w 0x25fc4c989971212 0x244595414f931e 0x1c645a584bc8123 0x2172300c3a702a3) (w 0xdbc39d4945916e 0x2d2c38949498b26 0x3e42a789f51297 0xa5c05d4a19867e))) (q (q (w 0xf8c1ee8514963f 0x2cc6134821a87bb 0xe7c1cb81e506f9 0x86c134825104a6) (w 0x1a425b8c2f5005e 0x164c26b4aa19542 0x1aec2fc4baf8796 0xe6415f875e976b)) (q (w 0xda40fa8bbb873a 0x19a423e87391196 0x3bc4814bbd8dee 0x6dc0f78153177f) (w 0x2f0e2a789f49783 0x164c48d4bc581de 0x2e845e04bc79412 0x1dec5e24bc183ca)))) (q (q (q (w 0x7bc5e089030f32 0x1b3413482f28ef7 0x1bca3ccc26f0e52 0x27cc0a94bc18ea6) (w 0x246c09381b9175e 0x240c2df83991412 0xbcc2b280e304ea 0xd54394872b05ea)) (q (w 0x16fe3a984f512be 0x54c48d81bf1195 0x38c13a8a0905aa 0xbcc1cc839f0bce) (w 0x240c4b3835305ea 0x2f141d08b5d177a 0x208445d84010806 0x22dc44e87951002))) (q (q (w 0x1b8c26d882d1062 0x257c3bd84a50796 0x6fe4ad875309ea 0xe645b882151411) (w 0x11f4201479585e6 0x232c4b388031063 0x208c15f82c1115a 0x240c1bc8bc5073a)) (q (w 0x246c3ca83530ebe 0xf2c3bd81bf024e 0x256c3a984f512be 0x1dee4a584be837f) (w 0x32a3cac6f70a9e 0x19a439b494b8162 0x2ef62a784be93e7 0x1bca5e4ca590d29)))))) (q (q (q (q (q (w 0x2f363728bcb8e9e 0x2f3e37285cd0c15 0xdf25e8cb050809 0x2ae44304bd3853a) (w 0xe9c51384c097ab 0x16e62dc84e897af 0x1e525ecc6b50e1d 0x285c25f4bdb81de)) (q (w 0x164c4e94bdd93a6 0xd1c1ab825697bf 0x2f8e1d085ec97c3 0x2f961e586690bfd) (w 0x2f9e2ff8a2509b5 0x94c16f821b05e5 0x2fae0f7839e97d3 0x1e5e201879702a5))) (q (q (w 0x25a25b8cb7105e5 0x25aa5e0c30f1782 0x1ac31185bf037e 0x1404285895d12b6) (w 0x1b1436386e512ca 0x25a44a18bc10d86 0x6fe1198303061e 0x1a0a2dfc8ad10d1)) (q (w 0x19d45324bc188b6 0x278c2004bed8ce6 0x221e44e888697df 0x6fe11981bf170d) (w 0xf2c4fa8a1709b5 0x239a5f8c4a50dc6 0x19a42fc4bf38a1e 0x2fde334869097eb)))) (q (q (q (w 0x1c5a5fcc6b50bf1 0x130e2618bfb9696 0x1762430c89d10c1 0x18ec3944bfd94fe) (w 0x30060df8bf297ff 0x2822601c43f0831 0x30161cc839f059a 0x208a436c88b10d9)) (q (w 0x18f438845bf8b7e 0x17845ea8716980f 0x302635a873a8e2f 0xbea431c88b10c5) (w 0x221c402488b821a 0x221e146839c900b 0x302e1a8875f1412 0xe641cf82cb1411))) (q (q (w 0xafc05882a0981b 0xd443af8c0b1412 0x1b3417a4c0b981a 0x14c4071872b181f) (w 0x1782608c4bd0982 0xbd40fd86cd17fe 0x2ae444d4bff85f6 0x1bdc44dc6ef0e26)) (q (w 0x304e4f088969573 0x30561e586ef09ae 0x305e36c854f1571 0x136250aca150ddd) (w 0x304e25286ef1826 0x1cac2af8565023d 0x3066003800b0e9a 0x274260dc1670649))))) (q (q (q (q (w 0xbea60ec6d9142a 0x2dd260fc023004a 0x6fc4734c2181c6 0x1bbc54b84be837f) (w 0x129436c8633152f 0x257c4818c238a9e 0x25a44ae896712d6 0x140c27b80e3021a)) (q (w 0x8bc029804902c2 0x2b2c1cc874d0eaa 0x2ae2612c1f30466 0x18844c34c278db2) (w 0x153c4ae4c298c6e 0x2ae636c85031572 0xe743aa89670c66 0x25ac481875f051a))) (q (q (w 0xd4c1aa832703e6 0x8ba612cc2512d2 0x8ba615c1610092 0x259a616c29500a6) (w 0x1d343aa896b1846 0x30be55489f49847 0x2a2a618c6dd0a9e 0x2d74395872f0e06)) (q (w 0x12944fa84c10a62 0x30ce32887289517 0x30c44b58aa91515 0x256c36e86371846) (w 0x13dc286890312be 0x30ac071810d14ba 0xa540f982e50ebe 0x2652545c233185a)))) (q (q (q (w 0x3072615c9970cd2 0x2a2c4b44c2d8b26 0x13dc4af4a8b984a 0x3094252895c984b) (w 0x25144164c258a06 0xe9c26d85dd105b 0xbea4a2c5c90796 0x38c5ae8c35842a)) (q (w 0x28244118bbd097a 0x164c44c891b115a 0x2ae460e83270dde 0x143436e83690a9e) (w 0x31261bc50312ba 0x29416c8419015e 0x196c32885590b76 0x1cac088815d13ee))) (q (q (w 0xc7c17a8b710e52 0xa3c3cc825705be 0x25ac3a68355073e 0xb660f98903186e) (w 0x29da2ddc74d1549 0x9cc5e34b71851e 0xe7c2de8195183a 0xb7c2dd896b16e2)) (q (w 0x43417a82fb0d9a 0x256c31b82d906a6 0xda428681f30466 0x16ee025860a85b3) (w 0xbd417d82df16e1 0xb644b44bc7873e 0x4346118902986f 0xb7c53b4c2381c6))))))) (q (q (q (q (q (q (w 0xe6461182f505f6 0x100a53bc1f30ebe 0x22841e288531012 0x1b1c36886ef0c1e) (w 0x305c4814c3985ea 0xc9c1aa835312d6 0x14344ad86dd1872 0x2ef261cc50312ba)) (q (w 0x100c4b5880714fa 0x15c1cc83c506aa 0x5744fb8c231206 0x30e4071810d02aa) (w 0x232c4b3806908fa 0xafc14982910582 0x140c4ae81f314ee 0x556286895b0c6e))) (q (q (w 0xd4c4b58ab91205 0xa461ca832706aa 0x25a44ad863702aa 0x309428681f3186e) (w 0x7cc14841559516 0x214c45086ee8523 0x1a423e84031012 0xafc16088cb12ce)) (q (w 0x25941e5829114ee 0x30a416c895d12b6 0x25a428685030dba 0x13dc4af8c2502aa) (w 0xa4636e8c1282ab 0x1a5a0aacc0102a9 0x8f216cc70f1402 0x1b441794807983e)))) (q (q (q (w 0x22b44178bde9013 0x11f420248239046 0x29de36882f690a7 0x12543544a7d8bd6) (w 0x1db63b680049517 0x182a55cc6f705b1 0x10125efc5cd0dd2 0x208c5de4c1380d2)) (q (w 0xda41cc4823894a 0x30b448d4c23864e 0x26ca612c3691412 0x240a616c6330c5a) (w 0x1b844a44c378a9e 0x30ee12a83669873 0x100a61ec21705ed 0x11f43348695100a))) (q (q (w 0x31062e485fa987f 0x1dd644487750ddd 0x2562444cb8305ed 0x5025c1c9690616) (w 0x2dd2004c009000e 0xc2c4b44b75864e 0x1fc63f987f09887 0x17f2622c47d0d2d)) (q (w 0x1cb2623c3cb0b92 0xb5a624c63b0dea 0x1b8c62342d784d2 0x5542878b82988f) (w 0xd4c60b88de82ab 0xf2c5f34c4b864e 0x1e525f3c6e10cd2 0x23a2626c0ef094a))))) (q (q (q (q (w 0x28241ce4c4f970e 0x5540df4c5183ca 0x6fe44e886a82ab 0x95a435c30911cd) (w 0x2ef244ec3590692 0x17343024c5381f2 0x2f762528bdc98ab 0x25a23d3c7f30f4d)) (q (w 0x227262bc943060a 0x300462b4c598536 0xc3c4aa415582aa 0xc0c47c495591ca) (w 0x25224aac955060a 0xce448149498dee 0xce44884c0192d6 0x2bfc3fb4c5b937a))) (q (q (w 0x262257fc3b10822 0xe7a62ec6370c66 0x17b262fc351059a 0x2f1c1cc4c618d92) (w 0x164c4e84bc786aa 0xac139821a98c7 0x13e0278b1e98cb 0xbd24efc10d13bd)) (q (w 0x1e45514b1f8d8e 0x311e30a8c4698cf 0x27ba4e3c6e3138d 0x1b6439d4c698dbe) (w 0x2ebe0938bae98d7 0x1e624a4c6e11291 0x1b84631479986be 0x2ace1648ab298c7)))) (q (q (q (w 0x28ea606c1e31819 0x1b7445a4a3b8b1e 0x2e9e2a48ba6916b 0x1d0260ac6e31829) (w 0x186c5f347418dbe 0x302e0f18c0a97cf 0x251261fc61b187d 0x1da400249458dc6)) (q (w 0x1d863b080048ed3 0x7a002c7670009 0x1ef4127401f8ef2 0x1de63df824e8ecf) (w 0xb72127c7c3049d 0x1f4416e47bd8f9e 0x1efe405841085bb 0x10423e1c80d0821))) (q (q (w 0x204c20847cf9022 0x104640a84108fa3 0x1142214c8170851 0x20e429244519032) (w 0x203641d85249017 0x172a292c83d0a49 0x216c2e5481190ae 0x172e42c85ca9027)) (q (w 0x1b0240ac8910d81 0x22dc3d246c19126 0x114645b84508f4b 0x10a2405c8b71015) (w 0x22b44064429915a 0x20564568814901b 0x1e123d1c7f30f45 0x1fcc00f47858fe6)))))) (q (q (q (q (q (w 0x1d9e4528766803f 0x1d823dfc8a50f7d 0x229c3bc4761914e 0x1f0e45387c28ef3) (w 0x1ed23d6c8950f59 0x22543ee47b5912a 0x1fce44a87f68fbb 0x1ef23fbc8950ff9)) (q (w 0x225440847bd912a 0x204643e88708ffb 0x93a002c87d0009 0x21f43e7424f90fa) (w 0x1e7e423879e8f9f 0x1da240bc847103d 0x211c3e84769908e 0x1f9e3f487e68fa3))) (q (q (w 0x1ec23c1c7e90f05 0x1fa43d047b18fd2 0x1ee63f487b88f43 0x1f323c4c7e90f11) (w 0x1b8451d47cd8fd2 0x20660e28a9e8fd3 0x27c240fc61f1829 0x18544a24839800e)) (q (w 0x1c6431d85ec9077 0x18dc3168984907b 0xb7c32a8366908f 0x29dc17d82f70bd2) (w 0x9e43954857841e 0xb8417b48598cc2 0x44c006485b841e 0x18f462241038206)))) (q (q (q (w 0xc044a141138566 0x12b41e6876290e3 0xbda43ec4d909ae 0x18944b34891841a) (w 0x18ac48f489392c6 0x18c44c24895924e 0x18ac4ad48a58c4a 0x18ac4bf48a792c6)) (q (w 0x1b744e948ad9326 0x184c31289b8916f 0x216642c8726928b 0x30a4f8c3a1099d) (w 0xbca51dc28f0536 0x2fa416f8a9f805e 0x1e64147825717d3 0x30565e3839f0732))) (q (q (w 0x311617d8c650329 0x276c4f28bd90bb5 0x12a42538ae697b3 0x31be07784c498db) (w 0x2a1a638c4790809 0x1012639c54301de 0x1aec5bb4ae995d2 0x2dde26284bd01c6)) (q (w 0x2dda63ac2750cc1 0x31d25bbca2913b6 0x1ca439582f30872 0x13a263bc6c30d8e) (w 0x9bc53a4c798aee 0x305253ac72f0e56 0x9d410d4c1586aa 0x1b3417982f5005e))))) (q (q (q (q (w 0x1d6a63dc72f0e56 0x2fa417a4c7d86fe 0xafc12b4be985be 0xda41ca4c7f8596) (w 0x320e2bd8a989903 0x321623684750821 0x47a2bec57d0b61 0x12cc2974c878062)) (q (w 0x382297c7010b32 0xb842ccc4b5027a 0x232a644c10502ca 0x7b44814c8b98fe) (w 0x21d43274c8d9196 0x287c2d84c8f8fa2 0x14cc2bd8c831923 0x325629984bc9927))) (q (q (w 0x14cc64bc57b0b61 0x15f6299857c9933 0x28a44fc89d9097d 0x326e2d8884b1092) (w 0x1caa64ec5d3111d 0x14dc64b4c9f8e06 0x20164028404992f 0x1cda650c8bd0e6d)) (q (w 0x332624c68f1892 0xe9c2024ca3812e 0x1fc0664ca580d6 0x18ec347407f812e) (w 0x32a637f8374994f 0x30a5fac5c917e9 0x1cea655c0ab0136 0x18f42ec4cad86e2)))) (q (q (q (w 0x32c62a085b6995f 0xd0a659c6f7180d 0x15045ec43438fbe 0xb41e047df8c7a) (w 0x6542678cb5886e 0x1bec3894cb78236 0x2c9265dc3311973 0xa1439c4cbd8c7a)) (q (w 0xa1439f4cbf8506 0x199c3534cc18506 0x1efc439864c9987 0x206e3df881a8c9b) (w 0x1ef43e04cc58902 0xa6457747bd862a 0x33261958cb8998f 0x31b2665c0410bf9))) (q (q (w 0x333625f84c5075a 0x111c667c44d0bf1 0xd541a9891699a3 0xfe01f8cca99a7) (w 0x259a665c5c90bb1 0x25ac66ac9590e96 0x336632c8a0899af 0x336e17c86cd0e55)) (q (w 0x1bfc6354cdd86aa 0x109c2ec4cdf86d6 0x125e24b840e99c3 0x1cda671c63b0e4d) (w 0x33962c285b5088a 0x1012673cb6d0e21 0x196410d4ce988f6 0x33b62c485b099d7))))))))) (q (q (q (q (q (q (q (q (w 0x1782677c6db1881 0x108458a4cf183f6 0xb54465441d883a 0x21ec33b4cf392ce) (w 0x33de37f873899eb 0x33e63e888750c95 0x33ee1ec87f7101d 0x101267ec3371051)) (q (w 0x16da570c5b515c2 0x129c25e4ae395c6 0x1cfc356873c99ff 0x1cfe1d584008e7b) (w 0x330a43fc87f0ced 0x2f542ec4cc38c76 0x340e1b483969a03 0x2742682c7030e51))) (q (q (w 0x19ec3064c919922 0x2bbc32c87289a0f 0x192438b4d0984ae 0x2cda0fec1fd066e) (w 0x342e2c487178dee 0x34362c2857b0fa1 0x343e2c2857b101d 0x34462a180ef1935)) (q (w 0x2dba64ac4a71929 0xa743af4b6f8c6a 0x78c6068c0b1776 0x344e2a085b09817) (w 0x11de29f84770b6d 0x345616682c104ad 0x25aa68bc187023d 0xc9c42f4d198a82)))) (q (q (q (w 0x18f458a4d1b96ee 0xd4c17d4d1d8a82 0x348616a839e9a3f 0x16ca1edc3db0831) (w 0x1c3a691c69715fa 0xa641174d258df2 0x1312117c60b0c0a 0x28ac25f4d279456)) (q (w 0xbd2695c5b11a53 0x29cc4814a9f953e 0x1cda696c5310a86 0x322697c5b1143e) (w 0xd7417a4d318162 0x33ac1794d338236 0x1b0c3638729153e 0x34d622b868299d7))) (q (q (w 0x33a269bc54113ad 0xf641fe4ce980ce 0x334666885b49a73 0x12f269dc04307a9) (w 0x275269ec8651512 0x27945148647075a 0x111422085f89a7f 0x32668ccd11a83)) (q (w 0x32c06680ab012e 0x35161e782249a87 0x91a2c3c5870b69 0x9941024d47843e) (w 0xebc07884c4840b 0x1ac435b889a9a93 0x1ab454a86ee9137 0x352e2d88b37109a))))) (q (q (q (q (w 0x15c62ba84150ae1 0xbd22bac8511141 0x11ec2da4d4d822a 0x2926a8c1cf1a9f) (w 0x8606480cb0042 0x2a16363810d1509 0x280a6a9c10d05e9 0x18f46aac6690dee)) (q (w 0x6b414d80b89aaf 0x62c05240b9835e 0x32c13680290876 0x1bdc5504029818a) (w 0x1dc00640c58c7a 0x9b63a68bc68317 0x2a8632887490e4d 0x1c9a6acc61f0ddd))) (q (q (w 0x22c456247278ca2 0x28a444c8a890dde 0x11f44028112958b 0x1ad435d84c28227) (w 0x20161e58c3e8987 0x299261fc3a70801 0x1242dd4d5b8c8a 0x18f468087188b77)) (q (w 0x287426c4d5d866a 0x1b643774a1d8b62 0x1bbc2ba85b49abf 0x24ec312893e9ac3) (w 0x162437b8ba69ac7 0x2bd657a88b8974f 0x2cda6b2c5750ddd 0x28a4629833f0d6e)))) (q (q (q (w 0x359e2a085b11096 0x35826b4c6310ddd 0x1a5a6b0c63108f2 0x11fc5884d6b88fe) (w 0xf242fc4b118566 0x19a439e4d6d8cd6 0x35c61b785891adf 0x35ce34a8afd0b6d)) (q (w 0x2e726bac3a7150d 0x187c49e4d779aca 0x33ac63b4d79926a 0x1d743fa83b099d7) (w 0x279e4f387189af7 0x299232ec65d0e59 0x1cec22486710dfe 0x27844fc84d50e7a))) (q (q (w 0x195410a85e89afb 0x3606318893e9aff 0x2e2a6c1c4a318f1 0x2443034b8b839a) (w 0x160c2da4d858c0a 0x285c5a34d87838a 0x17342f44d89938e 0x36362e685e69b17)) (q (w 0x1b844e84d8f8c76 0x364e37189d29b23 0x1a9a6cac37f170d 0x31ba6cbc63b08ce) (w 0x31fc5a04c6f874e 0x15ac2d84d99868e 0x1b942e68d849b37 0x367e33787369b3b)))))) (q (q (q (q (q (w 0x1db2132c2650c99 0x11426d0c1250252 0x278433783c70fd2 0x28942fc445193f2) (w 0x27ce36f89f28fd3 0x368e3288a071721 0x1a3a657c5c9195d 0x1b845ee4a5994b2)) (q (w 0x36666cc8c0c9b4b 0x18546d3c3a71501 0x19c4024da98b92 0x36b603388529b57) (w 0x1cba6d7c8010805 0x12543554db18abe 0x36d65fe84c09b67 0x2e64200814b09b5))) (q (q (w 0x1304410882713c2 0x19c418414b894a 0x30f608b8c3c9063 0x176a6dbc3a70989) (w 0x2dc26dcc5c90c22 0x36ee1cf8399063a 0x16da6dec5cd0da9 0xb845644dbf8392)) (q (w 0x2b2626782fb05ea 0x370607785430989 0x16042a181cd0b61 0x37163a38a709b87) (w 0x2d0a6e3c29f0365 0x83c17d4dc98386 0x373637b888e9b97 0x2ada6e7c35b0e5d)))) (q (q (q (w 0xd6c3954dd185a2 0x36ee6dd82fa9ba7 0x2a926eac5690e59 0x2140b04aa58e8a) (w 0x28a46e04dd783ba 0x376e0e285b09bb3 0x13a26eec1b70345 0x19442f44ddf827e)) (q (w 0x17644ee868e9bc3 0x378e03a824693bb 0xe526f2c1cf1685 0x6dc2d84de79412) (w 0x119c2d74de98a62 0x37b60e085b09bd7 0x37be0f783530321 0x3826f8c2d10d55))) (q (q (w 0x4d408082e1096a 0x90c14a839c826b 0x34163288d049be7 0x17aa6fac27b0cc5) (w 0x1d345384df78b9a 0x37ee167839e9bf3 0x198a5fac61117e9 0xc417d4dfd84f2)) (q (w 0x17a458483bf0e42 0x37fe10784ef0bd6 0x332700ca210e79 0x1a8a249c493013a) (w 0x4340c84e038cfa 0x8ac1224e0583d2 0x2aa655484bc9c0f 0x216a704c62b0ddd))))) (q (q (q (q (w 0x14c46714e0b8202 0xba440a4ce38bb2 0x168629385a09c1b 0x1cb2707c11505ed) (w 0x5b41924e118a62 0x384e26585ea864b 0xbca70ac2930d05 0x2e6a70bc20f05be)) (q (w 0xae45274e1987a2 0x19ec15e86a2949f 0x91a70dc72f069e 0xf0a70ec229057a) (w 0x2cba266c031099a 0x387e2a18b29037a 0x311c1e582350801 0x109c29084109c43))) (q (q (w 0x150437b89ea9c47 0x86601982189c4b 0x17e42fe82890449 0x38a637b8d2e9c4f) (w 0x186c6b64e2b8a82 0x38b617f88e69adb 0x38be1ad874b0e5d 0x38c607580fb0ed9)) (q (w 0x1dba42fc54110bd 0x5ca3b7c4b10212 0x18c44dc4173863a 0xc5c12b4e338c3e) (w 0x5ce0b981ac9c6b 0x2af637b833f1579 0x16d271bc33d0e25 0x144a71cc47b0386)))) (q (q (q (w 0xf5a71dc161010e 0x27e461c4e3d8882 0x20ee252883a9c7f 0x39062a48339166d) (w 0x2242721c47915c5 0xe9c2ee4891823a 0x391e3fb887a9c8b 0x1ca251cca3909b1)) (q (w 0x2e22724c5630cc2 0x6dc2db4e4b842a 0x393e0ef83989c9b 0x16ba728c42507f9) (w 0x44417d4e538a62 0x395e0718b4c9cab 0x396637b858113e5 0x1bdc72dc5810e6d))) (q (q (w 0x27d62a089f49cbb 0x18ac68d88990ddd 0x11ec2db4e5f874e 0x341e1148d069cc3) (w 0x379a731c12309d1 0xd1470b4e6583be 0x181c22d83ec9ccf 0x39a603a816088b7)) (q (w 0x39ae21e827b0cc1 0x39b60b0808b0a25 0x252a737c5810b5d 0x107c2ab4e718576) (w 0x110435b8b009ce7 0xe846c64e7599ca 0x39e60f8839e9cef 0x39ee32b84910d55))))))) (q (q (q (q (q (q (w 0x101253cc35b14f1 0x199c5b04e7d80b2 0x37d621e8df496c3 0x29e2266c4330999) (w 0x184c6774a798e96 0x36163728d8499df 0x38126d1c7431b45 0x152c69f4e0586a6)) (q (w 0x32963178ca49a7f 0x37ca617c6dd185d 0x7246394df38572 0x44e313811298e7) (w 0x11426a1c1d91a85 0x1b8451c44518b1e 0x34460e48d109473 0x127e2508413093d))) (q (q (w 0x12862cf84170b45 0x167e30486c50c19 0x39722d1c6df17e9 0x107c20e46098dc2) (w 0x11462358450883b 0x1836310862d1361 0x345a5fac0790019 0x104268bc0070016)) (q (w 0x29ca72ec5330a7e 0x15a408d8361181e 0x35e66148d789cff 0x12f2735ce6b0329) (w 0x12941d38e8197a2 0x3a1636186f29d07 0x29ce380855d14e5 0x311a36ac5cf0da9)))) (q (q (q (w 0x38842ee45bf8b7e 0x209c4338b9910c6 0x17242528b471042 0x3a2621a872e9d0f) (w 0x17a45bfc43316fd 0x19446d18e8b8bce 0x1b1474587269d1b 0x3a2e32887430d86)) (q (w 0xf2c256812509b5 0x18f44f34e8f8dc6 0x1d40064e9188f2 0x3a561e585f89d27) (w 0x128c4f84e978b92 0x225c4f084d507fa 0x1cba74cc8a1167a 0x2a5a1afc65906be))) (q (q (w 0x136254bc6bb0d5e 0x15d42db4e9b824a 0xf4457345758dde 0x364e6c984d5024a) (w 0x3a7637183cb09b5 0x1aec1d2863f0bb1 0x104429c84bc9d3f 0x12f2750c76d1af6)) (q (w 0x2794514854b16be 0x1c4c00d8cfc9d47 0x279451484bf097a 0x1d743c380fc99fb) (w 0x3a9623d85748f0f 0xbec040838f0491 0xe72753c115041a 0xe441244ea9949e))))) (q (q (q (q (w 0x282416f820d1d52 0xbec1a888910012 0x13c47538161041a 0x133a004c1150102) (w 0x14c12245738ae6 0x3a9e17b82e1001a 0x14a4755c3c1099d 0xd141aa8707082a)) (q (w 0x1c1e0de8d608a53 0x14c6f18345149d 0x6f42a489e69d5b 0x26d450784790c7a) (w 0x24b44df89c3122a 0x268c7488980936b 0x15246a58583133e 0x260648d8903037a))) (q (q (w 0x22944d9862b1311 0x26d44b58981114b 0x387437586d49303 0x4cc4c085290ebe) (w 0x13c425b8ead001a 0xbc41a98355064e 0x141c28481591d4e 0x32178c1150012)) (q (w 0x2417884b11d5a 0x14c527824085e3 0xbc4705820f001a 0x14e1a2800902b2) (w 0xe3c12082270ebd 0x83c006807502c2 0x14c00481151c16 0xe3e2a4890285e3)))) (q (q (q (w 0x14a600682271bc5 0xa7c33e83eb00ad 0x293c294875e87d7 0x3aaa294c3450012) (w 0x1dbc0b884150a56 0x77c29481718962 0x141c004811502c2 0xbc40298353068a)) (q (w 0x15ce1e085728a53 0x1d5a36ac6dd12bd 0x16746e346eb86aa 0x10b437589818d4a) (w 0x1bae209839d0872 0x267e462854911b9 0x10d421589810ead 0x15cc20986eb099e))) (q (q (w 0x5c40b78a09073a 0x1d400684b10ede 0x1d7c527852902be 0xd141a9805305e2) (w 0x2408a835106aa 0x14e28484f10a0e 0xb840b8cde30019 0xbc615c811505ea)) (q (w 0xb84258c2270019 0x16c2294c11505ea 0x1b544b445739aca 0x2429482f08dd7) (w 0xbd416f825700a6 0x45402982fb0412 0x14e527839e8013 0x25820b8cacb02e1)))))) (q (q (q (q (q (w 0x4cc00640098012 0x14a64fe816085e3 0x1dbe46381cb11f9 0x1dbc0de81c31189) (w 0x11fc23d89888edf 0xa0414486949303 0x1adc3588d9e936b 0x1a541308c8e9a97)) (q (w 0x28844f94d9f8d1e 0x3a4619b87129b8f 0x64414d82771c69 0xa6e0d78a53031e) (w 0x2992529cbc90e79 0x17742ed84250c82 0x1bf42c587369793 0x49c2c98a389c6b))) (q (q (w 0x1ffe3ff83d69d4f 0x3aae2c5858f14c9 0x3ab62da841f0b61 0x2a6a757c4670d55) (w 0x13c44d246b38d66 0x142447749a591f2 0x259a4d2c9a509de 0x17f254dc96b0bbe)) (q (w 0x2141fa83fb1a8e 0x266447c88db0982 0x19dc4e389a51536 0x207443c82ab0902) (w 0x1a3422287c314ca 0x199c2da8ead08ce 0x236e14282a30d6a 0x19bc3e38e5d0b65)))) (q (q (q (w 0x16ce14282ad0d1a 0xe22346c6e512c9 0x2a2442887ed11b6 0x1f643ea89e110ce) (w 0x1cf44ec81c50fa6 0x1cec37f8c8313a2 0x232a3e9c36f0b12 0x24c41598e2d010a)) (q (w 0x13f447647d585fa 0x58c59487d9931e 0x68c58080d5134a 0x1e9c51489e1034a) (w 0x16d442a884b1092 0x19dc2378449089e 0x1bfc641873d13b2 0x263a237c5890e76))) (q (q (w 0x326a46dca11138e 0x13f446d498f9cba 0x269447648db8a12 0x263c50888db138e) (w 0x2fb4756884913c2 0x1f5415b846f0ce6 0x320c4ec81c50492 0xbf449882ff0602)) (q (w 0x21e43e587c70546 0xa14127879d0ef2 0x162439d86ff0e7a 0xbbc0fd825b06de) (w 0xbfc17e89310fa6 0xdbc2c486b30602 0xade284899684b7 0x2574237c50911cd))))) (q (q (q (q (w 0x2d723e5c2ff0ef3 0x1f566d18e2d0a22 0x26244d183f51735 0x1f5447b851109fa) (w 0x16c4260853112d6 0x1fac4f082ff1466 0x1fbc42887ed1452 0x1f564e889d90712)) (q (w 0x743f982010761 0x130423c880f14ca 0x19c43378a331d5a 0x320c39e89d90faa) (w 0x1fb4514873b0dfe 0x1f2c1c487ef10a2 0x24c43e982ef04b6 0x71418082ff05fa))) (q (q (w 0x25a41b785890d66 0x184c4b2401d8602 0x1f3c420425b92c6 0x1db23e9ce730f97) (w 0x39c0d081a3007a 0x68a073c0f502f6 0x58c01ec1a1007a 0x3ac0bdce3101eb)) (q (w 0x1e8441f80e71ce6 0x3ab422284110f7e 0x1fac3d285b10b6a 0x25a2073c7ef10a2) (w 0x1edc11247d58602 0x34401f87690fd7 0x10443d0817a8fdb 0x58c09881a082f7)))) (q (q (q (w 0x1d8c3b0879b0f16 0x3ab4222817a8263 0x27843d388490b6a 0x5ee07580f9106e) (w 0xf3433b876310f5 0x6864e38b010892 0x16c42da84451cb9 0x38c409887a51092)) (q (w 0x4c607d80eb01f2 0xffc40883a70c71 0x58c01c879d0806 0x1e9c56f803d034a) (w 0x19cc2da8855109a 0x1624224844f088a 0xe8c214884a889f 0x98412f8ead08e2))) (q (q (w 0x1e8412787cf1cba 0x177c4b5424f8f3a 0x1e9442485b508ce 0x113c1278163007a) (w 0x199c4ec81a10262 0x3e414282a30dda 0x1cf40bd80fb01d6 0xaac532403d8b12)) (q (w 0x4c62da8ead198a 0x68647386ed14f5 0x58c15580a90345 0x1e043cd87c10f4e) (w 0x104098876310aa 0x68458084d90892 0x27444ec8967007a 0x3ec07580f9050a)))))))) (q (q (q (q (q (q (q (w 0x320c39d86ff02f6 0xdbc2c481c50e7a 0x1e7c07a8768807b 0xab442a87c50f4e) (w 0x3ac07d803d0b66 0x1bfc64181c501f2 0xdbc39e82850e76 0x26943ec403d8b12)) (q (w 0xf43bc40f58dda 0xbfc17e80e70712 0x320c4e8873d038a 0xdbc2c4873b0dfe) (w 0x239a00ec7d5003a 0x7417f86e1175a 0x7600e86d912d2 0x1caa01ec4ef12bd))) (q (q (w 0x1d0c14c86c3069e 0x25ac48185df1722 0x14244ae85410a86 0x232c4b38085048e) (w 0x14c42c48e3908f2 0x14444ad40e788ce 0x16c42da80e702f7 0x22fc4288e2d0b12)) (q (w 0x1fc44ff83890546 0x7141b7801d1182 0x89200ec30112d2 0x294a073c7c10f6a) (w 0x11e434a41a188f2 0x97e2c08c9a849f 0xaae2bc85331a55 0x1e1a214c5c91b4d)))) (q (q (q (w 0x344020881505ce 0x274c00d817d0ba6 0x12f4389870f09aa 0x28a44f28ad9097e) (w 0x38ac30488b91176 0x1b842c084a50dee 0x11a41e383fc889f 0x18e640382f28b67)) (q (w 0x130a3c0cbe117d5 0x130e35e82ef0baa 0x1aaa2eac1ed0735 0x3a223c5c4950ca2) (w 0x1c042b7479b8866 0x29923cec7290e5e 0x94121479f8c8e 0x255449847a5848e))) (q (q (w 0x3cc07689088fab 0x9ec13c819481db 0x1f665b4859e84f7 0x19bc39b84430d1d) (w 0x227c455889713f2 0x88c33a85fe8fdf 0x203c71887fd079a 0x1352111ca650822)) (q (w 0x1fce36c858f078e 0xf2c1e68e311025 0x201e3b08a488ffb 0x8ac408c3e90c15) (w 0x3443c348138dd2 0x15fc2bc880e907f 0x21ee1d18ae690f3 0x1b842c9812709b1))))) (q (q (q (q (w 0x236e02583ec9183 0x255630380550c09 0x263e40787f707ad 0x27ba4d1c3e91bbd) (w 0x19a406249a58dee 0x27be2a18574818b 0x27fe2f783a10989 0xff2508ca290979)) (q (w 0x1db43ff4a338796 0x292601883be8fff 0x294e2f482190bcd 0x24c253dc10b02c1) (w 0x142c1f64a9b82aa 0x99c2ed4beb89ea 0x4e40b0426384c6 0x351e17082f29907))) (q (q (w 0x1c3a062c6110189 0x3a5a6d3c6f90a72 0xbca6efcb7b0d0e 0x19b45324e738d8e) (w 0x3a263118e868cdb 0x3a5258dca291635 0x371c42486b510ce 0x1b7c23c861b0b6a)) (q (w 0x922758c5810cd2 0x1da43db4eb383f6 0x14d45f64eb59c4e 0x3ae61e585a29d6f) (w 0x3a5275dc6df1349 0x2b640df89c70d76 0x1b7c2c086091176 0x16240e08dc69d7b)))) (q (q (q (w 0x3b0623c8e6e9d7f 0x301c348838118d1 0x21b44f28883117a 0x19a431e886910ce) (w 0x18fc53243818dee 0x2d2c5a34ec38c82 0x27ca763c70f1d8b 0x168a56ec6df15ba)) (q (w 0x11cc34b4ec98702 0x1aec0df8e949d97 0x1b7c4f98add1176 0x91a0dfc3cb0cd2) (w 0x397a766c21f00b2 0x1647594ecf8a82 0x1762759c4050bba 0x1cda102c5dd040a))) (q (q (w 0x33fa768c5850ce6 0x3b4e1d38cff8a72 0x120a439c76710e5 0xdac67b44839036) (w 0x11046a584d49037 0x3b5633786949a97 0x1ac2024ed78886 0x1bec19787109db3)) (q (w 0x3b7637b89f29db7 0x3b7e34a82610d1d 0x16da5cfc549173d 0x107c34b4ee18a7e) (w 0x1c3c20f868e9dc7 0x22ac44c89e50c86 0xdac3e24ee5913e 0x12947514ee786da)))))) (q (q (q (q (q (w 0x1d342b28dce9dd3 0x3bb63dc82249dd7 0x17ea777c10d1cd9 0x19a44f98ef18d6a) (w 0x29ee0408a7a9de7 0x3bd6143828b0bf5 0x2dda77bc2670d2d 0xe9c5134ef9874e)) (q (w 0x3bee02584e8944f 0x1f0a77ec0fb0ec5 0x10441f4eff8a76 0xeb467084bc9e03) (w 0x364c1e88cce875b 0x13542248a34999f 0x333c4074ce18b1e 0x219c4f084a50ec6))) (q (q (w 0x1f3c4208554999f 0x1104299880e8aab 0x16d426a8ead0b62 0x1c423e7c4a50dba) (w 0x1bf444748418c92 0x3c1618a82dc9e07 0x1cda783c30f1261 0x3c2e3968f098dea)) (q (w 0x1c421c3c3870e79 0x19a46cf4f0d8df6 0x76c0f789249e1f 0x3c4e0b381aa9e23) (w 0x3074189828b06e9 0x104278acc27146a 0x162c2c786f71dd2 0x3c663f383749e2f)))) (q (q (q (w 0x3112420c3371081 0x2b9a78dc10d06a6 0xe7a78ec3a9078e 0x4ba78fc3550e9a) (w 0x397457f87930006 0x3c6a790c5330846 0x7c44624f1b83d2 0x3c6c4814f2383d2)) (q (w 0x14c42e8895911ce 0x3c1c3768c570a86 0x30bc0aa89c512c2 0x3c9e78d890e9e4b) (w 0x37c28982170315 0x7a44ef82fb02c2 0x1344481810d1c0a 0xa4409188e71e4e))) (q (q (w 0x14c478384b70dda 0x25642a0854319a6 0x5544e289611e4a 0x1cac591839881bf) (w 0x1bb406f8c568317 0x18ec67840df985e 0x2b9a66dc72f19b6 0x153607b853b0a9a)) (q (w 0x33c622084490d1d 0x1042792c15512c1 0x7cc1364f278746 0x3c7a794c8e712c2) (w 0x1bfc6564f2b83e6 0x112437e8410995b 0x1552796c73d0e76 0x31ac39e86fd0892))))) (q (q (q (q (w 0x3cc633d860e9e5f 0xe8c78e87fd1e05 0x1ff607584a5074e 0x2e7407b81bd100d) (w 0x11243e84f0381a2 0x1ae435987371e0a 0x11040cd85b49e0b 0xc4c39d4f339e5a)) (q (w 0x3ccc72e4f358dfe 0x1e4c72e4f338a7e 0x32b439b812f0892 0x30279bc0410dfe) (w 0x1ea41ba81d51982 0x16d43b5878d0fca 0x3cb4220844b025e 0x14fc0208e5d1e66))) (q (q (w 0x38ec46540c19e6e 0xa2411c41d591ce 0x37740ea42899982 0x17dc11c40a98152) (w 0x2a471c82a907ae 0x169439e82890f8a 0x239c79181d48153 0x1f1415480be83ab)) (q (w 0x2a41b9819b033e 0x48c3e887c30ff6 0x11042da40a98082 0x4bc0ea80a90386) (w 0x1e0c3d0879302c6 0x14fc4ac8f370182 0x5400c84bd192a 0x3443c380110036)))) (q (q (q (w 0xc1406f8f0301c6 0x214426a8041138a 0x1e1451489e113f2 0x228409187bb0f4e) (w 0xa444518899112e 0x1bb479285a50dde 0x129436e84d1096e 0x1f442e540159e0e)) (q (w 0x223a054c3c70796 0xd6c4ac40bf8b96 0x14e440740c19206 0x159448340df8a96) (w 0x19442f7419f9306 0x8e679384bc83ab 0x12f426a801b1e01 0x226444b8a2913c2))) (q (q (w 0x129436e86ef0522 0xaa661989668513 0xf3478e43d786aa 0x78447e444b8746) (w 0x15542138ee28bef 0x136a2aaced70a42 0x1e3c2238591025e 0x129471880050822)) (q (w 0x52002c0eb01f6 0x19a405f40158b02 0x1b242f340bf8e62 0x25843a489668b23) (w 0x1536074854c8e63 0x1dae00d844b0ffd 0x1e0e20f80110809 0x201a00ac2330029))))))) (q (q (q (q (q (q (w 0x2a46e6478581a2 0x136c0698447131e 0x1e3e4f087850f0e 0x238200ac0151e49) (w 0x1ea650d88f103ca 0x29923ddc2a30729 0x27946648e911dd2 0x2f645ba87189983)) (q (w 0x2f663858c9c96eb 0x13021a1c7670685 0x75c48d4c9d8a9a 0x125433386a89b9b) (w 0x2dd64f28b749bbb 0x38ee1a981ef14a1 0x18f43778b751131 0xb4462f8c5096eb))) (q (q (w 0x285c74e4ed78eaa 0x29f61078a7c942f 0x3c4448681e511f9 0x82c32a85ee9dc7) (w 0x29dc193883c9e03 0x92241ec20f05f6 0xe52781c3bf0102 0x3c765048f11949e)) (q (w 0x922523c1df148d 0x3922791ce650416 0x293c53a8e670e06 0x3c7c52882b90f32) (w 0x5cc0d94e4986aa 0x239a0b9c137016e 0x389a78fc94301e6 0x25c01a403f807e)))) (q (q (q (w 0x1c6619a8718806b 0x20f64b5883d12c5 0x3c9e15686410d2d 0x20f42e8850d16b9) (w 0x38c00a893112c2 0x12f41d089e5185e 0x1b7437788991452 0xf3426d483d894a)) (q (w 0x3cde2e485dc9e67 0x2d2446f80f911c9 0x26c04e86609693 0x3279cc1950e5a) (w 0x59c0b282570142 0x2432050c1950322 0x23122fbca930bee 0x231a549c1d703ba))) (q (q (w 0x2a4e54988fd03ce 0x24e279dc30d11cd 0xb4c1234f3d9cda 0x3d0631e85e09e7f) (w 0x30a7a1c20f1bed 0x6540d3834f0576 0x2820d3c097031e 0x75c48e40a1869e)) (q (w 0x79448d434f948e 0x3c460b38f10948f 0xbec366820f1e71 0x1e1279cc36105ea) (w 0x734144478581f6 0xa2625284bf0b62 0x16c47a2c1b71cd9 0x30bc45080e310a2))))) (q (q (q (q (w 0x1bb426884b70dde 0xa4409185a50dba 0x28a418082889e8f 0x1bbc45088511132) (w 0x11fc46542898dba 0x1d8c0e287ce9e93 0x10406880fb0f0a 0x3d2e25286dd09aa)) (q (w 0x176a5dfcbbf11cd 0x48c1484f4d83f6 0x3d460b2829a9e9f 0x3d4e08281170019) (w 0x1be44064f5591be 0x235c705800c901b 0x3d5e03a80850102 0x20403a81650019))) (q (q (w 0x2d727acc1610536 0x32727adc3a114fa 0x14ec25283c70896 0x327600a89308a77) (w 0x3ab46d084410821 0x51407885b51932 0x18ec2ed4f5d8b02 0x13442d285168bb7)) (q (w 0x295228bc4b70dda 0x3ce410480a30d9a 0x273c17d819505ea 0x2eac2988dee94ab) (w 0x344b3896302ca 0xd4c4e78ed71b96 0x38c5df89611236 0x162c4078763006e)))) (q (q (q (w 0x3c40728ee90b1e 0x27944738bc51dc6 0x22645148c9d0dee 0x164c28b86dd0dde) (w 0x12ec7a04bc592b2 0xbec47981fb1756 0x23dc62580e31b96 0x23c447087a91dae)) (q (w 0x22644f289db0dee 0x3c423d4c6dd0dde 0x824625c91b184a 0x240c1a982fb0322) (w 0x129425f8531193a 0x1b7437788991452 0x3c4661885931dc6 0x1360d8804d035d))) (q (q (w 0x6c648d8c4b184a 0xf9c63388db0481 0x2594333822b0c1e 0xe541b489a50e72) (w 0x82416288091ce6 0x3476b89670362 0x1b7426889611236 0xd4c37b85930aee)) (q (w 0x27e464e8105022e 0x3b8c36e86ef112e 0x145c78889030b26 0x3c720d8cbc51862) (w 0xbec104816782ce 0x1324d2c3531bde 0x2562026c1671412 0x59c0c841b18362)))))) (q (q (q (q (q (w 0x6c60d88942978b 0x2bc62f4832715e1 0xe5421d82cf0145 0x59c5048bc5031a) (w 0x291e5238960978b 0x25aa612c74d1c91 0x312e4b0826d84da 0x25846f7cc2512d5)) (q (w 0x6c4788ca471c93 0x256464e85170b26 0x37c78a41b19286 0x1ea407887630fc6) (w 0x1124148804101a2 0x135437b89f90e6e 0x1b74377889713c2 0x49c47347a9894a))) (q (q (w 0x9b23d4c2910f52 0xa42136c9611dc6 0x3bc1368ee3824e 0x145c3d480e311ce) (w 0x172a136cc9d0362 0xc545ec888f0bea 0x27e439b8f351e1a 0x17d44c743158dee)) (q (w 0x4ac782844b111e 0x1f94145804106ea 0x27e439b84490fa2 0x129436e89e109aa) (w 0x1cdc22487d1062a 0x27844fc84c109aa 0x152c29c8a2913ca 0x30bc1488899112e)))) (q (q (q (w 0x129437b8c1d0dde 0x145c78847a98dba 0x6c413687a9193a 0xd546078a7084db) (w 0x2f6677188e68a2f 0x2e96298863b1749 0x25640d88bd904d9 0x269448141b19286)) (q (w 0x258448d85310a9e 0x9b63848a1b107a 0x9b241ec7551c75 0x8e2136c5810b26) (w 0x312a11cc54d0eda 0x164c50d80e304da 0x2a444749a58b02 0x9b408689028153))) (q (q (w 0x922136c9a51862 0x26961078e67149e 0x327450d826d1c91 0x9b62c985810362) (w 0x2f6603a813702c1 0x8e2607c1331ea1 0x256211cc0f701d2 0x2822136c94304da)) (q (w 0x393c1cf8c4b858a 0xd245278c509c77 0x1d3471d8e4986b2 0x7a45908f469c9f) (w 0x6c464e81f312c2 0x3bbc4814ee384da 0x3d1c14885430246 0x1bb426884b70b4a))))) (q (q (q (q (w 0xbec11f83949ddf 0x1f44429887e847f 0x231429c84bb0796 0xd4c60b8c2714ae) (w 0x1124145823f064e 0x135451a8059010a 0x27844fc8b3d02c2 0x225c45081231dd2)) (q (w 0x1bbc14883691132 0x129437b8c1d0f52 0x9b47718eef0dba 0x3cf211fcc9d0362) (w 0x1bb426884b71e9e 0x3bbc11f8def002a 0x32740d8826d1dc6 0x37bc7778960847f))) (q (q (w 0x3b8c11f80e30f52 0x256413681b1193a 0xea443d41b19286 0x394078876c847f) (w 0x1ea679d81b084db 0x174c44780d305b9 0x12ec57f8cc9164a 0x34e3e886f70036)) (q (w 0x159452a87491821 0x29dc57842dd86c2 0x19c439c487b85f6 0xe9c773864b10ff) (w 0x34c7488cc1164a 0x279436e84a50976 0x3ba43e8887513f2 0x14344ad40d38dee)))) (q (q (q (w 0x2cca52bc96110eb 0xd742e887111c3a 0x2044e7878f064e 0x2f64607800d001e) (w 0x15dc48d890312ca 0x3a741e685f70286 0x27844f284db14ae 0x16042c9858b0dee)) (q (w 0x4bc00080fc8f1f 0x14c42a7878f01a2 0x225c25280d3097a 0x162c2c98c9d1452) (w 0x1e2437b8ee90b1e 0x1ea40a18f170f26 0x1b740d886ef1132 0x2d74107887a8003))) (q (q (w 0x42608a5707e6 0x279451484a50dee 0x160436e86ef1132 0x25aa000c7a9193a) (w 0xfcc289890305ba 0x1bb425284d1096e 0x1b7437788991452 0x1002069c5f714ae)) (q (w 0x27841e684db0072 0x3f64508b3d112e 0x12ec069854d14ae 0x160436e86ef094a) (w 0x1ea464e858f0b26 0xfcc7ad40018002 0x425e8c9d05bb 0x1b7437788991452)))))))))) (q (q (q (w 0x1ea42c08a57094a 0x130416e8a568003 0x226451484a50002 0x1ea42c086dd0dde) (w 0x30c44814001993a 0x31a41b6822485bb 0x389c33486b50bfe 0x259c70389650796)) (q (w 0x83c01b807503aa 0xfcc5ae896b001a 0x225c4fc8867002a 0x13041d081110202) (w 0x226451484a501c6 0x295c200c6dd0dde 0x108c3e887b705ba 0x38c0868c2f0982))) (q (q (w 0x226451484a50002 0x160436e81b10dde 0x1ea464e858f0b16 0x1e3406f8cfc8003) (w 0x1bdc60e812f06da 0x27e466f88991292 0x278425284d50082 0xa4436e86ef112e)) (q (w 0xea407b80d28a9b 0x13540208c9d100e 0x1fcc14880d10a9a 0x1bbc44b89e1094a) (w 0x6c400081430dba 0x1a7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,54708357918054401754964020),(2,465525885987833413378274718258694285598726),(4,8265100717857529208985),(10,544992735355641897),(14,436884902009806879),(15,130868728892618215167950853),(16,515044718053547161499015979150),(20,66800826099900788803485832),(26,59243416400319521383055493),(30,16711852118),(31,7261830582517546880698291272876055),(38,4503172833691694953947636771823751),(39,113260906135695),(41,9445602263833949577376),(63,62871559003799854209179781),(72,1121523314164293729),(80,626464157218668824716580651142),(84,562166743273898010051351864750643515809842),(92,549707643026093256057979797638),(95,8377635457527363615099092881522738),(96,139100905013276),(98,37783285803521946683949104),(105,2018425717868749359752153190922316399692202005),(111,1783494178157273166),(115,2140029502325107515398),(118,954848886466486293),(122,136894969708568),(126,933442456770169984418637709319),(129,117108257235078),(137,309519165702320285048851537928),(152,3925083617560566471589550005263599934560911392),(154,968373436022988947),(164,1711436585126035516),(165,2393581851056341321034930111848468),(166,7748182561631967943457841244282924),(167,4868342870219668704828303776424020),(168,37782916774054983438467132),(170,1843241),(179,477901681024119831346986328219),(184,3914970572158736879470971823734916),(185,4503234736435614099234905578946695),(189,16711360584),(194,435803256654214220941869826184),(197,7748514370367727743964418759639134),(207,9335047906772287815708),(208,279807698175895012606894129200),(211,344402312521997222101737868195732145635461),(216,4464580488033418608692),(223,36876406930837840591511625),(234,1139543212245418148),(254,2535603289261842402432283144724521),(258,7221260807318735326679160785797124),(268,887308094182588581),(273,2194621922103749643677427516607445072764492283313324916757),(279,9076838540037124849798),(284,6896242120141338596751410664218630),(286,99517815898244),(287,27203967239142594794635270),(295,111225344864159682557190192),(301,126459139006569),(303,29319845718424221030547476),(305,13134550210374361653293),(306,37480832969667857997201445),(310,1842018978516606982),(317,8744747577974843482260),(324,2454429082889943008314411484454936),(328,4464580491881843695638),(333,4503239673990855957787666187206804),(340,9445872513899338104944),(341,29319808824936074953621524),(347,1121528258879160404),(363,8855301943827497287845),(364,309521886228293921513503588400),(366,47152719195981700557086740),(376,716156463525970052),(394,4605653842942383308450305517975745736655495227),(396,9298023808193998979227),(397,66497856775239681491239059),(400,1108009767241474203),(402,75564874335441879278280851),(417,19345063877848428137775132),(423,5940558740992907526172),(430,103915996954781),(431,9445872508950931742893),(433,139103053660317),(434,15790975944126590918748),(445,67102467322050530428240014),(448,108505704505395335228334145),(449,4612122915425703477313),(451,14093807919954517172257),(455,85770296369245),(470,881516070503235683983752314957),(478,1031448573777313925),(491,77380587633863378091810928),(493,981902929958609095),(494,8523404684932469547160),(501,40047841438432966402568670886589694087),(512,3278455936700697349822617461994741277206847553),(520,224306412503116),(526,15385052987366054699085),(532,257522661737839327822798422036),(549,27204041057644087159070738),(551,309518259008063673663643885592),(552,1860048774350102601),(556,141304224751680),(557,609136323133382041686701817990),(567,16711852056),(571,12986944723789791100945),(577,33853465129440271045066768),(585,72845344589573134576918664),(587,8892235975917911023752),(591,1080987069898621072),(592,123160269340830),(600,788222854730760324),(609,51177813389013529809865595747207389204),(614,125359158239381),(619,1540282755446259734),(622,3579060210201176285204),(624,12544222866021097381908),(651,9445872497404247711892),(658,126941712488478997090025498),(660,5903674260050381176964),(662,1008928926440472731),(663,1139531116677685405),(669,6896249548386147876785719255121926),(678,20771641863221293504479641578013655058),(682,7464233777429549249599166499651612),(693,1589837746590695486),(696,1135030266232471708),(697,36574359943371621858508832),(698,36574359943371621724192800),(702,12986944727088862855199),(707,12986944721041146249247),(712,138004548853956),(716,7932901679850289528979),(719,130857387475110),(720,1008928926910234782),(721,1612350795918647366),(729,99135754568063921825587268),(732,74357239909522245437104278),(733,1108012517093875847),(735,12581143384562709635110),(741,222108194734179),(746,77378373754336014173970577),(749,13135149190774271000612),(751,9335174030111373131952),(768,309517654545131344502293340220),(769,7748358370275519288229152630349873),(772,1720443784515035223),(774,1035953266741813289),(796,846776246754943110),(806,37480832969667857997201452),(814,9335178527112722612397),(818,77380550699847784177467564),(822,279808000370424894123485380652),(838,16712130662),(857,210013029646387),(864,15790962431127678763058),(874,14362288247),(885,16644751479),(898,3579060210201176481821),(899,299617156988141719590401204253),(906,4868332964281059952614886513688712),(907,4612122919274463854624),(908,14020088505352482988085),(915,9445872513900143747292),(920,141304223629408),(926,210014103650366),(927,99135754586070623149162501),(928,945894392933638166542572634174),(942,213856219611140),(943,106115557138606),(944,216055242866692),(945,218254266122244),(946,1896066026362781716),(947,213858904293420),(948,222652312633348),(949,16949482578549265417196542980394205190),(950,224851335888900),(951,711654512695975969),(952,1878051627853185044),(953,1067469673342738564),(954,202868016463976),(955,11400650838089163833364),(956,16710795288),(957,37783433282889047305846804),(958,3579082729299630407712),(960,9445746381770133455005),(961,812120101273960655710389968901),(962,25691629156803867679301638),(963,15717068780756244143063044),(965,77380587593330983593124016),(966,3252503),(968,1153060608666992819),(970,4612068869479717904404),(971,2109568691251538281200733216997384),(972,1153060604975915181),(973,1153060606586691772),(974,633901773380077451713015414940),(975,309517956776577237110430744620),(976,3350811),(977,3547421),(978,96768366002309),(979,3547423),(980,5608355191143059333172),(982,3252517),(984,3350821),(986,3252519),(988,3350823),(989,869299194304921649),(990,2324523968508660645906),(991,213861052039244),(992,217707194990636),(993,216060075294796),(994,222105241501740),(995,224854020571180),(997,191870819483724),(998,3350833),(999,8032705816201340521614119382196256),(1000,222657145061452),(1001,307037240588872628475169177628),(1002,136351522816152),(1003,1067469673342738569),(1004,8781690619463803961513),(1005,3547445),(1006,3252537),(1007,1032479775865302696979031826468),(1011,3350847),(1012,103669742959008987713650758),(1013,1819479540909793286),(1014,487303957653347351236924142602197741510660),(1015,113945760035719670531948623),(1016,3547457),(1017,12618117929806504517705),(1019,3252551),(1022,562166078031108276540509980564527830441990),(1023,30830486416546749686530052),(1026,34155954825245761330094088),(1027,1106912743459221716996),(1028,124807187701924),(1029,124826092304153396034289690),(1030,126035128804232467466305562),(1031,217709342736460),(1032,9076838540038265684103),(1033,1040455773166313607),(1034,15385134061506068627506),(1035,3318097),(1036,4501537032072843501599),(1037,1720439936224075835),(1039,4464575988282216226838),(1041,309520676343139992123599929364),(1042,1711436584052219964),(1044,2140029502323630850052),(1046,2924887),(1048,99136086640974748803342353),(1050,3514711),(1052,4422080338314117699579800034803847),(1053,31133566489239492302766102),(1054,8892344059559182409885),(1055,15717068780757343856017412),(1056,14020088513049668362285),(1058,192970331111500),(1059,1026930674324283433),(1064,3514721),(1065,99136086640974748669059080),(1067,623994626029937016361509421204),(1068,77380587633869427754893516),(1069,1031423831812767891),(1071,15385147560759206117436),(1072,3449189),(1073,3481957),(1075,3383655),(1077,10201079849),(1078,3481959),(1080,12080586817),(1081,200664764760108),(1082,15100747848),(1084,1783478785128718412),(1086,983027758704023976658423955460),(1087,14093861976347406483503),(1088,33854018585804027250196524),(1091,9445602264932722991264),(1092,99517749108884),(1093,846776246755106969),(1095,15237560108916392214578),(1096,959366238378991749),(1097,131956697145449),(1098,8412616104406569263134),(1101,4612231011163079073852),(1102,139101174472878),(1106,1080989268317249641),(1107,125357748330601),(1109,3481969),(1110,8412670170691841892436),(1114,36573585103549984395231254),(1115,12618117933655130808342),(1120,1540278906819698713),(1133,963883583378350217),(1169,117658348167263),(1179,963862685744357416),(1186,1080990362527146085),(1188,1720443782971269151),(1189,62870636662092569238446216),(1194,1108016365720846471),(1195,8744567407048492089396),(1216,1080973868241920017),(1223,30830929165428868883472390),(1231,9297861653862831333392),(1233,74357461301979076927676551),(1234,1031430429688012936),(1242,13577312602188096593959),(1250,11275280449),(1251,12618036868861838114889),(1252,131949516365927),(1253,131956831363177),(1254,900799097895395409),(1255,846776247090651269),(1256,1720443785051881534),(1257,12618104422856248696854),(1258,114860497212369227316109380),(1259,37783101282031965672382500),(1260,210013029818430),(1261,3416421),(1262,279807698323500494243930701892),(1263,869294245831483545),(1264,3383639),(1265,2810185),(1266,3416445),(1267,37782916796576829731733536),(1268,37783433354953239219109968),(1269,37783433354953239219109920),(1270,37783433323428041827393568),(1271,299617156656100321316296720413),(1272,990909030103941189),(1273,1720442135448969310),(1274,12544348973408069525524),(1275,99516071190662),(1276,3383679),(1277,3137917),(1278,87421443301508),(1279,102767402561860751554420756),(1280,3121521),(1281,309521886228302930912586989648),(1282,1157564209166024768),(1283,1153060609405583580),(1284,106115691282591),(1285,108203214782563847118823494),(1286,136899466002504),(1287,84120693276744),(1288,1878051627853299780),(1289,65977140707352),(1290,210564597858408),(1291,12581143376865792696342),(1292,4612235505416387600413),(1293,869283249036984350),(1294,292183169190877664491052728342),(1295,3137889),(1296,1724931989905735712),(1297,1544781406935744532),(1298,2941271),(1299,107598235323379625314820132),(1300,3416405),(1301,2892117),(1302,1139543212245663940),(1303,864775246732394560),(1304,292183169190877664491053039648),(1305,99135754595085519656919108),(1306,1720443785052012638),(1307,3449173),(1308,14094852763866106617878),(1309,7047444454062500708488),(1310,1535780805421957152),(1311,1720443785052012606),(1312,837769048171552933),(1313,13490135124),(1314,10268344392),(1315,106113677393950),(1316,954875284611965077),(1317,57429843203460139597349006),(1318,689132662241525788),(1319,106115355779241),(1320,9445818439364976648352),(1321,8707894651362471149736),(1322,5132043907440586469611377580548244),(1323,10268442696),(1324,14130714927699797540944),(1325,3023207),(1326,84122639433780),(1327,13134635780416750518308),(1328,9445872508951536042172),(1329,1031427680909017257),(1330,3320765255823988736044),(1331,103366241001619),(1332,117110606307475),(1333,959366236432547972),(1334,9445818439365111021737),(1335,846776247359185044),(1336,9445872513898734166197),(1337,1153060607526084765),(1338,9445872497403912134830),(1339,124806717800596),(1340,1139543210634780829),(1341,6235720159176139391109),(1342,1031432078955454612),(1343,2924885),(1344,257522057164249056065618214932),(1345,8855464059666629992472),(1346,1139546507558756505),(1347,29319845709414273399390228),(1348,3514709),(1349,9445818464106471563440),(1350,9297843613625530097688),(1351,1085473624411111560),(1352,725165861937872960),(1353,725163654659670032),(1354,3449209),(1355,4464580494630958309396),(1356,1720439935150547006),(1357,1843368),(1358,9335052421375286984858),(1359,103366241173637),(1360,9335178533710396661980),(1361,1040428282288341127),(1362,9335178538108174377117),(1363,8892402623948336406704),(1364,36574359943368872475377732),(1365,869294245496037512),(1366,9445872508950126370985),(1367,115465033877619942432948246),(1368,118207768879236),(1369,9445818464102981640328),(1370,1085473624411127944),(1371,9445872482559699689625),(1372,37783101313563760603562032),(1373,117110136283270),(1374,1711436584387518493),(1375,208915598639164),(1376,106389051217826614903808017),(1377,208915598770236),(1378,12581242474750769070140),(1379,623994626362140554120622637228),(1380,66498779337639292866560134),(1381,869298093920936096),(1382,86321931657350),(1383,77682782100701645718757512),(1384,554661822473859659052858130574),(1385,1031448573777617060),(1386,1531305793096949828),(1387,33854018585810625662386222),(1388,3449175),(1389,3137879),(1390,36876406926329292692013126),(1391,3449161),(1392,257520848090832965900827885576),(1393,257520848017045989606123896840),(1394,257520848090832965900962103304),(1395,3320765255821304053764),(1396,257520848017045989605989679112),(1397,9298240002969432588484),(1398,9298240007366002417800),(1399,139100905971886),(1401,1932097572764778528),(1402,1724947384947671100),(1403,1589839396126556220),(1404,37783433305410893599178784),(1405,1855551774141546556),(1406,3023201),(1407,30226466255621554296102916),(1408,1540284404713799750),(1409,1589824000614875206),(1410,2793801),(1411,62870636653085369849487502),(1412,1139536614974398628),(1413,66497856775238581375606917),(1414,8191210140077483212833),(1415,12080128025),(1416,279807093712985204192258031633),(1417,13134568226422340083780),(1418,126034501659974905484714052),(1419,1724931989905834064),(1420,129757741858885),(1421,126039224589476448027975762),(1422,3121495),(1423,135802303979668),(1424,85768417288277),(1425,1720513059183575134),(1426,208915598770268),(1427,9335160511064878760114),(1428,12544222866021097578525),(1429,17181909223),(1430,8412616123095850721344),(1431,1535780805556273184),(1432,1026918033095172228),(1433,131956697178221),(1434,12987016787981905764384),(1435,37783433305411993916112928),(1436,1544788004811014176),(1437,139104933036096),(1438,3514697),(1439,3547417),(1440,1153027619291390109),(1441,12987016787982039646225),(1442,227806659853984634505198206984),(1443,12544240884268099321929),(1444,810733705034899477),(1445,3121493),(1446,567044848352607465658708041748),(1447,114860497212360430753120276),(1448,3579082729299831734292),(1449,1153027620096827559),(1450,10200981545),(1451,1153054011731837009),(1452,8412616116498780954676),(1453,37783433354950489835978772),(1454,125357748035653),(1455,14020088513049064480837),(1456,1085497264380436561),(1457,125905154768936),(1458,1031448572635545640),(1459,141303956250688),(1460,1040433780048076967),(1461,8523247041900530950301),(1462,13134635782615975370820),(1463,1080989261941514281),(1464,105015844151461),(1465,257520848017045989606124191776),(1466,3671482606295977325805707461435484),(1467,1032498818955718821412696924228),(1468,279804977834523939713378205728),(1469,99136086627470547662479430),(1470,29319587432472643843104788),(1471,995412079304810661),(1472,2924873),(1473,16644571177),(1474,12885237785),(1475,12886278169),(1476,1139536614974136484),(1477,29319661241973536102719517),(1478,12886376473),(1479,1139547610426015896),(1480,139104933036273),(1481,139104933036225),(1482,141304224751728),(1483,864776896871931929),(1484,3481929),(1485,1540284404713824326),(1486,12986944728738130296861),(1487,12987070831177568067609),(1488,86867257270295),(1489,954849988931477588),(1490,4807478276998608022239750069190676),(1491,563003283292282909),(1492,29319919505397767626555414),(1493,14020088513050473963612),(1494,16711360598),(1495,12618036865012607475737),(1496,37782695435645196773670965),(1497,16711360596),(1498,108203214782563847118676038),(1499,14020088513050473570349),(1500,1544788004811014224),(1501,9445602264933125587089),(1502,12544348966810663755796),(1503,85772108210197),(1504,131957435981998),(1505,12544348967910376710164),(1506,3914970570949589658394512000712836),(1507,9445872482560035258516),(1508,59152937982236026147248892085931458596),(1509,136905708413153),(1510,136905372786913),(1511,1121523316177813670),(1512,12581147876616525348872),(1513,131404458836126),(1514,3121509),(1515,881516070503235676836121051156),(1516,6235720160275651002503),(1517,4612068869479717904409),(1518,35666780080896418227863572),(1519,1040457422433992870),(1520,106115557081245),(1521,1062975421308764229),(1522,886400735609443500038719873062),(1523,34155954825250710810312726),(1524,1026924081684324520),(1525,1121520016099434630),(1526,4095641104608263618604),(1527,12654934849062871531528),(1528,31133234447846165530722324),(1529,16711950360),(1530,905316443633033348),(1531,13577312604388730921008),(1532,108203399286036679835312198),(1533,12581242475300793319484),(1534,12581165904211053658180),(1535,7221171720671603667255883295662148),(1536,138548934615101),(1537,14631403599),(1538,9445818439364976574623),(1539,14020088513050473963580),(1540,1720439935486115902),(1541,1153027619626934417),(1542,1153027620096696465),(1543,549711874266461908909560070291),(1544,841876607301413200737071677508),(1545,99135754491495030840434705),(1546,77380587534764394274947232),(1548,626473226044032464684051505287),(1549,75564874335441879278280861),(1550,563016480854884414),(1551,103366240837765),(1552,103366240018453),(1553,1153027618216861757),(1554,9335065917328211648672),(1555,563016480854868028),(1556,1035937873579024425),(1557,1080990368634101844),(1558,1080989263015518249),(1559,4464580490782332067860),(1561,9445872513900143747260),(1562,1031427680908976276),(1563,85770296336469),(1564,1720442133703827487),(1565,9298023808193663434908),(1566,1031423832416821381),(1567,99135754586077220420763656),(1568,108203214782563847118823462),(1569,16643530793),(1570,564567155771003225575670390932),(1571,13208332683068834390054),(1572,520012606274994458467215622316329590833232),(1573,869299743322611871),(1574,4612077878328240087065),(1575,105564391800896),(1576,9445746381770133438623),(1577,12544348966810663952413),(1578,1108016365720871110),(1579,16644472873),(1580,1139516821416157327),(1581,9298194926832661831741),(1582,1080973869852729385),(1583,9445818439364506919072),(1584,1130533264211607716),(1585,1720443782971244575),(1586,125355601207437),(1587,1040442026653720711),(1588,1720442135448969278),(1589,1720442135985766462),(1590,3136320334185749331972),(1591,102762421323924269040902169),(1592,99136086640987943144554504),(1593,3579051200253008257049),(1594,1080994217999302821),(1595,77380587620358628872519861),(1596,9076766473646993752159),(1597,77380587534779238151790760),(1598,1157561459784024129),(1599,106115355779217),(1600,869298093987987519),(1601,7932820615056929751176),(1602,1837530776884428881),(1603,7822306782151550607506),(1604,968373436358566035),(1605,106115355779088),(1606,106113676836880),(1607,37480722248671019093557292),(1608,37783285731459404239716384),(1609,4353868500592792944672),(1610,1531277205727518788),(1611,1585320401255530525),(1612,1585320401255964704),(1613,29319919527918514005606420),(1614,756671264831758421),(1615,1153060607593251003),(1616,1909593320134131806),(1617,62870636594536924620849285),(1618,99135643833552435346219033),(1619,13577871053491706593360),(1620,11732683208822041722910),(1621,435807185773826451725500874887),(1622,1720439935150284831),(1623,107599010140684363347304516),(1624,12987070831176964505632),(1625,1711436585461653564),(1626,125357748953229),(1627,4624934147632914851794182187778205),(1628,1711436584052031547),(1629,1711436584052023325),(1630,1711436585461653596),(1631,1720442135784071215),(1633,9445818447610508075117),(1634,33853243727977340482420752),(1635,1139542110049312935),(1637,13134568226422474448964),(1638,841829755485587614731245502468),(1639,37726326899145225320353093606702550300058722549764),(1640,7261974183562103984810181383544864),(1641,869298644079050780),(1642,141304223629376),(1643,141295566585920),(1644,9335137999112310874271),(1645,59155838735751448907120173000556322884),(1646,77380587498735597255950484),(1647,1720441584417775675),(1648,115465033909158333964238927),(1649,7221171720673890716718013046562884),(1650,115465402830529009944223776),(1651,940942028867007175288410374204),(1652,99135754568056224505602065),(1653,77380587620352029118341288),(1654,1585320401322639391),(1655,13208413752811003355174),(1656,13577312604388730724423),(1657,106114751266832),(1658,14610325770565971460142),(1659,1720439936224051259),(1660,33853944789827131569438764),(1661,30830929201458765682499590),(1662,567611759686241274672854494478475385257990),(1663,1531292598890307652),(1664,14056905430107817787460),(1665,1153027620096835647),(1666,9445872508951535780027),(1667,9076883578782177681577),(1668,77380587633869974691815598),(1669,4612122918172804513823),(1670,222657614962764),(1671,217709812637772),(1672,3579091735398031007769),(1673,12987070831177568526368),(1674,132504104681649),(1675,8154415732221512163463),(1676,138544975421525),(1677,1032496701269499159556171407428),(1678,1032479775865302696979031826500),(1679,869294244891959444),(1680,9445818439364976574609),(1681,2292179711696774801765023678332960),(1682,1711436585126035547),(1683,1589821251701473300),(1684,1589821251701587988),(1685,29319919527918515347783700),(1686,77380587633836983369572437),(1687,36876591425296876916408352),(1688,62870636662092569238446220),(1689,959366238379032733),(1690,131957436063918),(1691,37783101282034714451451940),(1692,54504960150234700186573878032471719942),(1693,12027664488512367419431),(1694,1607835650211070020),(1695,1878069770868924493),(1696,108203214755541699263078479),(1697,62870636590033325060661384),(1698,88859848099756237056704551),(1699,103366241058963),(1700,12544240884268098854917),(1701,945889557525548140653600972879),(1702,959370086871089305),(1703,12986944728737324990481),(1704,12986944728737324933137),(1705,846776247694631065),(1706,37783101313563761341857872),(1707,37783101295548812942344272),(1708,1693419988264476745),(1709,309519165997544756920166334510),(1710,2535581006341135292622127065735221),(1711,25233924200),(1712,36574359983904018504687648),(1713,8855464068462723014696),(1714,194071923441768),(1715,37782510954692559136620573),(1716,1693419988264558665),(1717,111225344855152483302244369),(1718,108203214796074095909396553),(1719,1720437186975481918),(1720,14093821435703349223455),(1721,279807698175895011507852148768),(1722,250093207781356229803358027796),(1723,299617156656100326264434589725),(1724,1035937876733272169),(1725,30225949719762040749342724),(1726,68623788886532374791831742695810252844),(1727,1085493419445756077),(1728,8855193826645483528232),(1729,9076766467046702309459),(1730,1121527164602957921),(1731,12986944724889504325663),(1732,255046176938135870873455444041),(1733,129757876101284),(1734,129757876101316),(1735,127008962543725),(1736,1720443783441211454),(1737,3813588059341640455246402002354841704428781572),(1738,11274821657),(1739,9445818464103182475345),(1740,1153027618150523025),(1741,36876591366748432358686752),(1742,1121527164602982497),(1743,61147003104704681136616215439278194764),(1744,1842020078028251140),(1745,1139547611097506012),(1746,3468402264857574031380),(1747,1711436585126027349),(1748,31133566480230643780583444),(1749,34155954825245761330159633),(1750,99136086640974748669124625),(1751,15200585535083281694728),(1752,9445872506202488479932),(1753,9445818463006959935664),(1754,267426484283635822124312592404),(1755,12544240884268099248148),(1756,13134590746619634556964),(1757,77378373745324965554774164),(1758,9224480049372071608498),(1759,12986944727638283100185),(1760,12544222866020157857817),(1761,12986944724889839869981),(1762,9335178538107838931125),(1763,36876406926330942429200416),(1764,12987016787982039638033),(1765,1031427680908943508),(1766,88521223381022),(1767,9445872506202152771741),(1768,77380587593311188625367193),(1769,9445872513898734166173),(1770,9335178530960543547549),(1771,6235715653377287422097),(1772,15385021453371428806681),(1773,12986944728738600329247),(1774,9445818456958035165295),(1775,3992279860610786933614043718385138235538481222),(1776,1139543212245663908),(1777,792726454291079303),(1778,12987016787982039588881),(1779,7121289985950399856799),(1780,1585388575674605662),(1781,1585381974309847132),(1782,12986944728738600050713),(1784,9445818463005819019433),(1785,9445602256685983105184),(1786,138554573168781),(1787,127008962543780),(1788,9335178524913699397813),(1789,9445602263832808652945),(1790,1135039063399170237),(1791,5213205741062439599101694346436777),(1792,4058720597062372016160),(1793,9445818463005751771311),(1794,8117436686676624883865),(1795,1040424433662099591),(1796,1693419988264460361),(1797,1031423831812808851),(1798,1032478869355378394698168442901),(1799,959366238378950809),(1800,1139548160517439581),(1801,1031448573777313941),(1802,131957436039345),(1803,1031427681311695017),(1804,12618036870511105581135),(1805,633901773564598946092073427101),(1806,1085494515534733448),(1807,29319919496391666742583325),(1808,59489605699247644798192750719882567717),(1809,1837528577726980174),(1810,4612172460519766794272),(1811,7261830582517546880698291272876038),(1812,37783285790007848797437984),(1813,37783285790007848797380640),(1814,10201079861),(1815,9335137998564367016093),(1816,1842018980395655174),(1817,1080990362527146057),(1818,1720439936224288855),(1819,14020088513049064284205),(1820,12986944728737324982289),(1821,77378373745318368485040281),(1822,12027736547755672788998),(1823,1860053722152312863),(1824,37783433305411992103944221),(1825,279805884528888644087987830792),(1826,107598235323386772274618404),(1827,3006791),(1828,77380587521253595929714847),(1829,1139536614974202029),(1830,1585355586030764112),(1831,76472859994746112152166553),(1832,99135939067026007887781958),(1833,1585388571379613776),(1834,846776246755074181),(1835,567044848352715553701045698645),(1836,14093875484396838723671),(1837,14093861976347205443671),(1838,1837521980522930254),(1839,448172077617814162800445661257),(1840,12986944727637813362705),(1841,9076798001593970114583),(1842,7121289985950399848601),(1843,1031430430090764457),(1844,6235720156976914792583),(1845,594282856124500891624589729940),(1846,5030592243528567645568295047970964),(1847,1585320401323090000),(1848,62870599741582824055120008),(1849,135802303979684),(1850,7748752081750106455210566913482784),(1851,129757876101189),(1852,9445602263833278357649),(1853,9445872508951267483824),(1854,12101681162682389569604),(1855,1153060607123431581),(1856,257519336601526065335468851208),(1857,257522056942897136030431387656),(1858,17181925625),(1859,2109625644956638050465994297081897),(1860,255046176864326375480163336233),(1861,76473745681695617138196680),(1862,76473745654667422102880456),(1863,12618036865012607426579),(1865,761192459464155268),(1866,886400735498763035597200875593),(1867,886400735498763035597402202185),(1868,513182367407178999585857060348490175553606),(1869,103367511432038389123325971),(1870,12618036865013211799574),(1871,107598567378292547061915721),(1872,462804790228361884578406481622531705978884),(1873,15385147574503101579341),(1874,299617156656100325164117655569),(1875,14094852763865636397081),(1876,9445602264933461205152),(1877,3505273228957730586668),(1878,1585320401457225760),(1879,1153054011597127761),(1880,4169428084752130842656),(1881,59157298878584728873828728503410434116),(1882,59485346393230877836646678015892307972),(1883,309518561313305554164793163820),(1884,13208377720165559361609),(1885,1720443784716410942),(1886,37782990615084370416558153),(1887,36876406926330941489274905),(1888,12987016787981905879113),(1889,34156176249234388490338350),(1890,14056873898312282554441),(1891,309521886043794948981476966473),(1892,37783101295548812942164033),(1893,111225344855152481960271920),(1894,96768364961801),(1895,448172077617814162800781205577),(1896,14093861976346735681615),(1897,12544348975607361216585),(1898,13577312602188096856112),(1899,72846082535908822301802655),(1900,99135754491495030840434713),(1901,1711436585125765173),(1902,1720443784716410974),(1903,13577312605488242360365),(1904,12986944723789992796192),(1906,113945870734198511432958029),(1907,222105711403052),(1908,15385147574503235821645),(1909,1139540463197888669),(1910,1841997539046645766),(1912,108203399286036679835312166),(1913,945894393228826604668931784742),(1914,108203214755541699262930991),(1915,111225344837124888237309997),(1916,1032498818955718821412696924233),(1917,74357129229057799958372487),(1918,14647097629632178044934),(1919,14499559723435532320797),(1920,1085493417432424617),(1921,524948239253386518023917306009),(1923,11275280409),(1924,1720513054284562526),(1925,945862663279975253389173702750),(1927,61147003104702867710993305348097032268),(1929,57430876234641815261855886),(1931,15386422094847586000981),(1932,15089724917309073899550),(1933,68916889154720540321357977),(1935,98966247743509),(1936,136129065544298844013302790103892060463110),(1937,567034875600269069930091192456),(1938,786473),(1939,111225344837136434384609325),(1940,9334921795540850835480),(1941,9335065917328211706009),(1942,123324527444640928094543934),(1943,63473152117131092933428896622275182620),(1944,74357830277398994273820838),(1945,103367511400510442348658695),(1946,1720439935150301243),(1947,13134550211474074664996),(1949,10201538625),(1951,1085460430070096008),(1952,107599010140684363212816420),(1953,1040457421158785193),(1954,5030592243528567645564446555930657),(1955,3428106069242997031021915797119061),(1956,79172421296209),(1957,3925396681325878579465735760617648464737787925),(1958,13134824933800324931682),(1961,99516339626118),(1962,6678405983748827086872),(1963,6678482547141717557264),(1964,4503239676710975954417577771581588),(1966,871539107318149682114599247893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693024,get4 s2693024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f441f87831e5d 0xdbc37e823f0472 0x226451480d31872 0x1044508b3d13f2) (w 0xa44068854d09aa 0x225c4f084a50fe6 0x40a186dd0dde 0x169428940d38362)) (q (w 0x1bb426884b701a6 0x14e405440d387e6 0x2a636e84a50dee 0x5845ec80810019) (w 0x201c067891b03c2 0x3cba11cc1430246 0x25241b7812b0a76 0x8e602089610472))) (q (q (w 0x8e42d28f450b69 0x130421183a907ea 0x134425b80d3185e 0x27e444c8a290dda) (w 0x129426a88a110a2 0x1b74377889713c2 0x6c400082910246 0x3bfc3d940d3993a)) (q (w 0x1fcc16e84011206 0x108c086889713c2 0x129407184c1185e 0x1b7437788991452) (w 0xb766e189028473 0x32740d8823901a5 0x258a11cca5701a7 0xfd61c483271b96)))) (q (q (q (w 0x1ad40d185dd017a 0x30e41b781630902 0x4bc3d0881d1ae2 0x1e3472e87c3131e) (w 0x642da87cf0882 0x39b441f84bb036e 0x370c144853f0a66 0x12dc06882390b4a)) (q (w 0x1e9c3f886ed09a2 0x214444c89db1146 0x48c4fc8cdf1142 0x278425284d50082) (w 0xa4436e86ef112e 0x32740a181b10002 0x98c1c4401981a6 0x1cf433a8bed0262))) (q (q (w 0x89462040bd8b92 0xa261b687330473 0x20541448d6f0179 0x4bc79080d70b92) (w 0x35e299842313b6 0x2f433a813107e9 0x35c6b8836f0e7a 0x11043c687b5131e)) (q (w 0x39b40db85b50f9e 0x108c52b85a50a66 0x12dc00c8c2f0982 0x1fc400a86ed09a2) (w 0x22644ed8a291146 0x337c450885110ce 0x1354020812313f2 0x1bbc44b89e1094a))))) (q (q (q (q (w 0x6c400082910dba 0x60698c9d0286 0x408682dd14ad 0x1bbc450885101a6) (w 0x250c3d486dd0362 0x1bb426885188003 0x28200cc4b707e6 0x167a05ec2290456)) (q (w 0x259c2e28e1b0d36 0x2562069c9610e62 0x155415980d79c9e 0x259403680bd01a6) (w 0x25ac202877f078a 0x240c3b084db1d3a 0x3ec3c2854b083e 0x1407180eb01f2))) (q (q (w 0x278459e88ab0982 0x228444f80fd1452 0x12943778899112e 0x15dc00080150dba) (w 0x7840a185310b16 0x6448d858112c2 0x1b742528aa90b26 0x661808000800b)) (q (w 0x295c036c30711cd 0x24c42c08001000a 0x174c1114005802a 0x112c16d80a881a7) (w 0xb445a040a9874e 0xa0475540fd8eaa 0xcbc38686910bfe 0x223c17780bf0b96)))) (q (q (q (w 0x3401b823f05b6 0x81c7ac810b01fe 0x48c07e8967176e 0xc044ac80a909b6) (w 0x15dc00a83a9074e 0x25842c9891b03c2 0x279445187db0b02 0x22ac44b886713c2)) (q (w 0x1bdc77487d1113e 0x3c5c3d8858b0b1e 0x22645148c531206 0x129400086dd0dde) (w 0x295c00284bb0a62 0x34c52b412f8b02 0x38dc173832f111e 0x4bc6138c2f164a))) (q (q (w 0x225c4f28ee910ce 0x129437b86ef1132 0x163c2c580010dba 0x35a002c581000a) (w 0x25ac00c80d383c2 0x160448d8961000a 0x19c434840058b26 0x4002806c81af)) (q (w 0x37a002c0151262 0x12f407580fb0ec6 0x295c47340df8982 0xc541808375024e) (w 0x1f0c3e880a90fc2 0x3ba44f285390a82 0x112406f828b0dee 0x135402089f9146a)))))) (q (q (q (q (q (w 0x129436e8a2913c2 0x3ac07d88288153 0x309c25f8e371e6a 0x28d4020828b0152) (w 0x27944f089f909aa 0xa4444c88971452 0x129437b8c1d0dde 0x2a600280010dba)) (q (w 0x37e1e58bef09a9 0x4be48683011521 0x65421e827b0145 0x2144ac80c11dd6) (w 0x14c40b083010102 0x38c07c890303d6 0x22640918a290982 0x1b7425286ef0522))) (q (q (w 0x2a44b580050002 0x25640f48e6c8263 0x21442608f4b01c6 0x22840918a2913c2) (w 0xa444818899112e 0x4c44b085430dde 0x129426884b70286 0x1400086dd0dda)) (q (w 0x1642098c00100da 0x23cc0d8c7270ca2 0x37420f0c8fb11ee 0x26344c489070e96) (w 0x1d2c1cb41eb92da 0x4b429d80c08447 0x246c26a818b0256 0x27844fc81f30e9a)))) (q (q (q (w 0x225c4ac80d31452 0x1bbc14880191132 0x14c400286dd094a 0xfcc28980a912d6) (w 0x6637684d1096e 0x37444b340d390ea 0x62e4ac896b19ae 0x8ac21f8e150b3d)) (q (w 0x256c4b2898f18ce 0xa1c7764289878a 0xf446b78ef31cba 0x340c586850512) (w 0x7a4736810b01fe 0x1354020830112b2 0x48c4f0886713f2 0x1bbc1488903112e))) (q (q (w 0x34c4b085330a86 0x129426884b70032 0x400a86dd0dda 0x4c421180a9000a) (w 0x202a00cc00100da 0x8fc79686b9033a 0x12f41d187f30ffa 0x10471889f901d6)) (q (w 0x12fc36e89e109aa 0x4bc73640a9894a 0x3d1c09180e301f2 0x134425b8291185e) (w 0x256c28680010dda 0x135402087850152 0x226444b8a2913c2 0x143778291185e))))) (q (q (q (q (w 0x400c830711ce 0x1eea000c4a50dba 0x24c2002c69506d2 0xff2000c0150002) (w 0xae45f04015883e 0x153c19f8bfa8033 0x116c30540a998a6 0x4be5e0860681a7)) (q (w 0x23e2098c60b179a 0x1a520cec91501de 0x3d7426a428995fa 0x129441a885113a6) (w 0x6f468542918dc2 0xb9e133834285bb 0x1c3c18983158516 0x15044e88a350e26))) (q (q (w 0x150c69443438dee 0x44a1c4c4a51b86 0x2d32089c3a700ce 0xfd62fe86b50b8e) (w 0x2a244fc88b10685 0x10062a084bf1042 0x301a21ec20b1711 0x3b1455f44419402)) (q (w 0x3cfa225c3390a9e 0x29bc5e2445b8112 0x181a26dc353139e 0x74c73045198cf6) (w 0x153615e82488a77 0x155615e8227048d 0x1c9415e867d0d4d 0x11e451e459195de)))) (q (q (q (w 0x285c5a345c5968e 0x1c465545cb894a 0x11441e38dae8ba7 0x17b41708c868bef) (w 0xc9c17d880905e6 0x12dc5ad87130c76 0x17f63348bf88bdb 0x95a34dc3611115)) (q (w 0x44b446a79712 0x1cce0f98c248e63 0x2bbc70b88090d4d 0x1a9e1228249051a) (w 0xe523bfc20f0116 0x3b14389478383da 0x1e3628787308f13 0x1be437d86490f3d))) (q (q (w 0xd743c4860104fe 0x180608682fb064e 0xda40db82d10729 0x16c44b38959064e) (w 0x3b0422587891b22 0x150425286f70b02 0x2ccc5b68baa8f13 0xd0a3c7c5d112ce)) (q (w 0x17243248581029a 0x17742f086af0d6a 0x22e40bb860103f6 0x1a1468d88030b66) (w 0x218c54488b10f1e 0x15042528b47104e 0xd0c3c489028687 0x150468d884b1172))))))) (q (q (q (q (q (q (w 0x25ac4ad8b5d12c2 0x3a4a1a1c78d0ba2 0xb7c6a946018102 0x542357c35d04ae) (w 0x17a42a083a10c76 0x29dc19389610bd6 0x258c1078dcb0a1e 0xd0c398810d094a)) (q (w 0xd9c3a8866282a3 0xb7c13c84350de6 0xbdc2f585e90d8e 0x1e261078dcb14ee) (w 0x87c37183cb07e9 0x219c703824512ca 0x2ef4006882100ea 0x153c3c480e30222))) (q (q (w 0x258c481820f1c16 0x17a21fac4a512b6 0x5441fa478d8ee6 0xbea0a8c3430e62) (w 0x26ba1fac10d06ba 0x26f41e5850f09ba 0x38c088800d1c0e 0xa341fa89170f12)) (q (w 0x382c3008249048a 0x5444c689b7041e 0x1cc428887310686 0xd0e0e68eb082a3) (w 0x25944b0895912ce 0x171226ec95b1206 0x259c2e2c543039a 0x256c481896112b2)))) (q (q (q (w 0x91403a80d28f13 0x143c5c884dd0452 0xbdc57783550d8e 0x1a6c26882fb14ee) (w 0x56c16f80528f1f 0x14e1aa874705e6 0x9143c9c22b0019 0x2e4402984dd02ba)) (q (w 0x14e08881010d36 0x13740ae854d15dd 0x14c3728e7306aa 0x14e3c7850f0d36) (w 0xf2c2ee8b8116f5 0xa4c6f144dd8b92 0x8a4368860701a6 0x1e241b086af1aa6))) (q (q (w 0x13744b286f30e8e 0x2d744b0896708f2 0x143c25284d112b6 0x29fc60844dd9722) (w 0x34f42ee454d97fe 0x1e3e5158b468d5f 0x244c4bc85431b86 0x2214793479f894a)) (q (w 0x1ea642e89db1afa 0x1ec65a38a2b1d81 0x14c10481fb09b9 0x311a3ddc73102a2) (w 0x3dc42e88670fda 0x1724214883b0bba 0xe9c25289651206 0x1b9436b81fb0466))))) (q (q (q (q (w 0x2bbc13f83610e62 0x1eec4ad8151163e 0x1eee398815100a6 0x1b94252842912c9) (w 0x1eec07184dd12b6 0x544029820903f6 0x2c0c76040538e62 0x14e029896289bb)) (q (w 0xbec53b87210bd1 0x1a9e10786a68f77 0x14c300ce0b0c02 0x14e398851102a2) (w 0x25944ac8ec912cd 0x256c4b283cb12d6 0x1cc4379874f0ea6 0xaec121415192c6))) (q (q (w 0x1e4c09847cf8452 0xbec40489cf020a 0x232c48187cf06ba 0x239c4ac81130896) (w 0x2f344b5895b12ce 0x14c2528b2b0ea6 0x44e4b1873102a2 0x259c4b286691d79)) (q (w 0x4c64b5895b12c2 0x14520a8ca251d2d 0x14c26884b70226 0xff43338b568227) (w 0x18ec4b283cb1d2e 0xc9c37286d719ce 0x218c458896b074e 0x209c54488671732)))) (q (q (q (w 0x12941d384c11042 0x38c739874f12b6 0x339a225c6c705ee 0x22c441388631666) (w 0x12941d384c11512 0xc9c225895b12d6 0x1b1c17b80e31ce6 0x258c28a87310226)) (q (w 0x44e02984d1096e 0x130413681291e65 0x27842288a890822 0x152c29c885d10ca) (w 0x259c4eb86e10bc2 0x12944b588e71666 0x32fc06b444b874e 0x7ec029844a8bc3))) (q (q (w 0x2f2c4b1895b0226 0x14e4667444b8e62 0x344078885d0a96 0x10a42ee86af0252) (w 0x239c4b285c91076 0x1b5c0fd83a7094a 0x14c4ad896b0dca 0x258c398844b0226)) (q (w 0x14c25b84d10a2a 0x2a945df814a8227 0x239c1d38b910d86 0x2cac4b283cb0dc6) (w 0xd842a644298e8a 0x15360718bbf0897 0x209c4338b991bbd 0x15346da84c11042)))))) (q (q (q (q (q (w 0x17241e5842912ce 0x1d1459589650dc6 0x12dc28a83a7094a 0x44c029873109a2) (w 0x17a2089c96312b6 0x3d0c5958acf0fae 0x198a214c20f0b9a 0x1b1c13c84351796)) (q (w 0xbdc17d85eb0bd2 0x1dca2a6c20f14ee 0x1abe2f585e90062 0xdc2608e8f047d) (w 0x21bc0068a29106a 0x162c61e810510d2 0x6fc4818e950b1e 0x259c37b87950cd2))) (q (q (w 0x1b8c07184a512d6 0xc9c4ad88e712ca 0x1b442e388091796 0x83c2a686af0d8a) (w 0xbda214c4b70852 0x153636286c70d5e 0x1bcc28a87450851 0x12dc089820f0a9a)) (q (w 0x44e029873109a2 0x103a214c7310a16 0x34d420983c38786 0xf842cf82931c2a) (w 0xa4e03c822b18ce 0x22c23b9c05311cd 0x2eac3c9cb5b0522 0x258c25289671666)))) (q (q (q (w 0x1f5e2c086f70a82 0x27e467e836d1b21 0x212409481250656 0x344c50e8b371096) (w 0x150437084a503a2 0x2c7a3f0c5810dee 0x1fb60718bbf06a6 0x38ac14587bd111d)) (q (w 0x344441081250c92 0x12fc5ee8b5b0392 0x25942e487ed0802 0x25643a886f31656) (w 0x1bdc2c087d70fc2 0x25ac4b189610a82 0x2902200c6e1094a 0x1f5e17a82fb05be))) (q (q (w 0x14c20047f186ba 0x10063b984290e62 0x28722e9c2c70ba5 0x1fac77947f38382) (w 0xa4c4b3876912ca 0x3413f8b91006e 0x273c53387f1163e 0x8cc25b8bbf06c2)) (q (w 0xa4445f886f01c6 0x3c44b085810ed3 0xa4a3f5c6e101ca 0x389a3fec6e51722) (w 0x397420787b9078a 0x16d466883a108ce 0x28a443688490982 0x201e417883313c2))))) (q (q (q (q (w 0x80c3268ee71af9 0x13045408db51042 0x38646c987d1075e 0x1604370853f100e) (w 0x17240e884a50556 0x1e43fe89651a56 0x273c533800d006e 0x258c1c4890306c2)) (q (w 0x1c2411984a5096e 0x1fac4b081d10b02 0x7ec0718ba48407 0x2c7c2e487291b8a) (w 0xd544d486c31ce6 0x28144b98b2b0de6 0x3c43b4464d934e 0x3c62c086e101ca))) (q (q (w 0xe5c0db836904bd 0x1cac1688a510a62 0x1d1c37986c318ee 0x37123b4c95906aa) (w 0x1da23f5c7471d0a 0x1004101864d01e2 0x14c25284290ee6 0x2b3a078c7310226)) (q (w 0x29f453b82038816 0x356a200c6f3041e 0x1b1c20044298c86 0x25aa200c20f05ee) (w 0x239c28589610fc2 0x22c408285ec8c9b 0x20c544800d0dee 0x15044d284bf00f2)))) (q (q (q (w 0x83c47d88f111d2 0x17b620080e30a16 0x26944e78a6717e9 0x150c4be8cd3122e) (w 0x73c68947698a82 0x28a446585811096 0x25644d284bf0112 0x1da407184a512d6)) (q (w 0x17b4285840112c2 0x44c02984a50c9a 0x32200c0f10e62 0x41448145ed90b6) (w 0x24c6bd4105801a 0x28a40c184c5012a 0x215442581290f46 0x1b842c08dc3143a))) (q (q (w 0x150c0e884a51196 0x33c17082f3064e 0x12dc0828177023e 0xd546a3409381c6) (w 0x17b40498959001a 0x22428588e712c2 0x100435380790106 0xfcc07885d1041e)) (q (w 0x14e02987310226 0x7946288271073d 0x2561518daa8127 0xd92078cbfd0979) (w 0x12f40788a890d6a 0x160c3f941138c7a 0x100635a8bc886cb 0x36746c68667194d)))))))) (q (q (q (q (q (q (q (w 0x1da667184bc8c9b 0x2baa029c0531285 0x2e642014773877e 0x164624485908fc3) (w 0x1fce107854d0de5 0x112a3fec5cd1bc1 0x149c2b7444b821a 0x372c40486ae8a4f)) (q (w 0x3c61d380f0900f 0x7dc1f88089092d 0x13342b78a09082e 0x61c21c86591a2e) (w 0xe5c3948b1f1866 0x14543618355073e 0x2e444ac82d10fd6 0x2da428c41879656))) (q (q (w 0x10242f343f184ae 0x158c20c44098d56 0xba42ee44978ab2 0x28a44ed88150982) (w 0x35e15380d685d3 0x14a266c2ff11ed 0x1776398850f1c5a 0x17a421a827b0cc5)) (q (w 0x17aa405c6af0bd6 0x74c24048158d8a 0x2afc58e89d28903 0x1d9240ec5410b02) (w 0x2afc02088af0f0a 0xcd42528383003a 0x160c6ed47658a82 0x20fe4018b7a8b07)))) (q (q (q (w 0x207242ac1d31621 0x271a3b2c3350eca 0x3e41c4415182a2 0x21a62528d88903b) (w 0x21e42d989e313a5 0x3ec71887631cba 0x271a2d9c53f01d6 0x21d625283a71446)) (q (w 0x258243dc1d714f5 0xa3411845dd8bba 0x1d9617f8764851b 0x222e2ee86e100a6) (w 0x223e1d08a111171 0x132445c88b12d5 0x2562026c2c50722 0x222c39889610ea6))) (q (q (w 0xdcc3378a649293 0x2edc6318737195a 0x152c29c89e5117e 0x274c5ee882f106a) (w 0x26be37b80f30b26 0xb141c881670325 0x275e1728b8c936f 0x14e453249e391d2)) (q (w 0xcfc5ed4a018a96 0x26be09389ae9423 0x274450bc3271901 0x279445f8a258e26) (w 0xb440db882f106a 0x16043ab8a1d13a6 0x169425286e10dee 0x28f64e1854112f6))))) (q (q (q (q (w 0x28f2089c3a70225 0x2524000888b0246 0x29060718e6c947b 0x2a244fc88b11449) (w 0x39b407184bf1042 0x1bdc25284d1096e 0x7a46b38914944b 0x16041688a25036e)) (q (w 0x270c2a085a50eae 0x25ec4a4805311f2 0x289651e80011116 0xda419381b70729) (w 0x274416887131a26 0x16943ab86f70b02 0x212c41089f912f6 0x12fc54488b11452))) (q (q (w 0x12944e1854101e6 0x44458053144a 0x192a4e1c6e11292 0x222c4ac487390e6) (w 0x11e45dc89c69117 0x18243438b5a944b 0x16bc2a084a50dee 0x208451489f91096)) (q (w 0x199c3044a3d897e 0x21246ce89f914df 0x44c760813112c6 0x15042d284a507e6) (w 0x15042528a3c9523 0x2a46548817a947b 0x2aa634783a11b1d 0x270c44587511521)))) (q (q (q (w 0x1d444b388e71292 0x2b3e4b589c31116 0xf2c4e386b50fd1 0x19a42c087e9837e) (w 0x28f62c08a3c95e3 0x2c0e0e7847f0b6d 0x2c460798a3d12cd 0x2ca42a181c9165d)) (q (w 0x2b3c588896a963b 0x2524029888b0ea2 0x199c6cb49499386 0x1604304870f0b5e) (w 0x1b8c4b249c38dee 0x2cbe28888e6959f 0x25825abc29d0cc9 0x8045324b6d97e6))) (q (q (w 0x2e065b687308403 0x270a089c5410225 0x18ec7574b8985a2 0x22c45c44ba59d66) (w 0x27e4514884b1512 0x12942a08b471042 0x44c445894912ce 0x113a089c4a51702)) (q (w 0x2ee6333844f8a82 0x2f262888b2b130d 0x2f265e48b2b11e9 0x2aca227c669089d) (w 0x2ee43548665081a 0x5ec47585d105a2 0x252444581131702 0x113c47b4ab38e62)))))) (q (q (q (q (q (w 0x44c5e4817b1566 0x44e39889491702 0xcfc05484c31749 0x2e6441587db0a9e) (w 0xe9c260882710c6 0xe741288b56889f 0x240a261c1ef0f02 0x3cc25286f7089e)) (q (w 0xb4428a84c305a2 0x50c2e884d1096e 0x26bc4b3444f87e6 0xd1c1cc83771236) (w 0x1e9410e43478dc2 0x94414a8df30987 0xd1c5278781073a 0x240a1a3c2e503de))) (q (q (w 0xd1e25283471422 0x1452069c6e501a5 0x12dc1f9844f068e 0x1744445894909a2) (w 0xd1e02981130286 0x113e4ad850b12c1 0x2e221a3c3470e62 0x20844fc888b1292)) (q (w 0x2a244588a291096 0x3cc1a38541097e 0x2ace02984a50226 0x14c0898b11068d) (w 0x119c3f041139566 0x91c354883300b2 0x1f860fd82ee868f 0x279442488bf1385)))) (q (q (q (w 0x270e41789e1106a 0x160425289c712c9 0x2d5e597895a9567 0x150459589c31566) (w 0x222c4a48b6d05a2 0x143c09849c38e62 0x270c59588e707e6 0x450989490e62)) (q (w 0x259c54888e68263 0x4c609889c30e62 0xa5414e8347175d 0x3f43c0839d1236) (w 0x3f61e582d103de 0x49c2f480931235 0x153c0548bf10c76 0x12944b280fd1206))) (q (q (w 0x14c16886f701e6 0x2d0404a88ca81fb 0x26bc481891b1b32 0x12944b289671422) (w 0x145436280fd0dc2 0xfcc4b18b2b0de6 0x222c4a484d1096e 0x4c40a181130e62)) (q (w 0x256398844f00a6 0x20844fc8b891621 0x2a244588a291096 0x12940798541097e) (w 0x25240298131012a 0x26da04ac96b1116 0x167420a855d0146 0x1340b38a4b08c2))))) (q (q (q (q (w 0x3c8c16282cf071a 0x1360f48a7b06b6 0x26b207ec0b30195 0x44e4bd874d0b02) (w 0x16cc202803b07f9 0xd1e1598d6a8263 0x3aa2230c2eb0039 0x38ec1ac83491412)) (q (w 0x1b246f0455d83be 0xbfc47845b39542 0x1cc43a289609117 0x26be2c08949812a) (w 0x69a4dbc1d31685 0x5ec4fe8ec10a62 0x246c04281dd1bae 0x26dc46588e71206))) (q (q (w 0x1d0c175801d12ce 0x38c4a480950e62 0x2784424805301f2 0x270e37089af13a6) (w 0x11e476084bb0261 0x23a44bc851112da 0x27845cc88491386 0x1d0c3a389d31066)) (q (w 0x26bc4a480950e62 0x1d02098c0530dc2 0x32b4756833317da 0x71400e836f0afa) (w 0x246c6eb88ca8afb 0x21244db812301c6 0x1e1402084d513c2 0x118478f84a50dc2)))) (q (q (q (w 0x1cc43a182e512ce 0x14c4d78949012a 0x1cc43a389590262 0x2e543984131812a) (w 0x42c0d34741812a 0x25920d3c08513fa 0x2d7457884790c9a 0x1d04473851112b6)) (q (w 0x20cc45589490e62 0x20bc51484c10742 0x129437089af13a6 0x323c06b464d8262) (w 0x11b43b687c7075e 0x220c26085b5190a 0x14fc6be88211092 0xaac64d83330652))) (q (q (w 0x741b7812d0256 0x1c2402984a5038a 0x1b844d78949012a 0xaac020823e803b) (w 0x17dc5708ae5019e 0x232c02c800d03a6 0x12946eb816117b2 0x256c23c887b135e)) (q (w 0x207448181d70a22 0x48c00e891b00a6 0x3852067c9490e62 0x8746ce8bcf07ce) (w 0x8ac123824504d2 0x33c07f815d001a 0x14444ad8af112ca 0x239c481891b10f6))))))) (q (q (q (q (q (q (w 0x129440e8967003a 0x1cc43a1805305ca 0x4c43708949012a 0x1d1c4ac864d0246) (w 0x14c17f80950e62 0x7422c8094803b 0x3cc5b6401d8e62 0x33e39880530b02)) (q (w 0x2e0206bc50f12c1 0x1fa2098c05301e6 0x2592134c6e10cd2 0x39c446542ab9656) (w 0x14c4233847b0142 0x37c25e83fd00b2 0x2e644178a290796 0xca625289c71066))) (q (q (w 0xca41d08a2d16b9 0x246c36281d717b2 0x1b844b38b911206 0x212445f857d07e6) (w 0x20cc4f0883510da 0x12944b283cb138e 0x2543988b2b0dc2 0x14c07c80e3003a)) (q (w 0xfcc28a8131019e 0x4c42d284d1096e 0x33c0bd8730819f 0x33e02980f311ce) (w 0x2bc4398801d0555 0x1b8406781310653 0x1cc4288895b094a 0x33e02980f311ce)))) (q (q (q (w 0x2d444b185310e4d 0x259436183cb10ea 0x259c2c08b2b0de6 0x25439880cf003a) (w 0xbfc5ab40958bba 0x14c3988095019f 0x4c617f8b6c812b 0x1b8404a83290bb9)) (q (w 0x33c0294095894a 0x1da204ac0950e62 0x28a44ed82e90dea 0xba60fd85ea819f) (w 0xca63478afd0b69 0x33e2e483a7019d 0x1c144818af10315 0x1b8438484a50796))) (q (q (w 0x2db44738b2b12ca 0x62e5ab8053003a 0x2272199ca090731 0xe7c1ce86a9053a) (w 0x34ac2d781b708ce 0x11b6625839887cf 0x2c722bec1db1682 0x246a2eec581094a)) (q (w 0x1caa326c1270afa 0x2f7429887419d0a 0x1774481835b0c9a 0x1b8c4ac858101e6) (w 0x193659589650bbb 0x3924236c46d073d 0x794236476983ca 0x92c1ba873a88db))))) (q (q (q (q (w 0x1ad41778207049a 0x1eac3d98e270d7a 0x1d8c3ae87610fc6 0x1b840948125024e) (w 0x3b345f3424b8796 0x368c0dc896702a6 0x293c48d89630182 0x14c441b8b3f1c92)) (q (w 0x13544178a29097e 0x3cc25286e10796 0x8cc193824b0692 0x20dc3ed864d12c2) (w 0x20d445f883310da 0x3cc51484c10752 0xf2c26a882f019e 0x14c43a084a50dc2))) (q (q (w 0x13544178a29097e 0xf2c37080f3094a 0x164c3b4891a8497 0x19344b0844f0496) (w 0x256400e818b00a6 0x29d20c5c01d0556 0x118c1bd424b851e 0x2f3a126c67f08be)) (q (w 0xa6414e829f15a2 0x1e3c2d7437b8d06 0x193623d8c1288bf 0x19fe4658c8b1cf1) (w 0x5ec4e380cf105d 0xaa44b140cf894a 0xaa637986c30182 0x1604067817b15e2)))) (q (q (q (w 0xaac47386e1094a 0x33e47380d701f2 0x2bc443a87050551 0x12942c0817b0796) (w 0x33c15588e70dc2 0xaa67928930819f 0x250a067c18b019e 0x12943d846bd86aa)) (q (w 0x1d7658f89428e83 0x2d644978e8712a1 0x1da61f98ceb129e 0x25944b38af112c1) (w 0x14c43b48c330a1e 0x1b5c36184a50e56 0x239c35e86f30dca 0x2564067818b16ae))) (q (q (w 0xdee126837a819f 0x1caa067c459019d 0x20d429888bf1e12 0x1da637089d31b4a) (w 0x88437f8f191909 0x27cc6b78e350b5e 0x219c4fc884b1de6 0x129425f88211452)) (q (w 0x88633485810dc2 0x62c3c2c3031261 0x8844b3478f819e 0x49c1b242219866) (w 0x33ac298822106cb 0x1fb44b2835514e2 0x50c0c584a51286 0x1b0c3708747019e)))))) (q (q (q (q (q (w 0x24c43c78b930dca 0xd5467542218316 0x62c154478f8e8e 0x2e1c06742218442) (w 0x12f2067c2210316 0x62e298871f1cee 0x3a52110c3a71b69 0x142c4ad47ab8dc6)) (q (w 0x1ca466c83968f63 0x1a3430a8b568fc7 0x8623f4cb3b019e 0x179c2f4835906aa) (w 0x194416884088fdb 0x186c4b344098e8e 0x258c7468b57106f 0x12dc34688e70a22))) (q (q (w 0x1fa459d86c5019e 0x61e0c38c768fd3 0x61a43ac68d1675 0x17744a1874706aa) (w 0x134425b85a51262 0x185c2e881430e8e 0x33c59d87e910ea 0x33c43a8615089e)) (q (w 0x21d61198784830f 0x21d44a183d712c5 0x1a343a386c30c3a 0x10262048e8c87af) (w 0x259c30d85dd089d 0x12dc49889630812 0xf5c3a3868d0d8a 0x33c59d87e9030e)))) (q (q (q (w 0x258c1aa8a628813 0xf5c20489311286 0x1b1c06787e9030e 0x1aa2067c9591676) (w 0xd643cd41878cf2 0x17a40198219077e 0xce2e686510bce 0x2f1a10cc0cf0e61)) (q (w 0x1e721ebc1e9021a 0x25a2204c5e7076a 0x19bc20045dd819e 0x32b439e873b0ce2) (w 0x1de03b81608803 0x323f4c00d13fa 0x38d44c7487b842e 0x16bc23a8d4b0d16))) (q (q (w 0x1044f089f91096 0x1c145ee88211452 0x1b8425280f91652 0x1022382c5430b02) (w 0x1cda204c5cd0ca2 0x212445f85af0d16 0x32441c9e1106a 0xefa4a4c1010526)) (q (w 0x270e10b89af8f36 0xed420c84850d55 0x28462f387011a2a 0x28b649c862d134d) (w 0x28b2525c3051261 0xe7c55b81f30812 0x28b66168d628813 0x1772531cc5d1269))))) (q (q (q (q (w 0x387c48d4a7b9496 0x12942c08a919206 0x2adc1cf81f312c2 0x872550c2d10aba) (w 0x90c3d286a30ca2 0xd2444e8b690cf6 0xb941688aa106b2 0x97c0918a40843b)) (q (w 0x11fc0e18531116a 0xb3c15c88cb14ea 0xe7c4b3891b06d2 0x169426884b70732) (w 0x7a4548425f8aba 0x1604252855d04be 0x2906045895a84bf 0x874067825f14ad))) (q (q (w 0x8762ee88e714f6 0x290412fca4f048d 0x8741ac834916d2 0x284210ec8e714f6) (w 0x19446198d050d92 0x87610e89649423 0x238c508862d11e5 0x18b449748e391d6)) (q (w 0x11243b54a41929e 0x27e439e8c931822 0x212402080d11452 0x16c43be8d2b1096) (w 0x1b742528581143a 0x7cc20489828ed7 0x14c41cb83690ed6 0x2fa463d81b71a2a)))) (q (q (q (w 0x102625b8a41182a 0x17a42f389c3128d 0x10242e686511422 0x177410c84b711c6) (w 0x18cc4974409843a 0x18cc49848e392a6 0x177410c840912ce 0x345433d86a28813)) (q (w 0x2904471889d0ca2 0x864204834906aa 0x145a204c21d0bba 0x1dac29885431eaa) (w 0x1c0c2ac8a7091c7 0x19e433d82570832 0x125473d8a8b155a 0x23ac63388e311e2))) (q (q (w 0xe5c1b48a51036e 0x56c28b48e385a2 0x29060db876b0a62 0x3452bc10105e9) (w 0x9241be820d05be 0x260c0458c671c3a 0x238c795855d1482 0x250c528839706d2)) (q (w 0x1024168821d0bba 0x290610787fc91c7 0x10f45278b690485 0x10f62e68e67041e) (w 0x238c4a18a759126 0x864204821d0bba 0x251c045825e91c7 0xd241aa8b6911ca))))))))) (q (q (q (q (q (q (q (q (w 0x87420488e306b2 0x18cc50889b88813 0x340c3b5460d8c1a 0x224c2a181bd05a2) (w 0x15743bf89a91252 0x2444306893d0e66 0x261c4a883d706aa 0x177410c840911ea)) (q (w 0xd544e1421d843a 0x194401985e90bce 0x35e449f893b0b9a 0x8444d785e68067) (w 0x10262e68de10ca2 0x7cc2c98a91134d 0x157455b839f112a 0x12dc168840911e6))) (q (q (w 0x1daa306c967094a 0x243c0db83690a86 0xf5c5288397134e 0x10244a788f30e66) (w 0x22921ebc4b705a2 0x18341eb8953087a 0x10b422b849c87af 0x1aac35181f303e2)) (q (w 0xb443288a61073e 0xf5c71988f51362 0x18dc318862b0066 0xfb21ebc4b707e6) (w 0x194422988f31bc6 0x19ec35486a30fb2 0xd645b482d1113a 0x13444b383ed8692)))) (q (q (q (w 0x18ac01983d712ca 0x8741f986370c62 0x8762ee8219096e 0x864498863319a9) (w 0x37da1ebc21d0bba 0x1321dcc3b90422 0x384450e404d826e 0x15c0e185e50246)) (q (w 0x118c36188cb081e 0xae448d8d350d06 0x1342cf860b059e 0x381c1f0822b18ce) (w 0x17343a6874b09a2 0x1c7c58d404d8116 0x22dc0c8882f0a62 0x3fc736812301ba))) (q (q (w 0x15e25284d1096e 0x15c1dc804d0019 0x1d3436e84a50b02 0x1c1448181e90b9a) (w 0x335c4ad874d12c2 0x1d2c06787091126 0x252417a404d9286 0x97a02bc8a5153e)) (q (w 0x2aac02b82df16d2 0x13421e88a50116 0x1d2c2ee84b711ce 0x13610c83d7043a) (w 0x23c446f870511c9 0x1c14483405791ee 0x22c4c48983128e 0xd545b4824700ae))))) (q (q (q (q (w 0xd641c8834906b6 0x8641eb8965009a 0x13610e874d0e96 0x335202bc84b0b5d) (w 0x177410e804d0c62 0x27e4779404d8432 0x284447940cf90ce 0x24ea10cc8eb11ee)) (q (w 0x87649a893f1422 0x29843ce842d0d55 0xe7c0f989630ca2 0x259c25b82d1156e) (w 0x184c66b8219043a 0x177400086210c32 0x1a8a10ec04d0e12 0x19441dcc25f0532))) (q (q (w 0x243c527808b113a 0x1c2447f891303d6 0xf9a1ebc35b0692 0x16042a18b291456) (w 0x24e21f0c0f9094a 0xf9e49a893b0f16 0x2a2c3518651134d 0x256c045825f0532)) (q (w 0x272c68a83e107ce 0xf5c0008349113a 0x188410e85f111ce 0x177400086130c32) (w 0x293c1dc43d7809a 0x254c4ab808b113a 0xf5c4a388e5125e 0x8741aa83490e12)))) (q (q (q (w 0x430986190c42 0x186466b804d0bba 0x13438485dd0002 0xd2630f8000843b) (w 0x136026821d0bba 0x258a097c12f0c15 0x8764ad89671422 0x28221dcc3071285)) (q (w 0x246c1cd8495155a 0xf5e1688a4712c2 0xda428b85310ed5 0x2d4c28c896487c3) (w 0x1b243818a0906fa 0x14c4538835f0d86 0x12941f080e31a56 0xb441cb8a51036e))) (q (q (w 0xf84309821c87c3 0xf864b380011262 0xa7428c8a8b1351 0x1b4416f825716a6) (w 0xbec17a819f0412 0x38c0778517163e 0x291a0cfc2d1072e 0x37743b443e7824e)) (q (w 0x184c0cf88a712c2 0xb441f380010ba2 0xf84783821d14a2 0x67e4b3830f0772) (w 0x8764988a751395 0x41f0c6850772 0x256a0cfc30f033e 0x164c187893107ae)))))) (q (q (q (q (q (w 0x24aa1ebc19f0b02 0xf5c49f89ab08da 0x67c2c08593061e 0x1774187800107c2) (w 0xd541dc419f809a 0x67e2ee804d033e 0xf5e2ee83b90099 0xf864d986191361)) (q (w 0x1341eb830f0439 0x67c3a585dd0002 0x1a8c33d889c809b 0x8766828d14833f) (w 0x258c204c20f100d 0xd541f984b70066 0x431586310c6e 0x2294204893e8067))) (q (q (w 0x18dc31880330e96 0xf5c1aa85dd0002 0x256402683f3096e 0x13624281868067) (w 0x95a0c3c3090065 0xb0c4a543d78cb2 0x103e17e80328587 0x2432236c67d0d41)) (q (w 0xdac5f641c7838e 0x250a24ec73b0e6e 0x3672207c931081e 0x17764fe837b86f6) (w 0x199c3348d9d12c9 0x22341c28af28c1b 0x68623c824f0342 0x2c2a1c2c66b0cd9)))) (q (q (q (w 0x5dc1a7466d8216 0x1a863708e34869f 0x28d2382c6271d3d 0x1b8c74b471f8db2) (w 0x1cde30c8bf68e67 0xe02062c6df0189 0x1b7c76843818c22 0x1dae2c48dc88ed3)) (q (w 0x38ea0b9c00b02e5 0x1b7c067477f83be 0xa6e0eb829a819f 0x6fa1f5c67b07d5) (w 0x76c0b341bf8c36 0x1e2e1b08a5482cf 0x17da134c61b04d1 0x1d242c845f788d6))) (q (q (w 0x201e30a8e208b23 0x2f1205fc735017d 0x7640d3473583b6 0x127636f849c834f) (w 0x35f22b9c6d50ae5 0x31b475046d58dc2 0x238e1b08a66911b 0xf0420585550cc1)) (q (w 0x86c16f8257086a 0x1794564800704ea 0x1b3439686d3099e 0x46c17d856905ea) (w 0x1854399421b86c2 0x15560ec85d28783 0x5ca2e9c3a71d11 0x79476b4173882e))))) (q (q (q (q (w 0x1cce07f8c0e8bcb 0xfaa26dc1db09b5 0x18945ba43eb8532 0x24a63728b9091ff) (w 0x2e42497c3a70981 0x16fc49749499d16 0x61c59745bf894a 0x16fa4a5c93112b6)) (q (w 0x37c2528da9046a 0x2d744b285810c5e 0x2524494896112c6 0xfcc37084a5096e) (w 0x8d63cf89aa81bf 0x258c62285310e81 0x16fc10b85dc8b7f 0xd846e6810d0d36))) (q (q (w 0x9a44b2837f09a2 0x259c25289610b02 0x26ca2dfc91b0066 0x3b0c1104235846a) (w 0x1cec33886b50dfa 0x24bc41089f90e7a 0x17761f98b5c8443 0x8840fd869b0469)) (q (w 0xf1c35a86ff1502 0x27844fc84d50e76 0xdfc252892f1042 0x17744b180330dc2) (w 0x8d62c089608443 0xdfc25285bf0f11 0xdbc54d80df07e6 0x61c47389630066)))) (q (q (q (w 0x61c47382350442 0x61e54d80df16de 0xabc4b0860d0341 0x37c11a89670c6a) (w 0x37e0c380331536 0x61e31a86231371 0x103c4a580df1261 0x1cbc38183d681bf)) (q (w 0xbfc01942218e56 0x34aa11acb571286 0x1d0c5c886c31a5a 0x259c1ebc581094a) (w 0x1e435382928bbb 0xd8447189cf001a 0xa4c1c489028527 0xf5e1eb8033096e))) (q (q (w 0x1e404181050bd9 0x34ac4b185430d4e 0xf5c4b280530c22 0x160417284a50bba) (w 0x256c4b0803303a2 0x184402941058f62 0x8d40828b5687af 0x83c6f0410581be)) (q (w 0x17763a28514846b 0x134425b86150556 0xcc04a814307e6 0x186c4a489668bdb) (w 0x14543a282ab12c6 0x134425b80950bda 0x17b60a183f30066 0x18543138b950555))))))) (q (q (q (q (q (q (w 0x2a4c1bd891a8f3f 0x274c4db8d870246 0x208451489e11096 0x1604370837f09a2) (w 0xdee4b3896108f2 0x22fc34983870b69 0x278441a88ab1092 0x36345cd863b1066)) (q (w 0xdec26083a107ee 0x18342c0847912ca 0x259c4b0881d0c36 0x14544b189491286) (w 0xfcc25284d1096e 0x17b45f9879f0066 0x37c0828033012a 0x1eec0ae85dc870f))) (q (q (w 0x576353820f0fe6 0x258c019879f0129 0x12dc26883f302ba 0x25a406f8105070e) (w 0x38f4723867681bf 0xdfc5c18940820b 0x6be0b481ae870f 0x237a1fbc6fd14c9)) (q (w 0xca260c1cd03a2 0x14442eec8e71b2a 0x174c2258b208bdb 0x25944b18b5d0c46) (w 0x252449884a512b6 0x112e25b87431252 0xdbc40c87a914bd 0x16fc299853f03f6)))) (q (q (q (w 0x1e243a084790d36 0x258c5ae896716de 0x1b841bf84a512b6 0x24c422580330b02) (w 0x18d415781a08b7f 0x16044ad89670c1a 0x112c2df89310066 0x17742f6840f12c2)) (q (w 0x250462180328343 0xd345f441a18342 0x112e07c8902881f 0x2a6c0d045bf9286) (w 0x174e78f80de8343 0x25244b145dd8a22 0x254134861512ce 0x12dc15589610b02))) (q (q (w 0x5ec2f6c033094a 0x19de2ee85d30342 0x34a349c5dd12b5 0x62c0eb80bd17b2) (w 0x17342df837b1236 0x174c07184a509a2 0x3e42ee80330342 0x1a4c33b874301be)) (q (w 0x11844b040bd92ca 0x259c3138963017a 0x19dc3a180df0066 0x19dc3a188370d26) (w 0xcc0d080950d26 0x2f62e9850f1286 0x2e445df8361163d 0xf5c4b1418b81c6))))) (q (q (q (q (w 0xa4c17d8965041e 0x62c4b38bbf06c2 0x37c07184b712b6 0x62e0d080bd05ca) (w 0x12dc0c583f30a29 0x259a0c5c17b09a2 0x17b43a180950c4e 0xfcc0ae803312c6)) (q (w 0x2f40c584b709a2 0x2a945df415d8342 0x37c28786f30d86 0x25a405e815d0e8a) (w 0x37e57787d6817b 0x24ea0aec8471269 0x576423815d0c56 0x62e62e8d8114c5))) (q (q (w 0x68605e89c50065 0xa4e4a7861312a1 0xdee05e88710065 0x1fc21ebc5f309a9) (w 0x23d2230ce1d021a 0x11822dfc8f30c26 0x3cec45389030116 0x6844b080010712)) (q (w 0xe2605e803306f6 0x37c70e808b114d 0xdec0d080011e76 0x118607180bd0066) (w 0x174e0458e1d01bd 0x412d84610711 0x180479d4389817a 0x68405e80330712)))) (q (q (q (w 0x327c12b438986f6 0x184c4c3446195de 0x187c4d845dd8c56 0xca2eec5dd130a) (w 0x229a2f6c0bd1e76 0x236c3ec46778a1a 0x1a4e12a867b1c3a 0x42f686770711)) (q (w 0x164420c45ed817a 0x15642b186c91866 0x17b410785b31bc2 0x6841bd83890e92) (w 0xf864a283e08713 0x22c8c6c90e55 0x2f41c485ed9126 0xefc0458f3a8e83))) (q (q (w 0x3d0c58486a7004e 0x2f401984b70b9a 0x6843a0837b041e 0x23dc04589888e8b) (w 0x261c04588f48f13 0x1a9c18687890c32 0xdec3a081a10066 0x2f41c480011c66)) (q (w 0x18644c340338e8a 0xa242da40bd9312 0x24c418189428343 0xdee2b48dce8513) (w 0x1ffa1c4c67b0d51 0x1a1c78547418892 0x4640ca47458c76 0x17345694119812e)))))) (q (q (q (q (q (w 0x6cc22a80ca8f13 0x92c1cf479f8166 0x159c20c424b8732 0xa3c12b47a98ab6) (w 0x27e43338a38851f 0xf14424859f13c2 0x1ec62c08ba90b6a 0x2caa3ddc4730d1d)) (q (w 0x2e344b487f38e8e 0x2066180896e8fff 0x20762e682110779 0x149241bc27104ad) (w 0x14962c584ab0dfa 0x1a84208863f0f75 0xcb419d87c48d43 0x12ac382880e865b))) (q (q (w 0x160422884d910fa 0xee43ff433b93c2 0x41c18d43b991ce 0xc6e318868e820f) (w 0x33d23ddc3bb0831 0x135c51c887d0892 0x7bc12547ff8dc2 0xece3fa83b29253)) (q (w 0x28e426c828b13b1 0x24a23fac6e10ffe 0x2aba3ffc35b0e9a 0x27e43fa49298dc2) (w 0x12ac26c47f593c2 0x4b443e493b8b16 0x151c532412d8ec6 0x252e3a6824a928b)))) (q (q (q (w 0xee44a7c50312c1 0x26be180895892a3 0x6ca4dbc63b17c5 0x2c43cf81ab0a5a) (w 0x11843618f308a5b 0xd54538835f0b22 0x270e26385e68f3f 0x28ae32885cd14c2)) (q (w 0x1b3452ac20905e5 0xb4453687e31412 0xeac57347e386aa 0x20e6025883894bf) (w 0x94e128825306f9 0x30ca531c78511cd 0x15a46e94a758d92 0x2a0623d88ca94f7))) (q (q (w 0x270e32889c31b45 0x1c9c0d887010f75 0x1eec38087268363 0x36746c68679098e) (w 0x156c20c44c78ca2 0x2a4663a87288f77 0x270a3c7c78f0de5 0x2a7e5c889c38d8a)) (q (w 0x2a423c7c9590f1e 0xbd4548c2fb0d9a 0xd5463d85670992 0x23c408a8f289543) (w 0xd544f88cda954b 0x8824f8ca710d96 0x380c44e4221913a 0x20e41f74aad85a2))))) (q (q (q (q (w 0x105c20980b508ca 0x2f671980bc816b 0x29c410786cd05e5 0x19846d843ef86aa) (w 0x2164366835514aa 0x18744c348398abe 0x24f20c3c1871312 0x61c49f89350c36)) (q (w 0x29561af846090b3 0x29ea557c2c11139 0x304481839b1646 0xe6e67988cb03e2) (w 0x4544f88de91829 0xeac032801e93e3 0xf34407876303fe 0x6040bf8537078e))) (q (q (w 0x228c2d78e990a8e 0x23d200fc8a110a2 0x2562032c9110392 0x724481417f93e2) (w 0x250c0bf851a8303 0x22644ed86ed09a2 0x18b437788a110a2 0x1b7452585811262)) (q (w 0x151c2db417f92c2 0x27140bf41ff88e2 0x21c07e417f92c6 0x6f448d408785aa) (w 0x23f207ec6850736 0x1ea4110439b8392 0x24644f888e08757 0xb041bc839c879b)))) (q (q (q (w 0xe6a3d4c1df0442 0xe6e48c83cd1cfe 0x119c0e580871191 0x159c2d789010832) (w 0x1ea429885690ab6 0x250a043c1b713e2 0x70c07e43cd93e2 0xe6c0e088e70736)) (q (w 0x1f541aa8c7a81fb 0xe6e2d88531079a 0x3f460a808711c9 0xc3c4ac839b036e) (w 0x27e442885811496 0x226444b88a113b6 0x1bb4498862d0dde 0x25844b1817f0dba))) (q (q (w 0x3f636e8e74810f 0x82043c9c5010d 0x1fb2010c0c904ee 0x19443938a610d92) (w 0x1bb41aa8c5682ff 0xda42b542779262 0x24c21cdc3970b62 0x353447343cd98ae)) (q (w 0x9dc61986cd079a 0x2e0c3768931061e 0x21e04386ed1262 0x24c413bc6ed18ad) (w 0xf341aa8b82879b 0x27ca2adc6ed1262 0x3022b5cd6f1952 0x1adc13447a9837a)))))))) (q (q (q (q (q (q (w 0xac469141bf837e 0x1ca433f863b08fe 0x145c36682df0a62 0x160413b81151a9a) (w 0xc3c47389670c66 0x21e2ad80871262 0x6dc62b8a5d178d 0x292c498830f11ce)) (q (w 0x21e3768033010e 0x1bb40438b831265 0x2a446a64087938a 0x2a944b94269822a) (w 0x292c185830f129a 0x32d2043c0871272 0x375436584cf0a0e 0x43c0f48e6b032a))) (q (q (w 0x4b213bc35b0ad2 0x7a095c87d0256 0x7e45088511ca6 0x8ba096c7cb0aad) (w 0x232c4b286d100de 0xd546a68b1f02c2 0xf1419d81231286 0x276c00f8e990006)) (q (w 0x14c40e581b71132 0x1b7445088510b5e 0xe44b88671d72 0xc00fc1151285) (w 0x1bc0b04003945a 0x11d42a385ae8677 0x278407e85b48aaf 0x2284428889713f2)))) (q (q (q (w 0x156e283894681fb 0x33c6b782870ad5 0x1044c7456b93f2 0x135a33fc4d509b2) (w 0x271c1e586bb007e 0x1c243428cd68f97 0x1f564e285a5010e 0x258c48180031ac1)) (q (w 0x292c4b384790dde 0x1b743ad82771262 0x1f542d280870dda 0xc3c4738033148a) (w 0x1b746b040039262 0x322c732891a84ef 0x85413b81cb037a 0x353448182fb05be))) (q (q (w 0x16043ea896706aa 0x1d6c522821b022a 0x1f543768033079a 0x169404385810006) (w 0xe498830f11ce 0x1f54001863312cd 0x19ec11040039262 0x16c423385310d52)) (q (w 0x3212043c74b0b6a 0x9de2da85b10a6e 0xe721e6c89d0729 0x7c4065839f18b2) (w 0x232a3eac2cf010a 0x1fb645088511686 0xdfc3d4855d1235 0x1ea46fd876e8f53))))) (q (q (q (q (w 0xf322aec1b70aba 0xf3616780850a5a 0x375a296c7cb12c9 0x1fd23d4c8cb14ba) (w 0x1ea409189fd001e 0x375a3d4c6851236 0x1d2c6f841a7834e 0x254c2b4878a8f97)) (q (w 0x1d2c2ae47f59226 0x15763a582d1156e 0x58411580dd0281 0x232c4b280850b3e) (w 0x65e0db81970386 0x232a472c00912e9 0x11ec233874b0faa 0x21442da895912ce))) (q (q (w 0x1b743778d611142 0x387429647d58006 0x104404280df0f72 0xcc465894314ba) (w 0x8ce43389e10466 0x1f5418080030dba 0x16d423d84691d5a 0x240644b86ee8a5b)) (q (w 0x2402296c6dd0a5a 0x1b7429685231c7e 0x1ea2291c5b10faa 0x278411984ab138e) (w 0x259c29189010066 0x3ab423c846908f6 0xc0400186dd0b6a 0x8ce36e8d650faa)))) (q (q (q (w 0x21f2291c55d12b1 0x3e09189fd001e 0x28244ec82590da9 0x203c00783cd06d2) (w 0x1344465891b08a2 0x2322007c9f913c2 0x15a410d8919034e 0x74c1808a4d1206)) (q (w 0x71429141a7839a 0x9664b380030466 0x31240c88667032d 0xf141e5895906b6) (w 0x240c2b4810f1d32 0x27e4455825908f2 0x6f43778897113e 0xc36e84d1038a))) (q (q (w 0x259a0cbc233036e 0x14dc00742598aba 0x6dc2d281cb0aae 0x282007c4790b5e) (w 0x246c0b38bd904a2 0x240c087835b0322 0x11e42d78531001e 0x2284428895904b2)) (q (w 0xc36e86ef112e 0x69c0cb8233036e 0xc0198233032e 0x251c004896c801f) (w 0x59e283895a8143 0x3e00780331489 0x65e4a3821b120d 0x1f8a007c581001d)))))) (q (q (q (w 0x46c26d41a78e96 0x96600788e68467 0x33ba1e6c943060e 0x116c05a4225844a) (w 0x2d4c14e86570832 0x8841af872f0e02 0xd5453682d114e2 0x2d42988572816b)) (q (w 0x7dc1b488b508ce 0x39fc53684a11742 0x335c1aa81a714a2 0x1344384895912ce) (w 0x96400780030b4a 0x15aa007c5f1079a 0x225c4f089f91d4e 0x1b7413b87e70dde))) (q (q (w 0x86c4818d650cd2 0x3c1e682590dba 0x3e2c08259061a 0x92205ac2d1010d) (w 0x22416786bb1e9a 0x1d144ad87ed0cfe 0x14c405a896708f2 0x16d42d88ead192e)) (q (w 0x276c4f089f910a2 0x226444b88a101fa 0x86c4b189030dde 0xc36e8355087a) (w 0x3e0078965079a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,9335011860384760733783),(2,7464404635824395861757095815282751),(4,8265100717857529208985),(7,5131977050515743566155150862770208),(10,99135754550044025355288644),(12,869298643810984093),(14,1157518019946799189),(15,117108257234996),(16,515044718533180521813973803150),(20,66800826099900788803485832),(25,16979255381),(26,59243416400319521383055493),(30,16711852118),(31,7261830582517546880698291272876055),(38,9445818460256972906672),(39,113260906135695),(41,761165517469425716),(43,1873550777609060432),(50,8486204919017993150497),(54,10201538613),(59,7416311777694326096007),(63,62871559003799854209179781),(67,7140034650991570288483484614508576),(72,1121523314164293729),(73,9445746381770133381279),(74,761165517469425729),(80,554661520279203664096678903860),(84,37783433354946641343717405),(92,549707643026093256057979797638),(94,1080990367828877417),(95,1022660578126969299812276125746),(96,139100905013276),(98,4612194981816908103728),(103,15237519568823500128294),(105,75264155684703896891342982),(107,16711360608),(111,1139510223205376148),(115,2140029502325107515398),(118,954848886466486293),(120,267426484283635825972804730953),(122,136894969708568),(129,117108257235078),(130,2271904729128305565936462770585606),(131,66498779238544706425299091),(137,77682819079699906169593920),(140,66498779238544706290983045),(149,983027758704023976658424029188),(150,37480131907821365579317276),(151,9076879075184429351078),(152,136895640641589),(154,968373436022988947),(164,1711436585126035516),(165,2393581851056341321034930111848468),(166,7748182561631967943457841244282924),(167,4868342870219668704828303776424020),(168,2393596711475411687861041419141193),(170,1843241),(174,1026930677478531177),(179,14295441480),(184,3914970572158736879470971823734916),(185,67103020661321796974485639),(189,16711360584),(191,77380587593330983257514152),(192,85768416796697),(194,435803256654214220941869826184),(195,1080990367828746281),(197,1080973873006977129),(203,9335011877973658075164),(206,9150287705672744869909),(207,633901773564598946090261651632),(208,279807698175895012607363776544),(211,9335137974922249576607),(215,67103463518288104782012566),(216,77380587593330983257678030),(223,508963389050642505),(227,8264843959344669401113),(234,1139543212245418148),(240,633891798266001797567702925336),(245,495227098475293022528681279516),(254,2535603289261842402432283144724521),(255,12986944719391476154397),(256,250091091644622525645818544165),(257,636377350968947892725057233065),(258,7221260807318735326679160785797124),(268,5192923314532313487735890480005144),(269,139102516584605),(270,77380587593330981445533873),(272,9445872508950931841198),(273,9335137974922853712048),(274,7261830583424462606339795325353990),(279,9076838540037124849798),(281,7859182269645496508573),(282,9335137994716478873769),(284,59488916131985557472325847239551680518),(286,99517815898244),(287,27203967239142594794635270),(293,9445872497404247769248),(294,72241841050086833722220694),(295,111225344864159682557190192),(297,12819210398),(300,76472416948593431595900952),(301,126459139006569),(303,869296994006646920),(305,13134550210374361653293),(306,37480832969667857997201445),(308,5192923328738667882503840757883033),(310,1842018978516606982),(317,8744747577974843482260),(324,12080971801),(326,126455716831366),(327,105015844151468),(328,129660873245405478073344021),(329,8486529193585601749044),(333,549711874229559411913618800788),(340,1376352),(341,17181909094),(347,1121528258879160404),(353,72845455265533977341075592),(363,8855301943827497287845),(364,309521886228293921513503588400),(366,4612122918172804505629),(371,32945590042491546430193692),(372,125909249589285),(376,716156463525970052),(394,274855634311405921422960656412),(396,9298023808193998979227),(397,111225640025578960065265737),(400,1108009767241474203),(402,75564874335441879278280851),(404,279807698323500492044639010848),(406,1819487788119474205),(409,9445602263833009979551),(413,5903647236803349586055),(417,34155954870289455863308317),(419,111225344855152483302383633),(420,544992185599828041),(423,725165861937610782),(430,103915996954781),(431,9445872508950931742893),(433,139103053660317),(434,35666890761360860283920409),(445,9445872506201683009693),(448,13245325257006199382081),(449,4612122915425703477313),(450,34156250045217882449068076),(451,136350717116481),(452,9445818460257039810735),(455,85770296369245),(461,42539210835689464714216706868010254368),(469,77380587593322186224967854),(470,881516070503235683983752314957),(473,14315123807345938309124),(476,139103724535960),(478,1031448573777313925),(480,13208364209366677250121),(481,564564738657337360201624387716),(491,846786654278528858547206938706),(493,981902929958609095),(494,8523404684932469547160),(496,1080990369707925609),(499,7121168344774290382871),(501,596759340149382546285063635079),(502,348491185451040392014089515077490910724120),(503,77380587539282838114705577),(504,74357830277398993468489897),(506,815247201072816281),(507,4538250364688819142700),(512,520010609694610540043954201208922185170975),(516,8449563658843757912233),(519,1139536062601142440),(520,224306412503116),(526,15385052987366054699085),(532,37783101318059662709833774),(542,9335092958717990576297),(544,13614260143428863828028),(549,85767611654165),(551,16710893640),(552,1860048774350102601),(556,141304224751680),(559,250093207855174734044971270217),(560,9445872497403442348204),(566,9445818463005819134127),(567,16711852056),(571,12986944723789791100945),(576,6815166954715201037145109479039009),(577,33853465129440271045066768),(585,72845344589573134576918664),(587,139103322218702),(590,945823066051981443245023961132),(591,1080987069898621072),(600,788222854730760324),(608,702645111263600673),(609,68915413338628502156787877),(611,633901773859769369270167445601),(614,1080947480969355317),(619,1540282755446259734),(621,7121258456903845126292),(622,34155733486842573815881798),(624,12544222866021097381908),(651,9445872497404247711892),(652,9076883578784056729766),(658,1891562427138105370),(659,8265145769249046364316),(660,5903674260050381176964),(663,1139531116677685405),(669,12986944727637813633041),(678,9113723013288842141860),(682,6383334645262242160775),(685,959365686944661556),(696,1135030266232471708),(697,64681995929876192427737120),(698,36574359943371621724192800),(702,9445602263832808644765),(705,12986944727638753157151),(707,12986944721041146249247),(712,1153060608063275196),(716,7932901679850289528979),(719,130857387475110),(720,1008928926910234782),(721,1612350795918647366),(729,9335137994716412084388),(732,74357239909522245437104278),(733,1108012517093875847),(735,8486529178192438960152),(738,279804977834492412866719129629),(741,31133566511758590756855830),(745,626470506182335285602792186004),(746,77378373754336014173970577),(749,13135149190774271000612),(750,1035953272043544681),(751,9335174030111373131952),(752,945897415690972116777819766831),(754,8892344059559182409887),(758,1080989263015370837),(763,4169432582853663203336),(766,108203399286038329102753862),(768,1139536611954204825),(769,7748358370275519288229152630349873),(772,1720443784515035223),(774,1121522208880844897),(796,846776246754943110),(806,99135754568056224505733137),(814,9335178527112722612397),(818,77380550699847784177467564),(822,66497856775238581711151237),(827,1026944420367245417),(838,16712130662),(841,596756922297770352370051809449),(845,1139510222534189209),(848,67798376576657329583392229632753909833),(851,1139536611954204808),(855,8449626715836416032917),(857,210013029646387),(862,139101174472756),(864,15790962431127678763058),(885,16644751479),(898,13134590742770001485897),(899,299617156988141719590401204253),(906,4868332964281059952614886513688712),(907,4612122919274463854624),(908,14020088505352482988085),(911,1720443785253339230),(915,9445872513900143747292),(920,136346421878869),(921,67103500276667713489936531),(922,477901681024119830797096222852),(923,13577348635934797389872),(926,210014103650366),(927,99135754586070623149162501),(928,33551454954395203388096516),(942,135802303709236),(943,106115557138606),(944,216055242866692),(945,218254266122244),(946,37783285731455555479281717),(947,213858904293420),(948,1720442134777831503),(949,1585329197751197713),(950,224851335888900),(951,711654512695975969),(952,1878051627853185044),(953,623994323798635252136325742724),(954,202868016463976),(955,11400650838089163833364),(956,16710795288),(957,37783433282889047305846804),(958,3579082729299630407712),(959,9445602263832808644761),(960,9445746381770133455005),(961,7121298999746992775313),(962,11274723353),(963,15717068780756244143063044),(964,1040457422299799716),(965,626470203544961933733667250324),(966,69219342056131922356371588),(967,633901773859769359371341201472),(968,1153060608666992819),(969,518611098849665753642605985491889563516953),(970,4612068869479717904404),(971,2109568691251538281200733216997384),(972,1153060604975915181),(973,1153060606586691772),(974,633901773380077451713015414940),(975,5192923329041010049393839501123750),(976,3350811),(977,3547421),(978,96768366002309),(979,3547423),(981,108202919607636519910301769),(982,3252517),(984,69821590838674304390135830),(986,3252519),(988,3350823),(989,1139532216055480524),(990,2324523968508660645906),(991,213861052039244),(992,217707194990636),(993,216060075294796),(994,222105241501740),(995,224854020571180),(997,9335137998563561709737),(998,3350833),(999,1040427732532756625),(1000,222657145061452),(1001,307037240588872628475169177628),(1003,846776247426293908),(1004,8781690619463803961513),(1005,3547445),(1006,3252537),(1007,1032479775865302696979031826468),(1008,11363937476332505939988),(1012,60754426109895166410244228),(1013,1139547609687924917),(1015,113945760035719670531948623),(1016,815247201408360596),(1017,139104932913345),(1018,5132043905324265214423835292893212),(1019,3252551),(1022,1139543212379906212),(1023,1139534415548391581),(1026,34155954825245761330094088),(1027,7261914757906635710466344683380773),(1028,124807187701924),(1029,41875550212574576816406327706684489885),(1030,126035128804232467466305562),(1031,217709342736460),(1032,9076838540038265684103),(1033,1040455773166313607),(1034,135805055565988),(1035,3318097),(1036,954868682239672373),(1037,1720439936224075835),(1038,1040457422299537541),(1039,4464575988282216226838),(1041,309520676343139992123599929364),(1042,1711436584052219964),(1044,2140029502323630850052),(1046,2924887),(1048,99136086640974748803342353),(1050,3514711),(1051,103916332499109),(1052,42540427909027167736233862451151937705),(1053,31133566489239492302766102),(1054,8892344059559182409885),(1055,125732454658992389506015302),(1056,14020088513049668362285),(1058,192970331111500),(1059,1026930674324283433),(1064,3514721),(1065,99136086640974748669059080),(1066,34156139369260889183625233),(1067,623994626029937016361509421204),(1068,1080990367829262441),(1069,1031423831812767891),(1071,15385147560759206117436),(1072,3449189),(1073,3481957),(1075,3383655),(1076,31133566520768538924982345),(1077,10201079849),(1078,3481959),(1080,12080586817),(1081,33853944789819433645621292),(1082,3557105689),(1084,1783478785128718412),(1085,1031423831544316038),(1087,14093861976347406483503),(1088,33854018585804027250196524),(1089,849263743541209680654845591644),(1091,9445602264932722991264),(1092,99517749108884),(1093,1008889885857685557),(1094,56494725369673081465992047972109565956),(1095,1724986965352947794),(1096,959366238378991749),(1097,131956697145449),(1098,8412616104406569263134),(1101,4612231011163079073852),(1102,139101174472878),(1106,1080989268317249641),(1107,125357748330601),(1109,3481969),(1110,8412670170691841892436),(1115,12618117933655130808342),(1120,1540278906819698713),(1133,963883583378350217),(1137,139100368904339),(1138,564568365619160044439608262720),(1151,448179029088864419654016999516),(1169,117658348167263),(1172,14094852755069543628822),(1175,12544240880419607224340),(1179,963862685744357416),(1181,1540295949854367766),(1186,240188478467435059386320781341),(1188,9335174030110769184968),(1189,9335065932172424085664),(1191,14295441504),(1192,1139537713613406304),(1194,1108016365720846471),(1195,8744567407048492089396),(1216,1080973868241920017),(1231,9297861653862831333392),(1233,74357461301979076927676551),(1234,1031430429688012936),(1239,12885893173),(1242,13577312602188096593959),(1243,1031448570488528965),(1249,9335174033410109513941),(1251,12618036868861838114889),(1252,131949516365927),(1253,131956831363177),(1254,900799097895395409),(1255,846776247090651269),(1256,1720443785051881534),(1257,12618104422856248696854),(1258,114860497212369227316109380),(1259,12885336089),(1260,210013029818430),(1261,3416421),(1262,279807698323500494243930701892),(1263,869294245831483545),(1264,3383639),(1265,105563317338165),(1266,3416445),(1267,37782916796576829731733536),(1268,37783433354953239219109968),(1269,37783433354953239219109920),(1270,37783433323428041827393568),(1271,299617156656100321316296720413),(1273,1720442135448969310),(1274,12544348973408069525524),(1275,99516071190662),(1276,3383679),(1277,3137917),(1278,87421443301508),(1279,102767402561860751554420756),(1280,37782363340203724858834988),(1281,309521886228302930912586989648),(1282,1157564209166024768),(1283,1153060609405583580),(1284,106115691282591),(1285,108203214782563847118823494),(1286,136899466002504),(1287,84120693276744),(1288,77380587593330981982445756),(1289,65977140707352),(1290,210564597858408),(1291,869291495843684413),(1292,4612235505416387600413),(1293,869283249036984350),(1294,292183169190877664491052728342),(1295,3137889),(1296,1724931989905735712),(1297,1544781406935744532),(1298,279805582297442758076450619465),(1299,107598235323379625314820132),(1300,3416405),(1301,77380587593332083373285564),(1302,1080989266169765993),(1303,864775246732394560),(1304,292183169190877664491053039648),(1305,99135754595085519656919108),(1306,1720443785052012638),(1307,3449173),(1308,14094852763866106617878),(1309,7047444454062500708488),(1310,4612194978517433884692),(1311,1720443785052012606),(1312,9335137995816191828137),(1313,13490135124),(1314,10268344392),(1315,106113677393950),(1316,954875284611965077),(1319,106115355779241),(1321,8707894651362471149736),(1322,9445872508950931742894),(1323,846776247694598291),(1324,14130714927699797540944),(1325,3023207),(1326,84122639433780),(1327,250091091644622533893229264902),(1328,9445872508951536042172),(1329,11275534389),(1330,3320765255823988736044),(1331,103366241001619),(1332,117110606307475),(1333,959366236432547972),(1334,9445818439365111021737),(1335,1720506457684451415),(1336,9445872513898734166197),(1337,1153060607526084765),(1338,9445872508951536099516),(1339,124806717800596),(1340,1139543210634780829),(1341,9445872513898264404125),(1342,1031432078955454612),(1343,2924885),(1344,79171347423305),(1345,8855464059666629992472),(1346,1139546507558756505),(1347,29319845709414273399390228),(1348,3514709),(1349,9445818464106471563440),(1350,9297843613625530097688),(1351,1085473624411111560),(1353,725163654659670032),(1354,3449209),(1355,4464580494630958309396),(1356,1720439935150547006),(1357,1843368),(1358,9335052421375286984858),(1359,1139547611097506005),(1360,633901773527669419250218868904),(1361,1040428282288341127),(1363,8892402623948336406704),(1364,911193692829240380157581721669),(1365,869294245496037512),(1366,633901773564598932896122118313),(1367,1139543209829441713),(1368,118207768879236),(1370,1085473624411127944),(1371,9445872482559699689625),(1372,37783101313563760603562032),(1373,117110136283270),(1374,1711436584387518493),(1375,208915598639164),(1376,106389051217826614903808017),(1377,208915598770236),(1378,12581242474750769070140),(1379,623994626362140554120622637228),(1380,66498779337639292866560134),(1381,869298093920936096),(1382,86321931657350),(1383,15436013655),(1385,1031448573777617060),(1386,1531305793096949828),(1387,33854018585810625662386222),(1388,3449175),(1389,3137879),(1390,36876406926329292692013126),(1391,3449161),(1392,257520848090832965900827885576),(1393,257520848017045989606123896840),(1394,257520848090832965900962103304),(1396,257520848017045989605989679112),(1397,9298240002969432588484),(1398,9298240007366002417800),(1399,139100905971886),(1402,1724947384947671100),(1403,1589839396126556220),(1404,37783433305410893599178784),(1405,1855551774141546556),(1407,30226466255621554296102916),(1408,1540284404713799750),(1409,12987016787981905371153),(1410,2793801),(1411,62870636653085369849487502),(1414,8191210140077483212833),(1415,12080128025),(1417,13134568226422340083780),(1418,126034501659974905484714052),(1419,1724931989905834064),(1420,129757741858885),(1421,126039224589476448027975762),(1424,85768417288277),(1426,208915598770268),(1427,9335160511064878760114),(1428,12544222866021097578525),(1429,17181909223),(1430,8412616123095850721344),(1431,16711753752),(1432,1026918033095172228),(1433,131956697178221),(1434,12987016787981905764384),(1435,37783433305411993916112928),(1436,1544788004811014176),(1437,139104933036096),(1438,3514697),(1439,3547417),(1440,1153027619291390109),(1442,227806659853984634505198206984),(1443,12544240884268099321929),(1444,810733705034899477),(1445,3121493),(1446,567044848352607465658708041748),(1447,114860497212360430753120276),(1448,3579082729299831734292),(1450,10200981545),(1453,37783433354950489835978772),(1454,125357748035653),(1455,14020088513049064480837),(1456,1085497264380436561),(1457,125905154768936),(1458,1031448572635545640),(1459,141303956250688),(1460,1040433780048076967),(1461,8523247041900530950301),(1464,105015844151461),(1465,257520848017045989606124191776),(1467,1032498818955718821412696924228),(1468,279804977834523939713378205728),(1469,99136086627470547662479430),(1470,29319587432472643843104788),(1471,995412079304810661),(1473,16644571177),(1474,12885237785),(1475,12886278169),(1477,29319661241973536102719517),(1478,12886376473),(1479,1139547610426015896),(1480,139104933036273),(1481,139104933036225),(1483,864776896871931929),(1484,3481929),(1485,1540284404713824326),(1486,12986944728738130296861),(1487,12987070831177568067609),(1488,86867257270295),(1489,954849988931477588),(1491,563003283292282909),(1492,29319919505397767626555414),(1493,14020088513050473963612),(1494,16711360598),(1495,12618036865012607475737),(1496,37782695435645196773670965),(1497,16711360596),(1498,108203214782563847118676038),(1499,14020088513050473570349),(1501,9445602264933125587089),(1502,12544348966810663755796),(1503,85772108210197),(1504,131957435981998),(1505,12544348967910376710164),(1507,9445872482560035258516),(1510,136905372786913),(1512,12581147876616525348872),(1513,131404458836126),(1514,3121509),(1515,881516070503235676836121051156),(1516,6235720160275651002503),(1519,1040457422433992870),(1520,106115557081245),(1522,886400735609443500038719873062),(1524,1026924081684324520),(1525,1121520016099434630),(1526,4095641104608263618604),(1529,16711950360),(1536,138548934615101),(1537,14631403599),(1538,9445818439364976574623),(1539,14020088513050473963580),(1540,1720439935486115902),(1541,1153027619626934417),(1542,1153027620096696465),(1548,626473226044032464684051505287),(1549,75564874335441879278280861),(1550,563016480854884414),(1551,103366240837765),(1552,103366240018453),(1553,1153027618216861757),(1554,9335065917328211648672),(1555,563016480854868028),(1556,1035937873579024425),(1557,1080990368634101844),(1561,9445872513900143747260),(1562,1031427680908976276),(1563,85770296336469),(1565,9298023808193663434908),(1567,99135754586077220420763656),(1568,108203214782563847118823462),(1574,4612077878328240087065),(1575,105564391800896),(1576,9445746381770133438623),(1578,1108016365720871110),(1579,16644472873),(1580,1139516821416157327),(1581,9298194926832661831741),(1582,1080973869852729385),(1583,9445818439364506919072),(1584,1130533264211607716),(1585,1720443782971244575),(1586,125355601207437),(1588,1720442135448969278),(1589,1720442135985766462),(1590,3136320334185749331972),(1591,102762421323924269040902169),(1592,99136086640987943144554504),(1593,3579051200253008257049),(1595,77380587620358628872519861),(1596,9076766473646993752159),(1597,77380587534779238151790760),(1598,1157561459784024129),(1599,106115355779217),(1601,7932820615056929751176),(1604,968373436358566035),(1605,106115355779088),(1606,106113676836880),(1607,37480722248671019093557292),(1608,37783285731459404239716384),(1610,1531277205727518788),(1611,1585320401255530525),(1612,1585320401255964704),(1613,29319919527918514005606420),(1616,1909593320134131806),(1617,62870636594536924620849285),(1618,99135643833552435346219033),(1622,1720439935150284831),(1623,107599010140684363347304516),(1624,12987070831176964505632),(1625,1711436585461653564),(1627,4624934147632914851794182187778205),(1628,1711436584052031547),(1629,1711436584052023325),(1630,1711436585461653596),(1631,1720442135784071215),(1633,9445818447610508075117),(1634,33853243727977340482420752),(1635,1139542110049312935),(1637,13134568226422474448964),(1638,841829755485587614731245502468),(1640,7261974183562103984810181383544864),(1643,141295566585920),(1646,77380587498735597255950484),(1648,115465033909158333964238927),(1650,115465402830529009944223776),(1651,940942028867007175288410374204),(1652,99135754568056224505602065),(1654,1585320401322639391),(1656,13577312604388730724423),(1657,106114751266832),(1659,1720439936224051259),(1660,33853944789827131569438764),(1661,30830929201458765682499590),(1663,1531292598890307652),(1664,14056905430107817787460),(1666,9445872508951535780027),(1667,9076883578782177681577),(1668,77380587633869974691815598),(1669,4612122918172804513823),(1670,222657614962764),(1671,217709812637772),(1673,12987070831177568526368),(1674,132504104681649),(1676,138544975421525),(1678,1032479775865302696979031826500),(1679,869294244891959444),(1680,9445818439364976574609),(1682,1711436585126035547),(1683,1589821251701473300),(1685,29319919527918515347783700),(1687,36876591425296876916408352),(1688,62870636662092569238446220),(1689,959366238379032733),(1690,131957436063918),(1691,37783101282034714451451940),(1692,54504960150234700186573878032471719942),(1693,12027664488512367419431),(1695,1878069770868924493),(1696,108203214755541699263078479),(1697,62870636590033325060661384),(1698,88859848099756237056704551),(1700,12544240884268098854917),(1702,959370086871089305),(1703,12986944728737324990481),(1704,12986944728737324933137),(1706,37783101313563761341857872),(1707,37783101295548812942344272),(1708,1693419988264476745),(1710,2535581006341135292622127065735221),(1711,25233924200),(1712,36574359983904018504687648),(1716,1693419988264558665),(1718,108203214796074095909396553),(1719,1720437186975481918),(1721,279807698175895011507852148768),(1722,250093207781356229803358027796),(1723,299617156656100326264434589725),(1724,1035937876733272169),(1727,1085493419445756077),(1729,9076766467046702309459),(1730,1121527164602957921),(1733,129757876101284),(1734,129757876101316),(1736,1720443783441211454),(1738,11274821657),(1740,1153027618150523025),(1741,36876591366748432358686752),(1743,61147003104704681136616215439278194764),(1744,1842020078028251140),(1746,3468402264857574031380),(1747,1711436585126027349),(1749,34155954825245761330159633),(1750,99136086640974748669124625),(1753,9445818463006959935664),(1755,12544240884268099248148),(1756,13134590746619634556964),(1757,77378373745324965554774164),(1758,9224480049372071608498),(1759,12986944727638283100185),(1760,12544222866020157857817),(1763,36876406926330942429200416),(1764,12987016787982039638033),(1765,1031427680908943508),(1771,6235715653377287422097),(1772,15385021453371428806681),(1776,1139543212245663908),(1777,792726454291079303),(1778,12987016787982039588881),(1779,7121289985950399856799),(1781,1585381974309847132),(1782,12986944728738600050713),(1785,9445602256685983105184),(1786,138554573168781),(1787,127008962543780),(1788,9335178524913699397813),(1790,1135039063399170237),(1791,5213205741062439599101694346436777),(1792,4058720597062372016160),(1794,8117436686676624883865),(1796,1693419988264460361),(1797,1031423831812808851),(1798,1032478869355378394698168442901),(1799,959366238378950809),(1801,1031448573777313941),(1802,131957436039345),(1803,1031427681311695017),(1806,1085494515534733448),(1809,1837528577726980174),(1810,4612172460519766794272),(1812,37783285790007848797437984),(1813,37783285790007848797380640),(1814,10201079861),(1815,9335137998564367016093),(1816,1842018980395655174),(1817,1080990362527146057),(1819,14020088513049064284205),(1820,12986944728737324982289),(1824,37783433305411992103944221),(1825,279805884528888644087987830792),(1826,107598235323386772274618404),(1829,1139536614974202029),(1830,1585355586030764112),(1832,99135939067026007887781958),(1834,846776246755074181),(1835,567044848352715553701045698645),(1836,14093875484396838723671),(1837,14093861976347205443671),(1838,1837521980522930254),(1839,448172077617814162800445661257),(1841,9076798001593970114583),(1842,7121289985950399848601),(1843,1031430430090764457),(1844,6235720156976914792583),(1846,5030592243528567645568295047970964),(1847,1585320401323090000),(1849,135802303979684),(1850,7748752081750106455210566913482784),(1854,12101681162682389569604),(1855,1153060607123431581),(1856,257519336601526065335468851208),(1857,257522056942897136030431387656),(1863,12618036865012607426579),(1865,761192459464155268),(1869,103367511432038389123325971),(1870,12618036865013211799574),(1873,15385147574503101579341),(1874,299617156656100325164117655569),(1877,3505273228957730586668),(1878,1585320401457225760),(1882,59485346393230877836646678015892307972),(1883,309518561313305554164793163820),(1884,13208377720165559361609),(1885,1720443784716410942),(1886,37782990615084370416558153),(1887,36876406926330941489274905),(1888,12987016787981905879113),(1891,309521886043794948981476966473),(1893,111225344855152481960271920),(1895,448172077617814162800781205577),(1897,12544348975607361216585),(1898,13577312602188096856112),(1900,99135754491495030840434713),(1901,1711436585125765173),(1902,1720443784716410974),(1903,13577312605488242360365),(1904,12986944723789992796192),(1906,113945870734198511432958029),(1907,222105711403052),(1912,108203399286036679835312166),(1914,108203214755541699262930991),(1915,111225344837124888237309997),(1916,1032498818955718821412696924233),(1917,74357129229057799958372487),(1918,14647097629632178044934),(1920,1085493417432424617),(1921,524948239253386518023917306009),(1923,11275280409),(1927,61147003104702867710993305348097032268),(1929,57430876234641815261855886),(1933,68916889154720540321357977),(1935,98966247743509),(1938,786473),(1946,1720439935150301243),(1947,13134550211474074664996),(1949,10201538625),(1951,1085460430070096008),(1952,107599010140684363212816420),(1953,1040457421158785193),(1956,79172421296209),(1961,99516339626118),(1962,6678405983748827086872),(1963,6678482547141717557264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c05ac30d12b1 0x379a007c58104b2 0x41c167800d0aaa 0x246c46585690232) (w 0xc4ac89030182 0x7040e481d1036e 0x3e12c800f039e 0xcc07ec61f1489)) (q (w 0x12343dd41f7801e 0xedc3e58aad03c2 0x16fc47582190ca2 0x17c4384874b03ee) (w 0x3c30f86130c32 0x28bc47441e18006 0x187c01989c903c2 0xee447a41e1801e))) (q (q (w 0x229c1f68a2a83ef 0x8663a583f30c56 0x22c0268e1d0755 0x1d2c4b2821912b6) (w 0x7dc00784d105a2 0x1360f089670006 0x3c026863102cd 0x1364ac81e103ee)) (q (w 0x2ab424687bb0361 0x255c4a38a110f96 0x184c30c87090526 0xc183874b0c3e) (w 0x272c00781430772 0x1340a183b9001e 0x1340a183b912ca 0x18c44ad404d92b2)))) (q (q (q (w 0x10ac2f341b192ce 0x21c402641e1885e 0x7de47288f2809b 0x8d447483551011) (w 0x7de0fb8601041e 0x83c47583b703a9 0x184c00189630c02 0x28420eac00f0c3e)) (q (w 0x96c66b895b06aa 0x17c4342870912b2 0x754186800f0c3e 0x244bb4219809a) (w 0x284475423591ea 0x45608a85d28143 0x18ac11a80a111ce 0x3c00185a503ee))) (q (q (w 0x28610c804d05ca 0x21244f089f91251 0x16045d0808706d2 0xd540d382d114da) (w 0x2844ac8cd712ca 0x1a1402680030e12 0x45445340878432 0xc47389650c02)) (q (w 0xc3410c804d001e 0x20245694087810e 0x25e40fbc20f06aa 0x17c430c83e1017a) (w 0xf840fb80bc8433 0x25e20fbc21912ee 0x10f44b64219887a 0x83c3c482190c62))))) (q (q (q (q (w 0x3c001889303ee 0x186447b41f7809a 0x3a4c353421991ea 0x96647b82359c16) (w 0x964318823511d5 0x18c41db895a846b 0x272c4b388931e86 0x3c001804d010e)) (q (w 0x239c1bd8180809b 0x259412d80fd0ca2 0xcc384895919ae 0x21e342804d001e) (w 0x7044ac81a71235 0x21c05081430772 0x16fa043c04d0006 0x21a050c5dd0a0e))) (q (q (w 0x180447a40fd90e2 0xc05080fd03aa 0x13404381d1001e 0x65c315890e8143) (w 0x290417281150436 0x73405080fd11ce 0x3c001808703a2 0x18c44894087809a)) (q (w 0x21c0fb40a1920e 0x2f4283821881fb 0x65e28388a4822b 0xc043fa86310ab5) (w 0x141c11a80a1021e 0x7340db8197103a 0x13407e81d1022a 0x286001800f010e)))) (q (q (q (w 0x83c40e87890469 0x45405083b91506 0x13404380fd03a2 0xe22001c00f0006) (w 0x2582007ca55057a 0x21e54d804d8006 0x286026850311cd 0x246c4ad8593103d)) (q (w 0xc1c4a185e51742 0x13fc02680870142 0x259a07ec959009a 0x225c433895b1d72) (w 0x4564b186dd0dde 0xf8408a84ff0099 0x18c39f40fd81fa 0x65e2568e9a822b))) (q (q (w 0x7561e58e8f1d69 0x3f40fbc30d0141 0x8d63a683ee81fb 0x1342af89591286) (w 0x21c07e80a1060e 0x3f64b280a1061a 0x96607e800312a1 0x1b2c330879b099d)) (q (w 0x33746fc872f04ea 0x9de2af874d06aa 0x232149c25514a9 0x1e7c0fa87a50096) (w 0x256461282d104be 0x1d241af829316d2 0x964026855f01fa 0xa4e0508143010e)))))) (q (q (q (q (q (w 0x964026827712b1 0x11f43cb42778526 0x256c4b388cb00ce 0xe5c14e860f078a) (w 0x197c5b48a4f08c2 0x6dc0fa83e70e06 0x20e4397859118ee 0x1d341aa8c251bf2)) (q (w 0x1342af80fd0006 0x38c4ac808704b2 0x13fc050829304ee 0x12243494003809a) (w 0x157c1af8a55001e 0x13407e84d10e92 0x7dc001400f84b2 0x57400788a48007))) (q (q (w 0xe02684ff0006 0x9642af823512b1 0xe001804d010e 0x13400185031e75) (w 0x1d0c3a5897a8007 0x1360df8978801f 0x26ec4df8113037d 0x25b2043c00f1316)) (q (w 0x1362c08977009a 0x3c0438a050e8e 0x24c42848c56810f 0x24dc0df893e8143) (w 0x3f62688939127a 0x2b92089c581037d 0x28453141f78b02 0x219c0ea40a19286)))) (q (q (q (w 0x18c42481d593c2 0x1b8c57285b500ba 0x44c47b42358796 0x25a212cc8f90e86) (w 0xa4e23782778006 0xa4c13b8d950f1d 0x159c63d42938142 0x25ea134c35504d2)) (q (w 0x24544df82690686 0x7da134ce7f0006 0x9a447c806b0392 0x25044df891508f2) (w 0x39fc1e58003135a 0x2a845c3846e83ef 0x284149885903ee 0x21c3a1838683ef))) (q (q (w 0x21a134c00303ee 0x9a400181f718fa 0xc2412c88f08527 0x9a414980fd0a12) (w 0x3f600181f7010e 0x23d40fbc3090f1d 0x24f400189bb0a12 0x9a65508b8684b3)) (q (w 0x28428488f504b2 0x96607e80031376 0x21c284830911e9 0x3f44dd893d04b2) (w 0x7dc49a40fd8006 0xc4c5850911d6 0x28428488eb04d2 0x28607e80031316))))) (q (q (q (q (w 0x21c284830911d5 0x3f44c589350142 0x2312043ca9b0006 0xee2050c1cd03a6) (w 0x21ac49840fd8a12 0x96654c840083ef 0x9a613b850903ed 0xa4e134845904ed)) (q (w 0x9a41dc8aa1189d 0x9dc28480870526 0x1d0c3c780fc8527 0x21c13b82690526) (w 0x189c1d38d1c810f 0x9de33c8c5484d3 0x131a149c4a309d1 0xcfc59b43438e86))) (q (q (w 0xdee0e4835f8a92 0x34521c3c635049d 0x30146288389868a 0xa5444343ab98be) (w 0xf860368942879b 0x332a1f3c30711d9 0xe9c66543ed93b6 0x17a41398a5287df)) (q (w 0x10061b9887e84e7 0x1cf2217c6d912d1 0x28ca21ec5850cde 0x20b44e344598c36) (w 0x282222dc4a507de 0x29dc1de435986b2 0x14d42084461842e 0x1236019895c88fb)))) (q (q (q (w 0x21dc32744a192be 0x1be421444c78f8e 0x2f841cc45238df6 0x162c4e3452d83de) (w 0x9c57645558956 0xcc00189908aaf 0x15763af87d68ab7 0x157e1e584791751)) (q (w 0x165a00ac4230029 0xf241fe4567908a 0x111c53245699a82 0x16460758efc8ad7) (w 0x12fa2cbc1cb1a9d 0x285438f45bf9136 0x150413480568ba7 0x349c2d7460f88f2))) (q (q (w 0xe8c32189d48c33 0x17ec69d85f88c9f 0x195e29a8d248bf7 0x19a437b84410d21) (w 0x332220c63d0c22 0x10ae1df84370856 0x193a32fc5390e25 0xa64341464f8a96)) (q (w 0x355a330c60b0c0a 0xe7a33cc4790c36 0x20fa33fc39916e2 0x1eaa353c47904d2) (w 0x178453246cb8cd2 0x154429e83310682 0x154610f8be48a7b 0x178623c85790b5d))))))) (q (q (q (q (q (q (w 0x116236ac635137d 0x1bee25284bd160a 0x3c635b86b501e1 0x2c943f7853d180d) (w 0x22644f2863d0dee 0x227c455889713f2 0x1cbe078870e8a7b 0x31c4678803b19f5)) (q (w 0x14fc299847916f6 0x153c72f473f874e 0x1d361e78c6c8e8b 0xbbc35c86bf0ef5) (w 0x1c6c17a46b98eee 0x289c25e471b8d9a 0x7523bbca2913b6 0x756031805d0dc6))) (q (q (w 0x16da3bdc0711545 0x9da3c4c4710a8a 0x1d44379427787c6 0x15fc2348ba88f1f) (w 0x2d0400c857c8f2f 0x14ae29581748033 0x15f61a086450291 0x1cca3cdc5491d49)) (q (w 0xc640ca473383ae 0x72c3cd418f831e 0x1e6e68a87568633 0x1c5a3cfc3551bf9) (w 0x308c06247178b02 0x27ec75d40c58882 0xe7419383690e22 0x18f406282a3073e)))) (q (q (q (w 0xa7c05d40c58dee 0x11060788ec68177 0x27ca3d2c29d04ad 0x1fdc3e18d0f0dfa) (w 0x7b469046fd8ff6 0xace1598daa8f53 0x1e923ddcb4b18dd 0xc5c35586a904f2)) (q (w 0x17ac21a855684f3 0xb622abc2110bd2 0x150469b80f1046e 0x3c631e84790c6a) (w 0x34aa11bc5811b49 0x16ba3d2c541094a 0x1a3a3e5c54115ee 0x1bf42fd47d588f2))) (q (q (w 0x1f8e43389f90bf7 0x1f9e60282c117c1 0x34023f6cb4103b6 0x227410e47f58d76) (w 0x1ba413b421d8582 0x194e3298d8c84ef 0x1d8a05dc4630175 0x16fa02ec06300ba)) (q (w 0x11fc56045bf958a 0x8763a5821c8ff7 0xafc0f180b10041 0x16240e085b48043) (w 0x175616a85d4903f 0xff4202803b07b1 0x161423485ae87b3 0x1c3c18a871e905b))))) (q (q (q (q (w 0x225c18989e513f2 0x1bbc60e8c271132 0x328a18ac6d90dee 0x12941b2483980fa) (w 0xfb444243658a82 0x7c416a80cc87db 0x211652d868e907f 0x1c1e36c85890e0d)) (q (w 0xc520b6c16d0b31 0x16246f645998392 0x16c40e8859890b3 0x1b6437788a110a2) (w 0x299419b83748b33 0x1cec51a828b1e6a 0xdd63e887e50dee 0x54a2ccc5490b31))) (q (q (w 0x11a42c347e59cc6 0x17602e880e8b0f 0x339a1afc6f706bd 0x1a0a438c9db13ca) (w 0xfb4348487d853a 0x39b21f6c6690c22 0x10dc1df488783be 0x2c4c497402d805a)) (q (w 0x276c51483a70c7a 0x27843708e74886f 0x226e2c085b513f2 0xa3e18b826b051d) (w 0x76463f83771e25 0x23260e68e40916b 0x1a4c2098453158d 0x1b4469982bd1a0e)))) (q (q (q (w 0x1b9428284ef1b0a 0x24060428f3e91cb 0x135c26a86bb007d 0x3248cc86713c2) (w 0x2c9a43dc87b077a 0xcc47749298966 0x1b544c5493391da 0x20320c5c18b1282)) (q (w 0xb9a36ac4a70a72 0x10542ce42e78626 0x2dfc3fe459d8826 0x181a406c6511b1a) (w 0x15346e5885716d6 0x24d62e6820f0d5e 0xbd219dc1370675 0x8f617d8217047a))) (q (q (w 0x5459284211ca1 0x228459e889913ca 0x28d200ac6d90dde 0x5b249bcd910516) (w 0xb94029416d85c6 0x19b60f3866c85c7 0x118249cc1df17b1 0x1d2c5084461823a)) (q (w 0x8863a58220927b 0x30fa2b2c5650ffd 0x189437747ff8c56 0x1b2e30d86ca927f) (w 0x5fa13cc28f04f1 0x1d541d5417f8e96 0xeae1e38796851f 0x5421e3c3a70eed)))))) (q (q (q (q (q (w 0x94434941518dc6 0x107e20f87d28d27 0x75229ec6250a79 0x189c35041d580d6) (w 0x250c10788a68d43 0x19ec3f888568eef 0x259c2e689350d5e 0x1ddc30f863112ca)) (q (w 0x12dc4a188a712b6 0x2a6c286837f0602 0x1e5e79d80010066 0x199c59289fb0e3d) (w 0x164c6d98a8b0c76 0x237c47088eb0a9e 0x1d5416885e50c56 0x454188f3107a))) (q (q (w 0x23aa3e9c03311f6 0x86430f87551516 0x1d7c5b4829911ea 0x8667338a4f06a2) (w 0x92410c80490c71 0x399c1078a4f0486 0x2a6c00088e90fa6 0x2a2c4ad42198f2e)) (q (w 0x25944e5861f0eaa 0xd443af8b690532 0x90c12480490c72 0x2a6c1078e67149e) (w 0x208a31cc001016a 0x240c5df891b1742 0x1b74449883d0bca 0x2a6c019896b0002)))) (q (q (q (w 0x86405a82190c72 0x1e5c4ac421987c2 0x82c7818f0087c3 0x256c30f89648bcb) (w 0x179412b86930c73 0x9e418b84890922 0x1d54168839d073e 0x6c433b8a9b03e6)) (q (w 0x134410c83e10a1a 0x63a10cc001096e 0x194a13dcdf504f6 0xf5c51a43b5876a) (w 0x3d0c107878c87af 0x94461d43e18b9a 0x143601989928923 0x22ec0a28ad909b1))) (q (q (w 0x1b8433489f31a5e 0x11c477044d98b02 0x25bc10c89708bcb 0x1114440465392f6) (w 0x16bc5f6828b0d0e 0x233a33bcc1d0e3e 0x318461946938396 0x64a3c6c74b0ca2)) (q (w 0xde45048be10136 0xd4c3a983988327 0x119414e86808f2f 0xa7609f83e50366) (w 0xf9622384490e3d 0x111622284430e3d 0xa1e143828b0bfd 0x3a720d7c1d7035d))))) (q (q (q (q (w 0x24ba223c4a51446 0x2dc417d4465894a 0x1a063cb839f17d2 0x1c7e51489db17ad) (w 0x83c7338a4f0485 0x104c00387728f2f 0x8be2e68661045e 0x63a3e9c7511809)) (q (w 0x36342f4802d0416 0xa820c7c5cd04f6 0x8b6116859f00a2 0xcea13dc59d0365) (w 0x12a411f433b83ba 0x8fe26284bf094e 0x1314497842718d9 0x152c24144a9874e))) (q (q (w 0x1d4c34044838a72 0xec229cc1ef06a6 0x98c56143b19756 0x98e4f289db0c92) (w 0x16c461381790629 0x214454a85350a4a 0x24da0bcc5811142 0xe143d543158b02)) (q (w 0x14960e88cb0870b 0x3d022cec6e119c1 0x152c76346818742 0x2d2c65e454b8c8e) (w 0x7142c48d9a8c8f 0x2f541f747ab86de 0x10ec0c6472f8e5e 0x104c20b856c8877)))) (q (q (q (w 0x34fc42585e48adb 0x11a41e48b72907b 0x15e42558a3090af 0x7560ea88488957) (w 0x24d6195833717d9 0x21dc208864b1b4d 0x16043708e2a8c97 0x2c94173871290ef)) (q (w 0x21040a649418dee 0x11e42a48dbe928f 0x254636d8d58929b 0x1c3a4a9c4690b69) (w 0x10862a285af0842 0x131a325c7c70c95 0x14d456b426184c2 0x255e23c8574898f))) (q (q (w 0x2dec49783c50525 0x228459e88991452 0x25ee02482308527 0x1a42031c0630809) (w 0x20a2348c71104ba 0x11540b940e981d2 0x32c06184310936 0x295a061c0ab00de)) (q (w 0xb7c17a445585c2 0x32c21880a4931f 0xafe12882bf1476 0x10c61aa87470731) (w 0x1d441cc83890739 0x8745f48d148713 0x31ea4ddc2d106aa 0x1d7c4a149c594c2)))))))) (q (q (q (q (q (q (q (w 0x27c673389429393 0x30d2502c42316bd 0xde61bc8a090ebe 0xbea3afc5cd1afd) (w 0x266a508c8091c26 0xc2864a158a86 0x299443f8cf88a1b 0x11364e88739089a)) (q (w 0x15a43fc82d047d 0x12fc5ad8a290d0e 0x1b7437740578a82 0x17f62fe89f28d0f) (w 0xcfc59486b715f1 0x15042db884b1452 0x1f9e3f38b409447 0x289e1aa89bb073d))) (q (q (w 0x246c4af836512b9 0x317c1c48a0912c2 0x289c4b586f30dae 0x13e428288e70ea2) (w 0x250c4b3895b0a16 0x150425f46d782f6 0x28be42588589457 0x2ad45478295106d)) (q (w 0xe7c18b8279081a 0x9e63a882d1073a 0x1e1218bca6f0d51 0x256c4b386d704f2) (w 0x369213cc17b11ce 0xa54118440d81e6 0x160407987a48463 0x6dc4af844f12ba)))) (q (q (q (w 0x1e162c087a48daf 0x1b5e27c85050dad 0x141441bc4f90941 0x1b5c520c96b1467) (w 0x20a236bc95b04f2 0xcf4197828b0082 0x287407580fb1b36 0x1df437b87171c56)) (q (w 0x12942c087850dc2 0x23bc499896b0a82 0x141447684f91426 0x5ec36b88eb0dda) (w 0xbd219ec279036e 0x1e1438b80e3064e 0x199c33246d78a82 0x6dc36b844e8ccb))) (q (q (w 0x1d444b586f30d8e 0x1414250850512ba 0xcf44ad84d11286 0x13e44af427984f2) (w 0x259c13c833d92b6 0x221c49c82f084f3 0x269236bc2fb041a 0x1b6c4d048298116)) (q (w 0x86448448ef8dba 0xcfc2df49339216 0x26962c489d09343 0x284e5948b4b1579) (w 0x108433b81990da9 0x162460e8f350b62 0x214444b89f90dee 0x279459282671142))))) (q (q (q (q (w 0x150436c86ef1132 0xb762a482dc8333 0x299236acd091285 0x19da522c37106e6) (w 0x27e44288b250842 0x225c450817913ca 0x1bbc1a083311132 0x152437b86d9184e)) (q (w 0x84e1098e5482f3 0x19de60e8a17184d 0x285e2a085491211 0x3ada2adc55b1339) (w 0x101c46d499d8a8a 0x198470a8091048e 0x2bac4b084131b0a 0x2cac5c6878f0ea6))) (q (q (w 0x1b9417289630b9a 0x257428484cb11ce 0x38c107894313ea 0x2572048c96b12be) (w 0x2446fb84cb13ea 0x183472d88b91452 0x25ac4b086f70dc2 0x1e3c3a3875312ce)) (q (w 0x2cac4af86e501c6 0x92434f8aec8123 0x10d435784a10816 0x17346fb85e90996) (w 0x217c4ae44079656 0x179c45c83a10996 0x361433386991cb6 0x1d3c4b086f70dc2)))) (q (q (q (w 0x4c2205cb2b0b9a 0x132c4ae86b90a82 0x2faa098c33501c6 0x143c33081210016) (w 0x257435c854112c2 0x250c2e686e501c6 0x2c28087588017 0x102c0988aeb0826)) (q (w 0x257c2e6896b066a 0x174404889591656 0x83c4a1802f03f6 0x3f4250400b880e) (w 0x2e203820f0016 0x1a0a017c9f90c11 0x18244af40918ea2 0x1a0c2318b0681fb))) (q (q (w 0x2582090c2511a6a 0x17343a786991b0a 0x342dd80c68263 0x2940fc8e1705ae) (w 0x93412b8a1114d2 0x331c209845708c6 0xf1430586610532 0x396c09186b71602)) (q (w 0x246c4f089f91472 0x38042da836f1092 0x86c23086e10b02 0x1694372837f03a2) (w 0x11e44738d850cce 0xee4725834312ce 0x173428484ef12be 0x246a052c6e51676)))))) (q (q (q (q (q (w 0x13f45c740c78b12 0x7e64ad80a50942 0x13f42e68dff03ed 0x25644ad80a50942) (w 0x29659581f90fe6 0x258428084f50941 0x2c3a052ca33014a 0x1d4c2ab895907c2)) (q (w 0x140428580a50b9a 0xaa44b0850f11ce 0x7de4b08bcd1656 0x217c27e88b901f9) (w 0x250c17f833511ce 0x179c2f483a1041e 0x25ac3a8869912b2 0x7dc6c28667014a))) (q (q (w 0x63a07ecb2b0b9a 0x217c219884b1c9a 0xf842a083a1077e 0x279c0db818e83f3) (w 0x3634575863b0872 0x2e2c19a890303f2 0x256c1f084791286 0x13f4288895f0016)) (q (w 0x155c0fb896b0a82 0x3f44b385cd014a 0xf820c7c95912ba 0x7e62e68f430406) (w 0x257c4fa802f1041 0x80e28884f91e3e 0x236c5a284fd1e3d 0x8a41e2825f00b2)))) (q (q (q (w 0x1b94048866104aa 0x259c4ad84790a82 0x80c1df84130742 0x7dc6c2866703f2) (w 0x3f4595855712d6 0x9362e680a512ba 0x250c4ac818f1c59 0x173407e855703f2)) (q (w 0x63e052895d1656 0x257c2db84e71619 0x160414f88511236 0x21f445885770b12) (w 0x1c3c4f480910cc2 0x2bac37b863b0826 0x11e40c7824d1b1a 0x259c0fc820312b6))) (q (q (w 0x150459580fd0aae 0x2944b586e512ba 0x17340fb8d850cce 0x34c14c8be08123) (w 0xb3c3bd81210e6a 0x232c646891b1206 0x21446f2881f173e 0x18242c08479117e)) (q (w 0x1bcc3a8800b12ce 0x199c052896b0dca 0x20742e681f71b0a 0x14144ad850911ce) (w 0x2e04884ef12be 0x1a642f4820f1719 0x36142d280a50eb2 0x142447385cd03ee))))) (q (q (q (q (w 0x2e595800b0122 0x2562048cb050989 0x250c005893105fa 0x256c6a88c8c81a7) (w 0x132c138819511ce 0x294c13985090a0a 0x18ec4ae85e70bd2 0x1c4c38885310a82)) (q (w 0x18d43ea40fd9206 0x1c344ae850512b6 0x80c4ae41218a82 0x484760895b0a0a) (w 0x34c3a8896701fa 0x160437b800b1262 0x22fc42888bd1156 0x182445c89e5157a))) (q (q (w 0x250c2e68d850cce 0x2cac0fb80a512d6 0x257c27e8b5481a7 0x2c498894301a6) (w 0x7040d9891a81a7 0x2b8c43e829f036e 0xf7427184e71782 0x8bc23c8635078a)) (q (w 0x1b94379875112ce 0x7dc6c285a5014a 0x256c03584ef0b9a 0x24c427e88e709f2) (w 0x13f44738b870016 0x223c2f340fd8016 0x361433381310c12 0x2944b585cd03ee)))) (q (q (q (w 0x2212090cb2b094a 0xb641c3863b1636 0x259c15784790c6a 0x3614333895b0242) (w 0x2c49885cd03ee 0x257425280a512d6 0x21da090c0fd12be 0x48428888e703a2)) (q (w 0x199c052896b12ba 0x257c2e681f71b0a 0x1604697412181fa 0x142447381d10dc2) (w 0x361433389590242 0x3f44af85cd03ee 0x257414889f48243 0x256c288850511ce))) (q (q (w 0x22fc51488511d82 0x259c30485811172 0x482098c6f30ea2 0x3f44af81310dee) (w 0x199c052896b0dca 0x3f62e681f71b0a 0x11e431a8aa918e1 0x4862e68d850cce)) (q (w 0x35fc1ae898f04ad 0x22ac09089670cf6 0x182445d88bd15be 0x239c4ad895f00d6) (w 0x142428284ef0236 0x15042a4895d1206 0x199c052896b01fa 0x24c42e681f71b0a))))))) (q (q (q (q (q (q (w 0x27d2005c0d30016 0x189c72140a581e6 0x3f659c84d681a7 0x200c1518e7d0491) (w 0x15041348ab903f6 0x189c23c8d37074e 0x13e4277895b12ba 0x220c4e941218c7a)) (q (w 0x1b8437b801d0a82 0x8a43d841318b02 0x46c48d855d0382 0x27a42a489030466) (w 0x1414473895b08f2 0x1604098895d0012 0x1d6437b812112be 0x258c31e86e50de6))) (q (q (w 0x259c4b0896b0016 0x3b6c18a87c48243 0x21244f289f9176e 0xeac2da87d11096) (w 0x11e42c086e10dee 0x464083800c8263 0x8a426187ce820f 0x1dec083835717c2)) (q (w 0x2cac083c759059e 0x73c0e088cb1236 0x14d42a28131036e 0x11e448189e90a62) (w 0x1414473895b06f6 0x2c4b1863d0a12 0x1bdc090894312ce 0x4664b0858112d6)))) (q (q (q (w 0x8dc307817b1e3d 0x160408c895d0a82 0x25844b3800b12c6 0x36da08cc12112d6) (w 0x256c78f85410c8e 0x13bc27c84fd12ba 0x2c4b1811912be 0x4844b5896112ce)) (q (w 0x18f431384408233 0x257404a895e8243 0x1bca098c50909fa 0x7de372818f8eb2) (w 0x257c2a084a50241 0x144427e895d12b6 0x297c57041f98a12 0x232c03381cf0bee))) (q (q (w 0x240c11981db020e 0x14c42a485350a8a 0x1bcc37b858113d2 0x4945d081290a2a) (w 0x7dc08c863d09a2 0x1b944b581f911ce 0x2c4b1862707e6 0x41e4b0896708f2)) (q (w 0x183c09083c51b05 0x13bc4ae85410d4e 0x258c372810712be 0x259c4b0896b0016) (w 0x2d6a083c1190246 0x150437b8e25028a 0x25744af84a50b02 0x41c4ad850509f2))))) (q (q (q (q (w 0x18f408c81f911ce 0x259c005896312d6 0x29ac06f410792c2 0x1b4406fc2291122) (w 0xa8c3bd86050b3e 0x1a3c34b88cb0cce 0x206c3e34119868e 0x1b8415386890d42)) (q (w 0x8ac06f41458c82 0x199c302859f0da2 0x189c08c81450342 0x11444fc84d10942) (w 0x16d442788ab1092 0x17206fc4790b02 0x137406984ab0e0a 0x65c228884b13b6))) (q (q (w 0x11e42da884913c2 0x135a02ec6e10b02 0xe9429b84111b42 0xf1408a83fd00ba) (w 0x27842288adf01be 0x16042da8849109a 0xee4250821b1206 0x258c31386e509a2)) (q (w 0x7444b384790016 0x1763f9895911ce 0x238c1b089cf0019 0x1cb431d873e81a7) (w 0x276c2988b3d110a 0x38c7228a8710ca 0x171c40482f503f6 0x34c40986c90da2)))) (q (q (q (w 0x31cc4818b8f06c2 0x257c277895d074e 0x4c447381d100ba 0x256c4ac862708f2) (w 0x25840838a330fe6 0x259c00589630be2 0x2a43c0890280bb 0x1ad40fa82cf1be6)) (q (w 0x3d042ec88cb03f6 0x209c40188631b5a 0x18f44ac8465086e 0x744b580951e3e) (w 0xe9c25282e300a6 0x239c4af84a10c4e 0x143c27a844f12ba 0x258c02e85a50a02))) (q (q (w 0x2dda00ec9670016 0x200c1aa8c7b0a62 0x11e443a8ca51286 0x13e44b0895b16ba) (w 0x18a4250874709ea 0x12dc00589631262 0x3c44b0405d970e 0x48204ac96309ea)) (q (w 0x200c6d640a98a82 0x38c5f484371916 0x7bc29c8353073e 0x1d4c090854f1206) (w 0x257c25280a912c2 0xe9c43a8943012a 0x2564b189310c52 0x1bdc65e85810f25)))))) (q (q (q (q (q (w 0x150427c895f094a 0x2544ad850b12c2 0x2e1c02e896b0c7a 0x2c4b18967003a) (w 0x1504090817a80bb 0x258c019896b094a 0x259c00e82a90016 0x2a6a04ac05d11ce)) (q (w 0x2545d640a9803a 0x2ecc02ec05d11ce 0x27e41ba8ce6812b 0x20040e089db13ca) (w 0x1ac76c8ae11006 0x1bdc4f485450a6a 0x133c08d828881a7 0x14c42a483a11206))) (q (q (w 0x1bdc2fb89e901a6 0x11e431486e10b02 0x258c31e893100d6 0x199c52c860881a7) (w 0x2c4b1863d1b0a 0x21c4b580d30d9e 0x25447384ef12be 0x24c4314896108f2)) (q (w 0x2c4b18967003a 0x1744ae850512b6 0xcdc3e3401d8152 0xd54685896a80bb) (w 0x72c1af4087864e 0x208402b802e812b 0x160425280a501e6 0x1ab457c402f8dee)))) (q (q (q (w 0x25845e6801c80af 0x12942c0845e814b 0x2e643fb8d388153 0x209c2c28d0f00be) (w 0x152c25e845f1d02 0x2a437b83a70c5e 0x13f4435405f8a82 0x37e25280d392be)) (q (w 0x34c37085810299 0x17c410846913f2 0x25640fe80df097a 0x17c437b8b2b0ea2) (w 0x1504317801d0d0a 0x258c4ae83a7014a 0x2e14237405f8016 0x17c00e86e50f1e))) (q (q (w 0x2a41fc838280bf 0x150427e895f0262 0x2caa054c50912ba 0x2a44ac80d38ea2) (w 0x258c052801d11ce 0x2a602f89310016 0x131a069c0d30039 0xc5444d85b113da)) (q (w 0x1bdc2c086e10c12 0x22c442888a913f2 0x76441c800c81bf 0x246c644803705a6) (w 0x2efc2338c6d1196 0x352429d8859105a 0x20f42628525168e 0x13bc4ae8541074e))))) (q (q (q (q (w 0x28dc42880df12be 0x7440a188af1162 0x37e34282ff1286 0x38c3bd8a81150d) (w 0x1b442cf82f50d3a 0x34115881307d2 0xc9c60089cf14ce 0x25742a083a70e26)) (q (w 0x1bdc0e8870909de 0x1b9417f89430de6 0x2a4069895901be 0x2c4b1805f1262) (w 0x37e2f8801d014a 0x1fc4128867b11c9 0x160446489030236 0x250c06f895f0a2a))) (q (q (w 0x169400e86f705fe 0x24c41f9800b0e12 0x294054814300be 0x240a02fc0d312b2) (w 0x17c19e40a99192 0x22c4670894681a7 0x208454489e113f2 0x1bdc2a084a5097a)) (q (w 0x1d0206fc6e10b02 0xebc71581250252 0xe0c06f81d1143a 0x25744738541094a) (w 0x25644ad85050a22 0x17c4370858104f2 0x1a1402f800b12c6 0x2e06980a5003a)))) (q (q (q (w 0x1b940058b9112d5 0x27d44b5400b803a 0x42417c401d8066 0x46c68f405f85c2) (w 0x83c50840a59286 0x37e3138ef881a7 0x21c2078cbd51979 0x38e2083c63d074e)) (q (w 0xbd44a1411590a2 0x49637b87aa8233 0x15045bb832710bd 0x4c60e68b7c8253) (w 0x18f465e87f50241 0x3d041938c208243 0xe9c4ed8107086e 0x189c09041078c4e))) (q (q (w 0x260446c4121874e 0x53613c896c828b 0x65e0ed87510fcd 0x25920fbc7bf0765) (w 0x18446ae41f98016 0x27e41eb41fd8b92 0x1f8a101c6df13c2 0x2eac50188a908ea)) (q (w 0x1b7c334863d0c22 0x17ea117c6f70b92 0x8bc2a285a7108a 0x172436f8edd0ed2) (w 0x8be31e86f70c22 0x150425284d91479 0x19a411742338dee 0x12942a084bc845f))))))))) (q (q (q (q (q (q (q (q (w 0xcc5e1896a846f 0x9561a98942849b 0x306a12fcb171db9 0x9a61a982df06ee) (w 0x32f2138c611195d 0x34ba117c22f13f6 0x66461342738d6e 0x2abc1cc41998a82)) (q (w 0x20340bf4289873a 0x46e08d894282ff 0x254a14fc5350955 0x4344a142a98afe) (w 0x49636f8124821b 0x2af2157c2e11285 0x1a5216bcedd13f6 0x64a16cc671197e))) (q (q (w 0x28241658b070352 0x281423984048327 0x20ac4598b4e8353 0xb2c3d181828597) (w 0x8244a141838a9e 0xb2e4ef89428413 0x250a170c2f31285 0xd144a142e385ee)) (q (w 0xbd61a8894285e7 0x250a17bc2f91285 0x45c4a142f985f6 0x4060808942822f) (w 0x250a084c1091285 0x4744a141118222 0x8361068942823b 0x250a16fc2df1285)))) (q (q (q (w 0xd344a142fb8696 0x83e10789428687 0x250a10ac2151285 0xd844a14217842e) (w 0xd1e5558942868b 0x250a1a5c35d1285 0x307c4a1434d98be 0xd4e3cc894286a3)) (q (w 0x250a1aac8891285 0x2eec4a1435795de 0xd86404894286bb 0x250a1bbca771285) (w 0x2fa44a143a59912 0xebe5e389428757 0x250a1d9cb771285 0x32dc4a143b990b6))) (q (q (w 0xf5e6638942877f 0x250a1eecd331285 0x2b244a143e19816 0x102e6e58942880f) (w 0x250a21bcdbb1285 0x37e44a1444194e2 0x4d609a894288af 0x250a22fc9f71285)) (q (w 0x38144a144639c1e 0x12ae705894288cb 0x250a25eca731285 0x397c4a140098012) (w 0x131e55d89428987 0x250a26cce731285 0x3c6c4a144dd9d9e 0x139e47f894289c7))))) (q (q (q (q (w 0x250a172c2e51691 0x29f44a145259eaa 0x14e661289428a6f 0x250a29dc78b1285) (w 0x145c4a145579eae 0x136e26d89428a2f 0x250a2aec7eb1285 0x15344a143f587ea)) (q (w 0x171e34d89428a9b 0x250a2f3ca671285 0x86c4a145f78c02 0x17ee3eb89428437) (w 0x250a204c4091285 0x238c4a14601950a 0x103e20789428c1f 0x250a314cd4d1285))) (q (q (w 0x11844a141a7834e 0xa3e147894288c3 0x250a31ac79f1285 0x29a44a146478e36) (w 0x1a2643d89428cc3 0x250a347cd7f1285 0x8f44a146999ea6 0x1a6e3cb8942847b)) (q (w 0x250a34ece551285 0x1b5c4a1469f8e8a 0x1a9e51389428d43 0x250a1c4c3891285) (w 0x10c44a1437986f2 0x1b5e50889428863 0x250a02fc05f1285 0x26ec4a142138426)))) (q (q (q (w 0x1c164e289428dcb 0x250a22ac4551285 0x20a44a140d381a6 0x21e04389428e1b) (w 0x250a388c75f1285 0x4a44a140df81be 0x41e08389428253 0x2652134c2691285)) (q (w 0x80238dc9990016 0x28a43128259075a 0x1ad44ec889913b6 0x1cf4338866f0e76) (w 0x2682100c89713f2 0x163452242598a9e 0xf9420143ad8b2a 0x153c2df4445888a))) (q (q (w 0xfbc53f8c6e8b1b 0x1ca4395863b0a62 0x174e36c85d28b7f 0x1cd616f82fb05ed) (w 0x17aa010c0211391 0x1ab4778473f86ee 0x176195805c8d5b 0x9c2195c6b71191)) (q (w 0x258c4b3896b01e2 0x1b3452482f681e3 0x30cc49e878d0866 0x9c635e874b14c2) (w 0x1344219c0030941 0x2574275895e8e83 0x1d063a0896a8e8b 0x10023afc03312d5)))))) (q (q (q (q (q (w 0x24cc48a44018db2 0x1e2e17587ca8ef7 0xa223c6c1bd19d9 0xd6460247938e96) (w 0xfda144c74b0512 0x11cc4fc8c6919ee 0x217415382ad08d6 0xe9c1f783ed13ba)) (q (w 0x19a430a86df0b92 0x186c31e872e854f 0xfde2a0867887db 0x3cda239cd6d1e1d) (w 0xfdc117467990c6 0x43408c472f8a82 0x7941474797868a 0x240c19f896a851f))) (q (q (w 0x42425889c88f33 0x118429b80d30d36 0x239c1db8f07016a 0x25a4283806d0a0e) (w 0x42417140d38a0a 0x1c8c23683568213 0x11b66fe82f8876f 0x12c62c086691c51)) (q (w 0x27844338bb509a9 0x14de2bf866b07a2 0x27e44f085811471 0x1c8e2c081788cd7) (w 0x32b201dc03b0ed9 0x1bf41ea479f8b12 0x10e02180e687ab 0x582073c4790635)))) (q (q (q (w 0x1ab218dc06f0276 0x19a436f82d9136a 0x22ac44b89f910ce 0xa0435646fd913e) (w 0x8fa140c6df197e 0x2b5417b45918b22 0x9a6381826885ef 0x150c0e68479150d)) (q (w 0x1564601823e8d5b 0xe5a2acc5310ac6 0xb94476425384a6 0x102445640ed81da) (w 0xb964bf86371262 0xabc2b1c6bd0231 0x1e8e10682f88e07 0x7960f285391535))) (q (q (w 0x13a42f183e90b9d 0x10e42b784b31252 0x19e441344398ae2 0x14e66db83a70c2a) (w 0x197a2b8c5891839 0x18541f7465f8df2 0xff4008803a87df 0x2da434d4011880a)) (q (w 0x34644ae403b93e2 0x285c50a8916880b 0x1a6e590895c8cf3 0x288a37ccb2512d5) (w 0x72c2db47b18396 0x27944ea47bf88fe 0x8644af47c59452 0x15ba3e7c96112ba))))) (q (q (q (q (w 0x34aa2b7c413082e 0x924498427384e6 0x1f5e68a839c8fab 0x257c3f1c4f712c1) (w 0x1fae3a583ae8fcf 0x4623f8c25505f1 0xb041cf47f38da2 0x4343f842c18eaa)) (q (w 0x40415782e28fe3 0x202631b895a8feb 0xabc61383270231 0x13c400684050202) (w 0x204e49888090e12 0x11ec18c81cb00ad 0x13c44658a171206 0xd4403d87f1064e))) (q (q (w 0x20244ad8813004a 0x1ac474040259262 0x256c4b18b5d0986 0x1d743698c7880af) (w 0x214408682cb0b5e 0x254418c88a11206 0x240a03dc47b0db6 0x1b6c03d831904aa)) (q (w 0x11ec02b8bdf12ca 0x256c202895d1196 0x13c403780490096 0x24c440480250276) (w 0x246a012c0590e12 0x13ec01240578332 0x84a012c7e712be 0x13ec4af407b85ea)))) (q (q (q (w 0xdc234823e8427 0x1b6e0068995130e 0x12fc35888090ddd 0x212c4268a29152a) (w 0x2264514887e9027 0x285c07180371abe 0x256c3f3810d003e 0x285c409880908be)) (q (w 0x1f9c071801f021a 0x30c1c681b288bf 0x117c4ae48138156 0x117e1098931003e) (w 0x257240ec3690ae1 0x6f44ab481f89e2 0x20a648789271366 0x259a0a2c9cd0289))) (q (q (w 0x320a415c95b08f2 0x66448f483983be 0x202441c8056908b 0x94109845f103e) (w 0x9649887e712be 0xecc32685431189 0x228459e8899074e 0x249c2a1878c8427)) (q (w 0x84c4b1445f921e 0x24c436c86ef12b6 0x1f9c012896b0d7a 0xd4477d808e8427) (w 0x14ac09c88390b36 0x1b4c6328363031a 0x1e5c2e3860109c6 0x84c08681e90c1e))))))) (q (q (q (q (q (q (w 0x25ac35e895f081e 0x196c051408f804a 0x16bc298872d032a 0x214402584e90aee) (w 0x1bbc09d88a102c2 0x85c10a8145001a 0xebc3f586470da6 0x1e5c2e386010db2)) (q (w 0x1af408681e90c1e 0x15dc34d85ae8147 0x21440b0804b09d2 0x1bbc00688a10276) (w 0x1b6436982af042e 0x1af42b182f90eba 0x12e0a280a3096e 0x2144481854310fd))) (q (q (w 0x1bbc44c88a11452 0x3401b86d912b6 0x28c07181110202 0x257c012896b011e) (w 0x27bc48141958fce 0x65402586d9036e 0x25ac04780a3028a 0x12e4af87e7004a)) (q (w 0x77c2168bd30d51 0x3414382879d072e 0x1d2c37286510d4e 0x257c04780a30096) (w 0x25ac35e87e70b4a 0x1a9a025c4b7004a 0x1cdc36d408f8e96 0x10e437489670d2e)))) (q (q (q (w 0xb84394813b0c76 0x40416f831f001a 0xa8c63f80e30222 0xebc298856f0b42) (w 0x92c1f0835d073e 0x28a425b86bd0b4a 0x1bbc44f88ab1132 0x28e36c81f1011e)) (q (w 0x65648f878d120d 0x11e4489878d1255 0x31c2d74213832a 0x1bbc45088510426) (w 0x12c36c81f1011e 0xc7e3f3802512d6 0x1c0a1b1c1f11025 0x85c34e43af8202))) (q (q (w 0xa42168526842f 0xc7c09c80ab06c6 0x1bc25b85a50a62 0x1af410b800d0636) (w 0x28c0f8808f075e 0x1f9c012896b0096 0x178c396402992be 0xb7c191832105c2)) (q (w 0x31fc0d584df09ca 0x30c0558363071a 0x1af410b800d0276 0x6ae0f8808f075e) (w 0xa40d5869b063d 0x1f9c25b85a50146 0x12c4af802512d6 0xdf405682be8053))))) (q (q (q (q (w 0x7c4003806f0186 0x1be51d8256800f 0xd4403d869d0056 0x31fc1ca8007001a) (w 0x1f9c2d28029081e 0x7c404783af0d7a 0xa6012896b0096 0x1ec015806f0729)) (q (w 0xb7c0068c7f06a2 0x4343cb85c70636 0x257c02581f10052 0x944b583af0d7a) (w 0xae40f895e8053 0x211c62e817f1851 0x24c401584fb0052 0x257c012896b09e2))) (q (q (w 0x1ac425f895c804b 0x1bbc20488a48053 0x21345148a950052 0xae0a285b71096) (w 0x15d405e803b1149 0x28a4015802905ea 0xa60a285b71096 0x92015c20d151d)) (q (w 0x130c22f404b951e 0xc9c732819512ba 0x1bbc4508851184e 0x83c36c806f942e) (w 0x13ec168804b0412 0x944af85a50012 0x1ddc124404b8fce 0x257c27d82d10096)))) (q (q (q (w 0x2ac40b0404b804a 0xac025810d03d2 0x2342015c95f004a 0x15d444c847b078e) (w 0x1772025c62b1c12 0x28e2c48d771546 0x264c487800d124e 0x247c051800c815b)) (q (w 0x2b4025897f03d6 0xebc27d868506fe 0x69c3a582d1156e 0x1b642d280090bee) (w 0x25ac04781f1036e 0x145a051c20d03f6 0xb7c36a40ad82b6 0x90417082950d9a))) (q (q (w 0xe5c05685310146 0x25ac35e874b011e 0xb443f3895f0056 0x16241cd402b804a) (w 0xc6446340a3810e 0x28c44a891f11fa 0x1772051c6d90dee 0x82418e806f07e2)) (q (w 0x1d7417c87f3072a 0x169400484fb05a2 0x56e08083b9026a 0xbd403780871129) (w 0x2427d82d102b6 0x4041dc815f0b4a 0x3415782cb0db2 0x94015808100ea)))))) (q (q (q (q (q (w 0x21e4b587e712be 0x1ba0bfc10d09b5 0xee40ad82f5114e 0x57c00484fb05a2) (w 0x5fc36c896b0b4a 0x1f9c043800d0202 0xac040807512be 0x72c2ab4087804a)) (q (w 0x1a4c48341a7921e 0x22b40d384c30357 0xee40ad82f500de 0x5fc36c800d0202) (w 0x169400484fb05a2 0x57c042808100ea 0x56e422897e80df 0x177402b85711241))) (q (q (w 0xe5410483f106d2 0x1fc40b5875d0fe6 0x40409a83b904aa 0x21c037800d0ede) (w 0x2427d82d112d6 0x21404080750b4a 0x1f9c012802b02be 0xac0af808f12be)) (q (w 0x1d2c056808e8057 0x248440e839480af 0x9540f4817f05ca 0x15c4b586790a82) (w 0xb4427d802b0a62 0x1694012800912be 0x10dc232402b8fce 0x19e4086825503d2)))) (q (q (q (w 0x15e29885a50eae 0x39a2037c10d0a75 0x1af43d1800d0276 0x150c4834087875e) (w 0xd1c73240ad92fe 0x1bc34d413580ea 0x169400480570a62 0x7a434d40578dda)) (q (w 0x15e2d2800900ae 0x24037c0e30051 0x22942ba416b8b4a 0x51436c816b0816) (w 0x1af402b81b703e2 0x1dbc0b5417f89f6 0xf1c5d1416b821a 0x65410988290b5e))) (q (q (w 0x7ec44c88a110a2 0xb7c45282e10dde 0xb3c1ca800713e2 0x169400486bd02d6) (w 0xebc088800d021a 0xb3c06140078db2 0x4d635e81348187 0x5ae4cb8c2b049d)) (q (w 0x1442cf81ab10fe 0x15dc0b981b30d06 0x28a442888ab0b5e 0x8ec44c88a1113e) (w 0x229417080290dde 0x293c15c89f105be 0x51409a82a3071a 0x1b64003877f0186))))) (q (q (q (q (w 0x43400680370276 0x5fc04380e30222 0x2435e83af09f6 0x249a003c0570b4a) (w 0x1b640b584c30332 0x1fcc11d812e8053 0x15d43b7810d0fe2 0xb3c02b86e90db2)) (q (w 0x293c179877f0572 0x1bb42d280070eae 0x1b643ba802880a3 0x1dfc452815b00a2) (w 0xb3c17989f1028a 0x1d5c02b82a3149e 0x24003896b0dda 0x7c405140298b4a))) (q (q (w 0x1dfc1cf81b703d2 0x1464528c27064e 0x102c0db81f100dd 0x1be2d28009073e) (w 0xbd401d80bd184d 0xa4028806f064e 0x1bb42d2875700ae 0xac27d800712d6)) (q (w 0x1e3f3895f004a 0x257c00384fd12d1 0xe6416f8b70800f 0x1fc41658025873e) (w 0x219c6b6402983d2 0x279c35a88490a46 0x15f465d80e88057 0x144c09b807680a3)))) (q (q (q (w 0x307202bc4d1001a 0x5744b0806f8b02 0xabc4b480570a0e 0xda410a807b000e) (w 0x399410481df072a 0x18a4001896b05f2 0x1c0ef8b3100ae 0x24350405785f2)) (q (w 0x144a03bc00709a2 0xb7c68a87570006 0xde408c8e650732 0x13440ef8057042a) (w 0x1fa403b82f9000e 0x1d5a02bc45503be 0x141c1d58d150942 0x77c1cc800709a2))) (q (q (w 0xc1d5879a810f 0x39941cc80870a26 0x15c03d82171412 0x1dc00384d103be) (w 0x1b3408c405792d2 0x265c33c84e680ef 0x1b742f689911326 0x63429584e280f7)) (q (w 0x276c34084ce810f 0x24fc27388990a62 0x21446e440a38dba 0x228428388cf123e) (w 0x1b743b786ef1ac2 0x30e319800112ba 0x1c074c00312b9 0x26440898a0e825f)))))))) (q (q (q (q (q (q (w 0x25a209ac0070e36 0x4bc09a815b8a12 0x4d64b580070ebe 0x4bc09a82b7137d) (w 0x4be003896b0ebe 0x44c09ac1f912d1 0x15242584173800e 0x144448f8907037a)) (q (w 0x25a400386e103f2 0x4bc4b3896102e6 0x1b4c051896282e7 0x1ec0048629145a) (w 0x1c240b982f903f6 0x1ee003812f12ce 0x7c44b085810185 0x46449882df0cfe))) (q (q (w 0x1d5c4b3807b0816 0x4bc38481730dda 0x5c203dc2f9000e 0x7a43d185fb149e) (w 0x28e08c82df08aa 0x7a417c8c65010d 0x5d421d8464810f 0x14442848773082a)) (q (w 0xb7c0518087042e 0x1fcc3ab811908aa 0xa603d802903d2 0xa4019821b12b9) (w 0x1f3a014c00700f6 0x1c4b485a509a2 0xa403dc5030a1e 0x293c15783248053)))) (q (q (q (w 0x24e45048e65001a 0xbe403b82090f46 0x28e54d80878052 0x18f43ef8db91351) (w 0x20bc4b1896713b6 0x1c6a061cacf13a6 0x265c50689910226 0x20ec4c1412f8dda)) (q (w 0x258c06185811352 0x85c1a881610246 0x19fc3a3896b03f6 0x24c4005818705be) (w 0x1444284812f010e 0xa402b81df0232 0x30e00382f90146 0x260c46a82b11009))) (q (q (w 0x1dca0b8c9ab1352 0x5ea0b9c37904f6 0x15040b989631d06 0x1640228171028a) (w 0x3409b833b02c2 0x61c284812f0186 0x2c3a3896b0a22 0xabc33f80a300ae)) (q (w 0x21c498811905be 0x1c268802903be 0x15a014c2f90fe6 0x25a2043c0290fa6) (w 0x256c4b2862300de 0xdf45658f250a32 0xb7c68a839506d2 0x144c00486291262))))) (q (q (q (q (w 0x25ac3f9875d09a2 0x1c0438029011e 0x4643a8802480df 0x9601482f900de) (w 0x454483406f82ae 0x15244cf88a111fa 0x1c240ae85730dde 0x8b46148178810f)) (q (w 0x2cdc4f5836905ce 0xe3c13f86f71b36 0x854006825707d6 0x248c4b48087042e) (w 0x144c00489311e4a 0x6dc268837f00de 0x940f881df03d2 0x345415780070dc2))) (q (q (w 0x1be01482f905be 0xc286804b12fd 0x14c44b484d10ab6 0x1d7c3a5872b1866) (w 0x7ec03b806f12d6 0x7c40db802905f2 0x46400386e1004a 0x366a025c02502be)) (q (w 0x258437b89230cf2 0xe5c1b4848d12d6 0x142416f8acf1a2a 0x12c00581190ea2) (w 0x940db81e903be 0x96014800709a2 0x112400082031101 0x99c14588490626)))) (q (q (q (w 0x344c38b877d12d2 0x6dc6488e251c56 0x1d8a025c541094a 0xb9c02087c101ee) (w 0x344133828b0626 0x38ac38b877d143a 0x129464887851c4a 0xb2c3b7406f8a82)) (q (w 0x21e68a82d505be 0x6c0be80410f0d 0x1c4c4e98b9b01a2 0x279456c801d046e) (w 0x1cec45c88bb1452 0x1bc043839506d2 0x50c1bf85410096 0x1bdc2888685000e))) (q (q (w 0x258449186e11486 0xa4012851100ae 0x128200dc00709a2 0x9400d896b0a0e) (w 0x46200dc00709a2 0x7cc3aa867f05be 0x6e17c80290036 0x249448681bb11a9)) (q (w 0x2bdc3fd40258ede 0x234450b86f70b02 0x18cc2ba40299212 0x1bac23f81cb12d2) (w 0x25ac2a4800709a2 0x24c448188cb0d7a 0x1c01480090a12 0x1af44b58255064e)))))) (q (q (q (q (q (w 0x18cc000402992c2 0x15e03d89608097 0x1bdc2c08f490f95 0xc9c003802900ae) (w 0x6c03d86bd12d6 0x1bdc57a8d908053 0x258426885411246 0x21e60e896880df)) (q (w 0x2ecc4ae85070316 0xd741b486bd12d6 0x1a141f0892303e2 0x2572051c00709a2) (w 0x1bc4b080a30012 0x7c41f0835d06d2 0x25ac19380070052 0xa603d801b0d7a))) (q (q (w 0x256c043863712d1 0x24c44ae85090a0e 0x25841b489231202 0xf841ae83cd12ce) (w 0x25ac00384d11392 0xa403d801b0d7a 0xda4037408783e2 0xc9c4b382d5073a)) (q (w 0x1ec00d86bd12d6 0x1c04381f10052 0x28243eb406f87c2 0xe244b3408792ce) (w 0xbd404340a39412 0x77c014801b05e6 0xc9c1c787168053 0x1c35e896b04aa)))) (q (q (q (w 0x1bc014802512c2 0x9600d825500f6 0x15c48182dd1235 0x1af44b58255064e) (w 0x1f644ca40298036 0x135c33383c50be6 0x22a44f0866b116e 0x285c0918c270e26)) (q (w 0xc9c2688009110e 0x1ec17982f504aa 0x1bb42c086f70052 0x1c00d86bd12d6) (w 0x232c233802080af 0x21440e58e6f076a 0x256c4b1890312ca 0x18dc310862d1162))) (q (q (w 0xc9c38b8c270e26 0x24c41c786f704aa 0x954376875700ae 0x9403d86bd12d6) (w 0x8600380290036 0x30ac38d8ebd12fd 0x1f2c23c895a80af 0x14440c380570146)) (q (w 0x1bdc1c982f5064e 0x1d4400580070b02 0x1af44b58931004a 0xa401089690a12) (w 0x83412440578036 0x1be0998159001a 0x343e584ab029d 0x5846eb8081028a))))) (q (q (q (w 0x2449c851100de 0x844b4875100ae 0x1c26886f70b02 0x1af44b58255064e) (w 0x941c9839100f6 0x1ec4b080290036 0x25a200dca5d0013 0x2010c3f302f6)) (q (w 0x24c400380210c42 0x96004801f12ba 0x6c010825b00a5 0x9438685f1000e) (w 0x9629e893e8043 0x1132014c84b0f7d 0x3aac43389f9050e 0xcc4410858b0c86))) (q (q (w 0x186c1f68b5b0682 0x1e5412683cb037e 0x28f448689830a9e 0x1d7c25286e30dee) (w 0x1ec004810d01c6 0x15e003801b0042 0x1d7c037ca1716a1 0xe241a68a08810f)) (q (w 0x271c2c989251436 0x26ac126882113c2 0x4340718087121a 0x6c2528009003e) (w 0x15c0bd83cb00f6 0xa3800e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,139102516093015),(2,7464404635824395861757095815282751),(3,106113140441140),(4,106113140949044),(5,2040039),(7,1157564208629350464),(8,1012734087889932559898323886098),(10,4612231011162072358982),(12,1153027618821628061),(13,106113140424756),(14,1531277205459083284),(15,117108257234996),(16,905329638242050100),(18,4612231018861069901853),(20,15348200029416728010769),(21,32245773837626486727022024317877905789417280618528),(22,116561655931021),(23,37783101264014818383667225),(25,16979255381),(26,59243416400319521383055493),(29,8523427192482896879668),(30,16711852118),(31,7261830582517546880698291272876055),(33,2619698892536864374823),(37,544997683157966889),(38,72544035579977141976752192),(39,113260906135695),(40,63140865380786217730234581425758191620),(41,761165517469425716),(43,869278848306176052),(46,1842040971433844782),(47,959370085729984564),(49,99135754491495030840303621),(50,8486204919017993150497),(54,10201538613),(55,524933729376089122520745689108),(59,138001326964788),(61,123708011388980),(63,62871559003799854209179781),(67,64078824260623341955104788),(71,1139543209829204020),(72,1481734860644581396),(73,9445746381770133381279),(74,4612122919271846354961),(80,702640713217089569),(81,9445854468159646261300),(82,959372834509135924),(84,5755947168027521040449),(86,7822320292946741272648),(90,12885893145),(92,549707643026093256057979797638),(93,131402243891334),(94,1080990367828877417),(95,1022660578126969299812276125746),(96,139100905013276),(98,77378373619193386508279909),(99,10603995231),(103,15237519568823500128294),(105,15369674953),(107,16711360608),(111,1032498816446948111641043607604),(115,111225640025578960065405001),(116,139096341798996),(118,954848893110493205),(120,9298240002411421466692),(122,136894969708568),(126,29319919527919614054105110),(128,84122639949876),(129,117108257235078),(130,2271904729128305565936462770585606),(131,126035128889805807785943092),(132,959364588171845684),(134,86321931657268),(136,84122639835188),(137,508963389251969097),(139,86321663090740),(140,103366039601204),(141,117108525670452),(142,117107988668468),(144,4612194980716792684617),(146,4612149942521495560223),(148,1032479775533247790653549084724),(149,983027758704023976658424029188),(150,37480131907821365579317276),(152,29319587432472646057697300),(154,983142),(162,1080973871396167761),(164,1711436585126035516),(165,2393581851056341321034930111848468),(166,1121506265894813760),(168,272378244514577835265767391305),(170,1843241),(173,14295441528),(179,14295441480),(181,7464521014883728214300663646593072),(182,968376734893375635),(189,16711360584),(192,85768416796697),(193,37782068079683264107937804),(194,435803256654214220941869826184),(199,9298280544712867446976),(201,544756488549490769625015885969),(203,1121528811319713949),(204,4612231011163414634527),(206,9150287705672744869909),(207,633901773564598946090261651632),(208,279807698175895012607363776544),(212,7708127775836839348035373819830280),(215,67103463518287554891948182),(216,131954818097257),(223,508963389050642505),(227,8264843959344669401113),(234,874017103607259134218628964361),(240,125909249695949),(242,1139534413736173620),(251,30226466282644251840389124),(252,2039910),(254,309519165776233375327597371445),(255,12986944719391476154397),(256,4203855186197017296600821944997805938249736223),(257,124826203034163481707995218),(258,7221260807318735326679160785797124),(260,95119098552372),(262,92919806599220),(263,125905424130100),(268,123703179010133),(269,139102516387892),(270,1139543212245393585),(272,1139543211641413806),(273,9335137974922853712048),(274,7261830583424462606339795325353990),(279,309519165776233378077987225672),(280,126456656355462),(281,37783101291041913840508953),(282,141574580437472461531079393268393857777689),(283,12544348973408069525572),(284,59488916131985557472325847239551680518),(286,1031427678694064180),(287,102762089251001896586608646),(293,9445872497404247769248),(295,111225344864159682557190192),(297,9445602263833278521502),(298,106115556941876),(300,37783396443444093468778516),(301,126459139006569),(303,37783101291041914310328400),(304,37480722248663321169764398),(305,15385147564608570802221),(306,37480832969667857997201445),(308,9334921798840124416052),(310,1842018978516606982),(312,76473450452709699157786676),(313,292187098310480886426362970132),(315,1085494519158989007),(316,136902150586440),(320,115465624137407002751410223),(324,1139543209829204127),(326,126455716831366),(327,1085491218207727668),(328,129660873245405478073344021),(329,513186687580872880632311902328255880437780),(333,549711874229559411913618800788),(334,39881505377466680951602715807198593159),(335,37783285731457754636795936),(339,279807093676109726595594854462),(340,12986944724889437282336),(341,17181909094),(343,12013690932),(345,34155954825245762471010321),(352,8892344059559652221088),(353,72845455265533977341075592),(363,37783101291041914310008861),(364,945897415690972116777551134767),(367,12550823988),(368,103366039732276),(369,97867541938228),(371,32945590051500394952376348),(372,125909249589285),(376,716156463525970052),(377,106115557187636),(378,106115557072948),(379,841856052795360005665344487476),(380,103365100077108),(381,103916399468596),(394,14093875487145215057967),(395,945863570158753355306021691479),(396,309521584181288440345229762577),(404,279807698323500492044639010848),(405,4612122919273859915805),(406,1819487788119474205),(409,9445602263833009979551),(413,716156463324733575),(414,16710811720),(417,139100906020916),(418,139100905775156),(419,869289847180820532),(420,544992185599828041),(421,103915527053364),(423,725165861937610782),(424,103363288014900),(425,1153060604707446836),(426,97868145918004),(427,139100905914420),(428,1139516821416157343),(431,4612122919271846379549),(432,124807187562548),(434,37783285731455555479003161),(442,7748189989271539518900845339451422),(443,124805576818740),(445,37783433305411991298613273),(448,13245325257006199382081),(449,4612122915425703477313),(450,487303126885849985666127102890798314111020),(451,111225344864155832655675433),(466,968361341596360756),(470,427883750270271519),(472,63144901610016973332370042797693640708),(473,1032498816114906718314271637556),(475,626470506366892813178392518708),(478,1031448573777313925),(479,4624934147632914851794180778467380),(480,13208364209366677250121),(481,564564738657337360201624387716),(483,126034354072506568654004260),(490,63472928966059913287019987789740040198),(491,1139542110049198132),(492,6653437518339196800118881595760708),(493,981902929958609095),(494,959364588843016244),(496,1153027618150424628),(498,1720443785253085255),(499,954846692007116853),(502,37783101291044113199308873),(503,13134568225872584286281),(506,783716505653289012),(507,37783101291044113534853193),(512,14093861977996673802271),(514,138552692973661),(515,66498779337639290651852852),(518,28413151353713248545480726),(520,224306412503116),(526,15385052987366054699085),(527,37480131907821365780660252),(528,114860939934234693262360653),(532,37783101318059662709833774),(533,524947030216791854562606645380),(535,2031735),(536,9335174003719872446516),(537,139102583201879),(542,1720437186572705854),(544,9445872513898734166068),(546,945885326543469940777463390216),(547,31133049971391631775154196),(549,85767611654165),(551,16710893640),(552,1860048774350102601),(555,9335178524913699397684),(556,99136086636478846428848196),(557,267426484357436314166170918985),(560,125908376657972),(561,959364588171894836),(566,76171182140342291471171636),(567,16711852056),(569,33618529660800966498120199307344212246000634003529),(571,12986944723789791100945),(574,15053106167432971141196),(576,6815166954715201037145109479039009),(577,309518863286488021993932832784),(582,16980279383),(584,1135012671898640540),(585,72845344589573134576918664),(587,139103322218702),(590,945823066051981443245023961132),(591,1080987069898621072),(592,16980295892),(596,6896289166698645400124815182970884),(606,1153060607525888052),(608,702645111263600673),(611,117107988676660),(614,1080947480969355317),(619,1540282755446259734),(620,135802303840308),(622,309521584181274929547153317940),(624,12544222866021097381908),(627,366468035024979071254777266228),(652,9076883578784056729766),(658,5608481308422950846488),(660,5903674260050381176964),(662,9445746381771072979101),(663,1139531116677685405),(667,1022574139930835330278294741071),(668,31133566511757490439618580),(670,113945870729697660785958941),(677,37783433323421443952320585),(678,9113723013288842002484),(680,886415545135241752930681544777),(682,1540287703517159497),(684,841875699574179387647795036166),(685,1139533865389334624),(686,1139547609687924788),(687,279805582297442755326731616278),(689,1139516820543406132),(690,139103321989277),(691,29017724957496355706208286),(692,7261914762440218286556985017573444),(693,28715308972093318854197292),(694,1135030266232471759),(696,4612231011163414446111),(698,36574359943371621724192800),(705,12986944727638753157151),(707,12986944720490987782175),(710,37783396443444093938540564),(712,983027153281842940166491512838),(715,12986944728737324965905),(716,309521583664748079433293996057),(718,14094852772111974023247),(719,130857387475110),(721,1612350795918647366),(729,9335137994716412084388),(732,74357239909522245437104278),(733,1108012517093875847),(735,348491185633475582354536884048426124419097),(738,279804977834492412866719129629),(739,1139500876215558196),(741,31133566511758590756855830),(745,563016481257619550),(746,77380144655278989489971345),(749,13135149190774271000612),(750,1035953272043544681),(751,9335174030111373131952),(752,106389641527147773230243913),(754,12986944723789791436832),(755,103364630306868),(766,945894393228826604668931784774),(769,7748358370275519288229152630349873),(772,1720443784515035223),(774,1121522208880844897),(775,139098758209588),(780,29319919527918515213860884),(794,8855504620655411175476),(796,126457259958377),(805,63140865378312755503447191163391819820),(806,99135754568056224505733137),(807,114860497212371975625351241),(809,9150598488138068787264),(811,1711436585126076507),(814,9335178527112722612397),(815,1711436583985127484),(816,117110606028852),(818,77380550699842283129634927),(822,8117414155484079988869),(827,477898053803740949862660423772),(828,1135023664799686749),(835,206716307046487),(836,8449626716382547722292),(838,16712130662),(839,1085493419445690420),(840,7708226811039982178460666365280301),(844,86321663098932),(845,116558702321757),(847,309521584181274922949278072861),(854,279803768465896889575868178452),(855,8449626715836416032917),(857,210013029646387),(860,37782326446705681499455508),(862,139101174472756),(864,15790962431127678763058),(869,13208377720165358035017),(875,1031441425274011700),(892,208924121595996),(893,279805582112943788293202976836),(894,13909353995516412297263),(899,4464621025926817505309),(902,8449514115398290841652),(904,1085494519158644788),(906,4868332964281059952614886513688712),(907,4612122918174616682528),(908,14020088505352482988085),(911,126034354072502719557697556),(913,309521583664748075585808793629),(915,9445872513900143747292),(919,37783101291044113534861397),(920,136346421878869),(921,8191345248066774179987),(922,842263300809064500),(926,210014103650366),(927,1031432077814431796),(928,8322490455),(930,15100198996),(934,255041340828965986292243947524),(942,135802303709236),(943,8322211925),(944,216055242866692),(946,37783285731455555479281717),(947,213858904293420),(948,1720442134777831503),(949,1585329197751197713),(950,224851335888900),(952,1878051627853185044),(956,16710795288),(957,9150598488138068492316),(960,9445746381770133455005),(961,7121298999746992775313),(962,4612122915425703165972),(964,12987070831176427577376),(965,309521885637935050313848758293),(966,1585320401322631197),(967,136905708413121),(968,1153060608666992819),(969,1139543209829449888),(970,4612068869479717904404),(971,1139508572796952628),(972,138548934582325),(975,1720439935351611423),(976,3350811),(978,37782510954693660795731988),(979,3547423),(980,9445818439364976550033),(981,4501537032073648807967),(982,3252517),(984,37782510914157413711192081),(986,3252519),(988,3350823),(989,115153910974974218081640473),(990,2324523968508660645906),(992,217707194990636),(993,216060075294796),(994,15385147566806989971524),(995,224854020571180),(998,3350833),(999,117661972242528),(1000,222657145061452),(1002,96768030212136),(1005,3547445),(1006,3252537),(1008,11363937476332505939988),(1009,14429659232),(1010,46527969874944918816594907785074999304),(1014,1153054008711307421),(1015,113945760035719670531948623),(1018,90170222338100),(1019,3252551),(1022,1139543212379906212),(1023,99136381775375726545518600),(1027,7261914757906635710466344683380773),(1029,41875550212574576816406327706684489885),(1030,76473450461726246140805320),(1031,217709342736460),(1032,9076838540038265684103),(1034,135805055565988),(1035,3318097),(1036,954868682239672373),(1037,1720439936224075835),(1041,309520676343139992123599929364),(1042,1711436584052219964),(1045,131954817900625),(1046,1585320401323024457),(1048,99136086640974748803342353),(1050,3514711),(1051,139104932757705),(1052,7932969233844632977544),(1054,37782658542155949306093600),(1055,72845455346594921403482248),(1056,14020088513049668362285),(1064,3514721),(1065,99136086640974748669059080),(1066,34156139369260889183625233),(1067,257522661590296898781246423072),(1068,1585320401322631193),(1071,15385147560759206117436),(1072,3449189),(1073,3481957),(1075,3383655),(1076,31133566520768538924982345),(1077,10201079849),(1078,3481959),(1081,33853944789819433645621292),(1084,1783478785128718412),(1093,1008889885857685557),(1094,56494725369673081465992047972109565956),(1097,131956697145449),(1102,139101174472878),(1107,125357748330601),(1109,3481969),(1114,58337201659966613343051918),(1115,12618117933655130808342),(1120,1540278906819698713),(1124,4612235510914549817373),(1133,963883583378350217),(1143,126458199482487),(1164,8377363110718388754013192211447848),(1175,12544240880419607224340),(1178,37783027504061769973243965),(1179,14093875487145013731375),(1181,1540295949854367766),(1182,9335137994714801250492),(1183,1693419988264558693),(1184,940872212183241140661859500060),(1186,240188478467435059386320781341),(1188,9335174030110769184968),(1189,9335065932172424085664),(1190,106390084321065883868045337),(1191,14295441504),(1193,12986944728737727979552),(1194,1108016365720846471),(1213,126455515504777),(1230,37783027504065619404734508),(1233,74357461301979076927676551),(1234,14093875487145214853151),(1239,12885893173),(1242,13577312602188096593959),(1243,1031448570488528965),(1249,9335174033410109513941),(1251,12618036868861838114889),(1253,131956831363177),(1254,900799097895395409),(1256,1720443785051881534),(1259,12885336089),(1261,3416421),(1262,279807698323500494243930701892),(1264,3383639),(1265,105563317338165),(1266,3416445),(1269,37783433354953239219109920),(1270,37783433323428041827393568),(1273,1720442135448969310),(1276,3383679),(1278,87421443301508),(1279,102767402561860751554420756),(1280,37782363340203724858834988),(1283,1153060609405583580),(1284,106115691282591),(1285,108203214782563847118823494),(1289,4612122914325990383645),(1291,954848891298914397),(1292,4612235505416387600413),(1295,3137889),(1296,1724931989905735712),(1297,37782510914157413711216669),(1298,279805582297442758076450619465),(1300,3416405),(1301,12544348973407935283220),(1303,1873550777474342937),(1304,292183169190877664491053039648),(1306,1720443785052012638),(1307,3449173),(1310,4612194978517433884692),(1311,1720443785052012606),(1312,16711753852),(1315,106113677393950),(1328,9445872508951536042172),(1330,3320765255823988736044),(1338,9445872508951536099516),(1340,1139543210634780829),(1341,9445872513898264404125),(1347,29319845709414273399390228),(1348,3514709),(1350,9297843613625530097688),(1351,1085473624411111560),(1353,725163654659670032),(1355,4464580494630958309396),(1358,9335052421375286984858),(1359,1139547611097506005),(1363,8892402623948336406704),(1368,118207768879236),(1370,1085473624411127944),(1371,9445872482559699689625),(1374,1711436584387518493),(1375,208915598639164),(1377,208915598770236),(1382,86321931657350),(1383,15436013655),(1387,33854018585810625662386222),(1388,3449175),(1389,3137879),(1390,36876406926329292692013126),(1391,3449161),(1393,257520848017045989606123896840),(1394,257520848090832965900962103304),(1396,257520848017045989605989679112),(1404,37783433305410893599178784),(1405,1855551774141546556),(1407,30226466255621554296102916),(1408,1540284404713799750),(1409,12987016787981905371153),(1418,126034501659974905484714052),(1420,129757741858885),(1424,85768417288277),(1426,208915598770268),(1428,12544222866021097578525),(1430,8412616123095850721344),(1431,16711753752),(1433,131956697178221),(1434,12987016787981905764384),(1435,37783433305411993916112928),(1438,3514697),(1439,3547417),(1440,1153027619291390109),(1446,567044848352607465658708041748),(1450,10200981545),(1454,125357748035653),(1456,1085497264380436561),(1457,125905154768936),(1458,1031448572635545640),(1459,141303956250688),(1468,279804977834523939713378205728),(1469,99136086627470547662479430),(1473,16644571177),(1474,12885237785),(1480,139104933036273),(1481,139104933036225),(1483,864776896871931929),(1484,3481929),(1486,12986944728738130296861),(1487,12987070831177568067609),(1488,86867257270295),(1491,563003283292282909),(1492,29319919505397767626555414),(1494,16711360598),(1495,12618036865012607475737),(1496,37782695435645196773670965),(1497,16711360596),(1499,14020088513050473570349),(1502,12544348966810663755796),(1503,85772108210197),(1512,12581147876616525348872),(1520,106115557081245),(1526,4095641104608263618604),(1529,16711950360),(1536,138548934615101),(1540,1720439935486115902),(1542,1153027620096696465),(1548,626473226044032464684051505287),(1550,563016480854884414),(1555,563016480854868028),(1557,1080990368634101844),(1563,85770296336469),(1568,108203214782563847118823462),(1574,4612077878328240087065),(1576,9445746381770133438623),(1580,1139516821416157327),(1581,9298194926832661831741),(1585,1720443782971244575),(1588,1720442135448969278),(1589,1720442135985766462),(1591,102762421323924269040902169),(1592,99136086640987943144554504),(1593,3579051200253008257049),(1599,106115355779217),(1607,37480722248671019093557292),(1608,37783285731459404239716384),(1610,1531277205727518788),(1611,1585320401255530525),(1612,1585320401255964704),(1613,29319919527918514005606420),(1616,1909593320134131806),(1622,1720439935150284831),(1625,1711436585461653564),(1628,1711436584052031547),(1630,1711436585461653596),(1633,9445818447610508075117),(1634,33853243727977340482420752),(1638,841829755485587614731245502468),(1640,7261974183562103984810181383544864),(1643,141295566585920),(1650,115465402830529009944223776),(1652,99135754568056224505602065),(1657,106114751266832),(1660,33853944789827131569438764),(1663,1531292598890307652),(1669,4612122918172804513823),(1670,222657614962764),(1671,217709812637772),(1678,1032479775865302696979031826500),(1687,36876591425296876916408352),(1688,62870636662092569238446220),(1697,62870636590033325060661384),(1698,88859848099756237056704551),(1700,12544240884268098854917),(1706,37783101313563761341857872),(1711,25233924200),(1712,36574359983904018504687648),(1716,1693419988264558665),(1719,1720437186975481918),(1721,279807698175895011507852148768),(1722,250093207781356229803358027796),(1723,299617156656100326264434589725),(1724,1035937876733272169),(1733,129757876101284),(1740,1153027618150523025),(1741,36876591366748432358686752),(1743,61147003104704681136616215439278194764),(1747,1711436585126027349),(1750,99136086640974748669124625),(1755,12544240884268099248148),(1756,13134590746619634556964),(1758,9224480049372071608498),(1760,12544222866020157857817),(1763,36876406926330942429200416),(1772,15385021453371428806681),(1776,1139543212245663908),(1777,792726454291079303),(1779,7121289985950399856799),(1781,1585381974309847132),(1790,1135039063399170237),(1792,4058720597062372016160),(1796,1693419988264460361),(1798,1032478869355378394698168442901),(1809,1837528577726980174),(1813,37783285790007848797380640),(1814,10201079861),(1815,9335137998564367016093),(1816,1842018980395655174),(1817,1080990362527146057),(1819,14020088513049064284205),(1820,12986944728737324982289),(1825,279805884528888644087987830792),(1835,567044848352715553701045698645),(1836,14093875484396838723671),(1838,1837521980522930254),(1842,7121289985950399848601),(1847,1585320401323090000),(1870,12618036865013211799574),(1873,15385147574503101579341),(1878,1585320401457225760),(1885,1720443784716410942),(1886,37782990615084370416558153),(1887,36876406926330941489274905),(1893,111225344855152481960271920),(1897,12544348975607361216585),(1898,13577312602188096856112),(1902,1720443784716410974),(1903,13577312605488242360365),(1906,113945870734198511432958029),(1907,222105711403052),(1914,108203214755541699262930991),(1915,111225344837124888237309997),(1917,74357129229057799958372487),(1946,1720439935150301243),(1947,13134550211474074664996),(1949,10201538625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c3a8806f1355 0x38c02b817b0796 0x1ec004801f021a 0x15e003801b0ebe) (w 0xf2c10180011315 0x12943af80870b02 0x2a3a037c01d1042 0x17746bc8075041e)) (q (w 0x262c0068001017a 0x240808111000e 0x15c00d80210be2 0x434071806e810f) (w 0x8400d8009003e 0x26b2010c057000e 0x15c04380210692 0x6e003807b0036))) (q (q (w 0xb3c514802911ad 0x269c6f18543177a 0x38c01d822b121e 0x8642528009021a) (w 0x24c403a83470ebe 0x26c2010c0070096 0x24c401080bd0e1a 0x344b3804b0c4a)) (q (w 0x6c00481010222 0x33cc5b04021800e 0x72c3048e6f0c76 0x22c448186f90f0a) (w 0x28a454489f91096 0xcc00e8a171042 0x38c4b086850ebe 0x864004801f021a)))) (q (q (q (w 0x24c2010c021000e 0x844b4402980ea 0x7c4ae80070e62 0x1e00d81f90012) (w 0x1bdc2c0878b1479 0x2592004c479000e 0xc54439401b8226 0x22fc3cf870f1c6e)) (q (w 0x20d448d89e51d46 0x21a44e387ed105e 0x1504252896512ce 0x242c086f70dc2) (w 0x256c06b800b000e 0x8da004c5111206 0x28a44f287f90762 0xf4c45c84751c62))) (q (q (w 0x44c56e89f304be 0x160437b8541094a 0x2c4b28a3d01f6 0x3cd43254021800e) (w 0x1c4c71b882d062a 0x27947518849117e 0x21a441789e1106a 0x1b8437b85811602)) (q (w 0x840bd89b90796 0x1294003800b0a82 0x1d4c4b080090ea2 0x284c06b40098012) (w 0x2eb425280070012 0x243af8bac8013 0x91449840099766 0xee55a89308043))))) (q (q (q (q (w 0x1632025c2cd04f9 0x72457c405781de 0x15146aa406f8a92 0x71c47840758c86) (w 0x10cc4af407b8982 0x240c3cc8794810f 0x28e079896b094a 0xc0c00cc0191261)) (q (w 0x318a061c7531236 0x49c74e8835117e 0x25941b480a30186 0x25744b584a50016) (w 0x1404473895f0942 0x169428784f5089e 0x1f3c281806c8147 0x28e2d280a312d2))) (q (q (w 0xfcc2d281430a39 0x34625483ee8187 0x1d7a06bc3830ebd 0x28643af41158f0a) (w 0x4ce5d8875e825f 0x116a09bcc4d0ebd 0x1e943af414f8c2a 0x566370893682af)) (q (w 0xc520aec3650ebd 0xbc3af415f8dc2 0x54630a8150805f 0xa020b8c6e30a6d) (w 0x16041484173850a 0x5e636c853c82eb 0x120a0bec3070b31 0x1b7c2fe417f8a82)))) (q (q (q (w 0x62e39283b6830f 0xa720c6c6e31231 0x1c2c7064195816e 0x172437185cb07de) (w 0x2e64403893100a6 0x3cdc223883310da 0x129474e882f13b6 0x14e1d3875f0c2a)) (q (w 0x24c20d3c2c51261 0xb2449841ab858e 0x6ee10489308367 0x24c20e3c2b91261) (w 0xb4449841cb859e 0x7ce169893083d7 0x24c2104c2bd1261 0x214498420f8576))) (q (q (w 0x2260448930810b 0x24c2045c08b1261 0x1f449840818102 0x1c6038893080fb) (w 0x24c203cc0791261 0x89c498420d841a 0x85611489308427 0x24c210bc22b1261)) (q (w 0x844498420b8416 0x20e04189308423 0x24c2113c2431261 0x91c49842298482) (w 0x8b630a85be8457 0x36da11bc5311cdd 0x28a41e3885f05da 0x35a11dc3a70a82)))))) (q (q (q (q (q (w 0xf2c0c642418796 0x3461e480d08487 0x2640d5807d0199 0x16d42c28e5c8133) (w 0x244bb42458b6e 0x95a123c00b11ea 0x61a124c1b30412 0x1c620c3c8bf10de)) (q (w 0x83c698424d8a82 0x33402280c884f7 0x3263e78968808b 0x154c15a86431d95) (w 0x1f1c3b388430f92 0xa1628187ce8503 0x1b640cd8d61129d 0x164c000895d00da))) (q (q (w 0x1344043896b18c6 0x18c4343889713f2 0xcfc03082808337 0x2b0c38784210352) (w 0xc14180842914ca 0x6a637b8bb70c62 0x4ac0d4819b1275 0x1bdc0ac8bb70f82)) (q (w 0x22ac656808712d6 0x27e42288b3d10a2 0x228444f89e513c2 0x1a1c0008899112e) (w 0x164c26886d90c62 0x66e014800c8257 0x4ae48d812b12b5 0xef20d4c1f30fa9)))) (q (q (q (w 0xbe2140c5cd0422 0x82088c111041a 0x1f52143c7d5051a 0x1f40d441b38366) (w 0xdb433a8a3e8353 0x28d477a856a851b 0x17245f687391416 0x2ada148c6f70dbe)) (q (w 0x15a4132429583d6 0xa762e483ef1e6e 0x12412b81bb0fa9 0x24f440642b18426) (w 0x874328819f14c2 0x1b34264872a833f 0x87635e82f905c2 0x38ba15bc2150a31))) (q (q (w 0x29d46f042b98c76 0xaf65b185ee8577 0x362a158c2b1044d 0x15d215fc20b0caa) (w 0x20400642c5839a 0x1f52164c029058f 0x239a137c26f04ea 0x1bb44b0895b0186)) (q (w 0x2574000895e84eb 0x3ac25d80108597 0x97612e8ef68023 0x1f52166c1d111cd) (w 0x1cd410482b1058e 0x2d8c3fa810d07ea 0x2740578418858f 0x1062022c0450196))))) (q (q (q (q (w 0x3e412c409d8166 0x1860308852815f 0x6ca07cc2eb0039 0x1b4417b41b38376) (w 0x18ec2f785e90742 0x27944128a2a84b3 0x1f52167c5411452 0x15414342d18412)) (q (w 0x72c3c140558042 0x72c04487d485a7 0x966193825885ab 0x7bc1ce81c70a59) (w 0x182c1f480ba85bb 0xb2a027c04f0c0e 0x10d423640bb8362 0x2d8c2f485eb0d5e))) (q (q (w 0xb7c17142e58b9a 0x2d8c15b86af04ae 0xb82175c5cd0e22 0x17345b242ed85be) (w 0x26c0d580cc85ef 0xe843e241ab83b2 0x85411543138c76 0x229c16543158412)) (q (w 0x10d431a82f88637 0x2d8c2f485eb0d5e 0x10d46fe431d8b9a 0x33fc4db8da6863f) (w 0x1aba190c9e51452 0x1a6411e432386c2 0x1c473423d84aa 0x25621a3cb83064b)))) (q (q (q (w 0x1c4794325864a 0xcbe1978cb88693 0x321a4c34912e9 0x8a203ec07100fa) (w 0x20421a6c2a300b2 0x2d4473435d842e 0x25ac29780c686c7 0xd964b386d91ac2)) (q (w 0x16241518b411241 0x35842db854102d6 0x22ac450885108f2 0x1d5c36c86ef113e) (w 0xde62d286ed0e12 0xdf65928e3719f1 0x8ec2a086f7105a 0xd943c48379132e))) (q (q (w 0x226445089e510a2 0x26bc28f86d90dde 0x6bc0c980b886cb 0x31c09c81691346) (w 0x35842ba85770a62 0x12cc20b84790db2 0x58a0c9c6e903d2 0x29c0d281a301aa)) (q (w 0x72c169871506d2 0x10440a287a1010a 0x1e7c2c385e50b6a 0x1e9c4fc88510b12) (w 0x228c44b88a11256 0x357c1ad852f0db2 0x16940c989971382 0x7a40bb851f082e))))))) (q (q (q (q (q (q (w 0xa6a053c365135e 0x4e40b489a3159a 0x162429885411242 0x1b646b085750aee) (w 0x35637484b308f2 0x24ac2ba8d990289 0x265c2a081990db2 0x29c384875701aa)) (q (w 0x169437689af06ca 0x150c1808904814f 0xab440d894481ab 0x2654615890902e6) (w 0x161406a816b12de 0x22ac44b89f910ce 0x15d46b086ef113e 0x3420b1c6d908f2))) (q (q (w 0xe9c2d18061079e 0x93c76f8d9f056a 0x1f3400886690dfa 0x17942a18e5d1222) (w 0x219c44c89db1452 0x22844288b3d112e 0x18623c889f1156 0x1ee42d18d451881)) (q (w 0x3b7c2a38e23191e 0x30ac484817301ce 0x1614030816b132a 0x35842ba816306fe) (w 0x225c4fc886708f2 0x1b64377889f1156 0x18450b857480c3 0x147c36c896708f2)))) (q (q (q (w 0x173410886ae80c3 0x3545bd890f1072 0xf144ae84790a86 0x5bc27482c9001a) (w 0x2a7406381391346 0x15dc2988679167a 0x1bbc6b085751142 0x1ba425984790db2)) (q (w 0x186053896700c2 0x238447d852f11bd 0x15d42c485410a86 0x23dc36c84791ac2) (w 0x105c24d806111da 0x281c14940618b4a 0x19a40738d9f0c76 0x25f448e89770272))) (q (q (w 0x11e42d286ed0eb6 0x3582053c89f1156 0x6b2068c6d9018e 0x2dc24f88b5030a) (w 0x20e4085800d032a 0x34409c87330592 0xc04008834f014e 0x16942a0853f1cba)) (q (w 0x14c42908577087e 0x1bbc2c488a1167a 0x1b646b084790aea 0x4b41bc896e816f) (w 0x30ac07384270602 0x227c29088ab016e 0x1b643778d610aea 0x2de23c8177087e))))) (q (q (q (q (w 0x367c36786670c09 0x4409c829309d2 0x1504122853f018e 0x14842bb86e908f2) (w 0x22ac4508851167a 0x35842ba895d113e 0x2dc1f186d90dde 0x259c0368479087e)) (q (w 0x11e434d8574816f 0x72c06540c78db2 0x2140ee80b312f2 0x119c0a2892b0602) (w 0x244c2a185750f1a 0x2144063899711ee 0x2dc36c86ef1142 0xc1c4ad80610832))) (q (q (w 0x1bf411c8d9e80c3 0x22ac44b88670cd2 0x11e44b280b3913e 0x20e456680370db2) (w 0x1b64377841b014e 0x2b32053c7330592 0xb6c0b0876d006e 0xea425c8d9f017e)) (q (w 0x17c437483d90526 0x4e439982c9014e 0x225c268834f01a2 0x22ac29885890aee) (w 0x1ed46868301113e 0x442a08d0f0fee 0x15ec20884790aea 0x2cf46b085850836)))) (q (q (q (w 0x1b436c86ef1142 0x256c4b3895d00c2 0x2c444e8e64814f 0x334065809f813e) (w 0x2140ee89790396 0x119c0a2892b0602 0x2bc2ba878d1382 0x265c47b89130a86)) (q (w 0x1bbc4508851018e 0xc1c05380610db2 0x1c5404f80cc8163 0x774180896d0396) (w 0x119c0a2891f010a 0x35dc2ba898d0b12 0x2b436c88eb015e 0x2c44bf8307120e))) (q (q (w 0x16940308413014e 0x27e3a5829480c3 0xc044ac80a792d6 0x2b636c85750a82) (w 0xb0c12b80ff02d9 0x2140f981ab1a86 0x5dc549891d119a 0x1adc1be80a68163)) (q (w 0x28a43428db7097e 0x1b64377889913ca 0x25c41f40a78b0a 0x20e40b088c71562) (w 0x2e205bc1771526 0x2ac439981650ada 0x21404082c9118e 0x27c05380e3016e)))))) (q (q (q (q (q (w 0x164401b83010162 0x226451485a51a1e 0x228442885e51932 0x16142bb86d90dde) (w 0x11ec54985a708ce 0x1b42c48177015a 0x335c1cf40a780c2 0x25c55881610312)) (q (w 0x27c46e8085107e 0x25e34281eb03d2 0x21442da846712b2 0x2b636c86ef1142) (w 0xda41d38c090bb1 0x29842ea863b11e6 0x23ec3a5835b1c5e 0xc0405688e91186))) (q (q (w 0x11ec234853102fe 0x1a1405385b50b62 0x27e444c89db00c2 0x1bbc4508851112e) (w 0x27406540a78db2 0x29e053895c813b 0x2760ec84930139 0x29e4ad8307014d)) (q (w 0x22844288b210b6d 0x77c14440ad9abe 0x2de4d7891b0163 0x279437b823b06f9) (w 0x15ec2c28d5f1132 0x162405b896a8173 0x2b42d380b900da 0x228442885e50d0a)))) (q (q (q (w 0x1b603080a71abe 0x32c3c98c59073d 0x7cc056c1f10e96 0x23144828917010a) (w 0x11ec234817f11be 0x2e742d8830108ce 0x2284428806d0b6a 0x29c03086851abe)) (q (w 0x2c440c406d860e 0x2af44cd85891242 0x1b64377889913ca 0x2b44b740b79212) (w 0x234404281f30602 0x2dc2da846708f6 0x2af44cd88a110a2 0x1b64377889913ca))) (q (q (w 0x18403683e71212 0x1062030c95b014e 0x7cc249809d0916 0x8fc01b800c80db) (w 0x27607180ff0216 0x442f5825d0fc1 0x259472e85cd14ca 0x35bc21e89630ce2)) (q (w 0xda435982010e7a 0x72c33682d30856 0x1dac3cf88cb010a 0x246c4b580c112ce) (w 0x1f6c36c817712b2 0x2cf444b89f91146 0x227c45588a110a2 0x14cc2a085311abe))))) (q (q (q (q (w 0x16a42d681b70a7e 0x199c4aa401180c2 0xe9c5ae8d9f0b9a 0x2cc4b283d90dd2) (w 0x228459e84d1006e 0xb22053c89f1156 0x2b641c819102ca 0x203c3dc87f7014d)) (q (w 0x14fc29985411cba 0x10f43378004814f 0x259c0568acd014e 0x5dc4ac896b0182) (w 0x22ac44b89f90db2 0x15042988d5f113e 0x16b418081b70022 0x27c202400580c2))) (q (q (w 0x14180801192b2 0x38436384e8800b 0x100c25a8165078a 0x20e409c80590592) (w 0x16ac2c489591236 0x19dc04b40598aee 0x11ec415895903d6 0x27402c85af08ce)) (q (w 0x2cf444c8a29036e 0x357c4508851105a 0x239c1808061000a 0x164ae830712b6) (w 0x259417785cd05d1 0x367c16c8669065a 0x2d740588d0d12ce 0x1afc35b83a10746)))) (q (q (q (w 0x2ca42628db712d6 0x239c48d8959015e 0x1f6c4ad89030896 0x27e444c8a291146) (w 0x1bbc44f88ab112e 0x16242bd85850db2 0x1418085a90b56 0x2c44b3405980c2)) (q (w 0x16bc4b5891b08f2 0x1a6c4ac80af037a 0x1644ad890311ce 0x1b6437788a110a2) (w 0x60403080050602 0x164ae800500c2 0x4600280110361 0x82c025802d0bdd))) (q (q (w 0x246c016ce650caa 0xe541b48c910b12 0x7a44b582b717c2 0x7ac04f86e90b9a) (w 0x229c0d8863912b2 0x239c00280110db2 0x21446f5404b8602 0x232c45f80850196)) (q (w 0x13c2c481c313a2 0x1ba40db86d91236 0x18e42e681b104ee 0xe541b4802d114e) (w 0x17344b582b717c2 0x25640f5809f0dd2 0x6dc45381b10c72 0x12c00283010022)))))))) (q (q (q (q (q (q (q (w 0x67a008c30711ce 0xb64ac896b19ae 0xfec04287b11195 0x7ec51b84c50faa) (w 0x2af419f86b9115e 0x256431881eb005a 0x240c22588e70d36 0x256c45381b10c72)) (q (w 0xc1c00280110602 0xdfc4eb400592ba 0xb627e88e68023 0x1b2008c01112d2) (w 0x1b9c5c8404b83b2 0x166366872c809f 0x1b2433e81e10831 0x23aa030c6ab0d46))) (q (q (w 0x186c475406d85fe 0x1944352409791ea 0x27e1bf818e813b 0x13c053c40512c1) (w 0x1944030404f89de 0xdcc13040618e4e 0x380419481a10dfe 0x162433481c11d7e)) (q (w 0x259475f891a815b 0x1bd40ed81ed139a 0x240c1ad872b0496 0x13e44ae854312ce) (w 0x278c3a3800b0a62 0x239c008804f09de 0x15044ca404f92c2 0x2a3447640af937a)))) (q (q (q (w 0x33c02181868163 0x13c27780a68087 0x1c9c3808060809f 0x3e007822103d6) (w 0x10a027c04f12d1 0x214437f86410506 0xca40d08e011092 0x184433485b51b8e)) (q (w 0x11a451087688087 0x29e37489a280c3 0x25a2031c3a900c5 0x13e02780b389ea) (w 0x25a405bc00912b1 0x13a2008c011009e 0x18a027c4b5027a 0x9f2031c3a90122))) (q (q (w 0x20b2048c09b0416 0x8aa04dc769143e 0x193c53240b9842e 0x2fe51489e5065e) (w 0x7ec060c21f0699 0x14e46208c710d2a 0x2e6445586690dbe 0x2084413806510ce)) (q (w 0x11e41d38db7150e 0x32e3738b92818f 0x2d040ed81a70665 0x16240e08272819b) (w 0x34606589e2819f 0xbfc47a809708e5 0x12fc35886bb094e 0x213c51488671156))))) (q (q (q (q (w 0x16dc1d1884b1092 0x257204bc479150e 0x3864b480d589de 0x3cc0e88d75012d) (w 0x26d43e3409788f2 0x22ac2088c411036 0x16142bd886713f2 0x36dc30c8821104e)) (q (w 0xe9c36f866908f2 0x2c04b88e681cf 0x384266806d0e12 0x13d444589690022) (w 0x1b64b480d112d2 0x26f204bc33f00dd 0x19603289111446 0x5cc76f80bf1b3d))) (q (q (w 0xe8c43389f91156 0x213c2c2857b074e 0x2a1c6b9884b1092 0x19a423c8b3504e6) (w 0x60405fc61b0dbe 0x346005847900ca 0x22bc0fd8a3713fd 0x2af447986b90c76)) (q (w 0x23ec063833f1aaa 0x19430d80d111be 0x25a4005801108f2 0x5c57f8dc080cb) (w 0x110c2bd8475146e 0x25c45786b90306 0x2af40e4833f1a5e 0x19a436f822f0dee)))) (q (q (q (w 0x23ac4c3898d120e 0x2c00884d100ca 0x2574076896712d2 0x282200bc96909de) (w 0x232c0e582d30122 0x246c31d89591666 0x1ebc10386b9064e 0x1d46aa86451a1a)) (q (w 0x73c4b583ed04be 0x186c05f80cf00c6 0x3cc0fc86690dbe 0x13bc4ae88e708f2) (w 0x4400b896712b6 0x13d4373809f12d2 0x13d44b0806d12d2 0x2f44262401192d2))) (q (q (w 0x13f45aa8010802f 0x464b484f912d2 0x44373878f12b1 0x25ec3ea401192d2) (w 0x38b40084063844e 0x2772008c96909fa 0x4b420f84270846 0xf442c78adc80cb)) (q (w 0x230456d8edc80db 0x2272048c4a50b26 0x25e1cc839d038e 0x11ec1e5862315c9) (w 0xcac518406980d2 0x198a04fc1cd0a92 0x2fe3ea85e9034e 0x6a063c11312b5)))))) (q (q (q (q (q (w 0x25a4008895f0016 0x303200dc95b12ce 0x258204bc09706b2 0x444af401b8036) (w 0x6c5208968819f 0x34605b88e68037 0x3862a4833f0e2d 0x6a076c58105ad)) (q (w 0x259a070c0cf01c2 0x7240e6824701da 0x6c067896901c2 0x2572070c9611206) (w 0x3ce3af80ed8a02 0x291c06240ff819e 0x3fe07f8968818b 0x140437b812f12b9))) (q (q (w 0x257c070896901fe 0x2582070c9030022 0x1344b940ff8226 0x42e07f895a809b) (w 0x1d82096c4870831 0x1ecc22c84ad0026 0x27841218adf138e 0x16d401c8849109a)) (q (w 0x11e430d83cb15ca 0x4f63af895c825f 0x257c3af80ed0035 0x4d200dc9690022) (w 0x25a428280cf0216 0x4be097855e8217 0x20e04180790019 0x2b8a085c10b12cd)))) (q (q (q (w 0x91a0a2c54508e2 0x244b641638226 0x25a2004c16311d6 0x59c47340d181a2) (w 0x5963a982dc82c7 0x42e4b485010215 0x25fa07fc0ff03f1 0x7e407f89830466)) (q (w 0x33c085801b12d2 0x2584004895e81ff 0x264b4801101fe 0x25a41bf87590555) (w 0x59e00d80090e12 0x81c45886450499 0xcd400e86b91512 0x1ad41c2416d8a82))) (q (q (w 0x934389832f0c8a 0x20bc41989e510da 0x1bec1d1861b066a 0x1294512857908f2) (w 0x1ad401f416f8a82 0x20044f288670e26 0x3a7401c84031006 0x1ed40b68e3102de)) (q (w 0x15fc43c84110f5a 0x28941d183a90af2 0x257425285410df6 0xcd430d83cb08f2) (w 0x5ec47540398dc6 0x2408589690072 0x3fc4af89610036 0x257201cc1670022))))) (q (q (q (q (w 0xfe00d810b07ee 0x58419d803505e1 0x160c07181fb123e 0x2140f3801d1b72) (w 0x233c51b886110a2 0x215445788b10742 0x23ac2a0824d03fa 0x18f4308803f12fe)) (q (w 0x42c07081670072 0x257c4b0801b0012 0x2417e801101fe 0x42c017895c8013) (w 0x223200ec961019e 0xf4c51489e5197a 0x97c56e88b908ea 0x1b430480eb01f6))) (q (q (w 0x1bdc3348a3d0b02 0x2572017c541094a 0x144447a40358216 0xd44b4802f0016) (w 0x74008896112be 0x259c00d800907e6 0x64048891a8013 0x240fc89590ea6)) (q (w 0xd4067896901c2 0x2200dc0d10036 0x2fcc17f801b02aa 0x264b389690012) (w 0x18a00dc58500c1 0x760498c5104a2 0x25f2017c1e3012d 0x2c6201ac7430ea2)))) (q (q (q (w 0x2b7c4b183ff0ca2 0x165c572884d0c2a 0xe60e4806708f6 0x3c33383c112c5) (w 0x119c298886d0bbe 0x2ebc5d480fd1066 0x232c017891b1742 0x29ec48181c90072)) (q (w 0x1b0c36285810796 0x7ac4b5896112ca 0x33c00589d70de6 0x14544b48009006a) (w 0x3e0a1801107e6 0x9e44b6850512dd 0x24342800f005f 0x3e4b480ed12d2))) (q (q (w 0x20d423388bf062d 0x2e840e08baf1752 0xdec48181971236 0x25844b285810796) (w 0x33c00589d703d6 0xbc37b89690012 0x3c4b480090d0a 0x3c3a889d6801f)) (q (w 0x25a2007c00912d2 0x3e007802f81da 0x28c2068165186d 0x7448d8ba10b26) (w 0x50c28a875f0016 0x9e41f98011096e 0x240f589690d0a 0x2d9c00789d7019e))))))) (q (q (q (q (q (q (w 0xc0c17f800912d2 0x3e4e186f28013 0x76004846f12d1 0x2572004c00911cd) (w 0x2dc004401d803a 0x14044b0403592d2 0x1b624085ae807f 0x257c00e87650ebd)) (q (w 0x257c09a86e30022 0x464b080350022 0x444b4850f0011 0x4647383070013) (w 0x259200ec5350bc1 0xc0400440358dd2 0x21e043896a8127 0x325c68689530fa1))) (q (q (w 0x10940a4409783fe 0x28e238854507fa 0x3a205bc48f0259 0x33e2ad895f0432) (w 0x1fc00680730089 0x11f2022c0b718fe 0x7ac55340738a8a 0x258427b801080ff)) (q (w 0x253c00840b792be 0x2405b84d10f9e 0x24e0498958816f 0x3741fc82370321) (w 0x85c091814109ae 0x232c042822b02c2 0xafc504891b1c72 0x22fc4538ad910a2)))) (q (q (q (w 0xda44e88c1d1176 0x2426886d9072a 0x256c0f580b70b02 0x24c00881e9021e) (w 0xa841c586a881a3 0x167c46d845d08a6 0x2f8418a867b042a 0x7ac268890301a2)) (q (w 0x6409540d18126 0x1d5c004890312ce 0xc2d286ed01a2 0x34604980b70012) (w 0x8ac0b082170205 0xa040f589fd010a 0x229c0d8891b1196 0x2541af8c27036e))) (q (q (w 0x3445d38549067e 0x4405b85810012 0x25ac00885070126 0x13c44af80090006) (w 0x3e438940938022 0x3464548821012b 0x25206ec09312b9 0x2562a08a2913ca)) (q (w 0x212c73783f912b5 0x25ac37b8541012a 0x42f880b70266 0x374019800901ba) (w 0x10434581048003 0x39bc30481590b3a 0x20bc42588b9116e 0x25ac37b8405012a))))) (q (q (q (q (w 0x129400482cb0b02 0xfcc250895d0266 0x24c2f880b70002 0x13ec002400192be) (w 0x2405b80930002 0x15543e140018022 0x540c689e10f66 0x174c1e588970ce6)) (q (w 0x259431c895b0dde 0x2dc00080090b02 0x21c004800111de 0x257c00885070012) (w 0x60008964802b 0x1014252820301a1 0x1604000895d0596 0x1bdc38480150012))) (q (q (w 0x21c00a80090f9e 0x42000c95f0012 0x1200ac00109f6 0x4008801509e2) (w 0x400887e30012 0x225c4fc84448003 0x2fb2002c8a1167a 0x2008c3c10aaa)) (q (w 0x257a000c009060a 0x56c278896b0006 0x263a5821c8007 0xabc02f871d1b79) (w 0xd7434440158002 0x1ba42e68d8b002a 0x42578b631c66 0xce0e38256802b)))) (q (q (q (w 0x239a004c0010011 0x11c77d40418006 0x84c19482290aee 0x16412b863b038e) (w 0xb7c36684d90cba 0x45b186bd05c2 0x3400a84af0992 0x1af433082f9023a)) (q (w 0x259c276895b08f2 0x560008b630012 0x199c334895512c9 0x30644b081c9002a) (w 0x259c08e86cd001a 0xbe41b084d905c2 0x240c35e80090cc2 0x1041878b63016a))) (q (q (w 0x44b5821b0006 0x2d8c2d94015810e 0x544b440478002 0x1af426c8b92802b) (w 0x1604097405f8002 0x258403d896512ce 0x17c005895b009a 0x13bc54f850512be)) (q (w 0x140410d800316c6 0xe000801512d6 0xe0018b850081 0x256c0df800f12cd) (w 0x13bc4af800b12ca 0x25ac00187470a0a 0x14044b08581002a 0xe00a84ef12be)))))) (q (q (q (q (q (w 0x4163868f06cd 0x561b085e8801f 0x1c246c5831f0bd5 0x1060008b630006) (w 0x292026c2af0211 0x4026407b8002 0x13642dd80be809b 0x1045b28689086a)) (q (w 0xc38485cd1b16 0x21e0008b63009a 0x90a049c4f111cd 0x14d43dc8ad70c3e) (w 0x16c4154815f00e6 0x27942c086090842 0x214444b89f91132 0x7da04ac6f71142))) (q (q (w 0x100c22c80a30026 0x11e40b8801d0796 0x1044b381b112ca 0x258416f8327001e) (w 0x140c23182f906ee 0x12dc2e8801f000e 0xfcc5b180030e12 0x2cf444c89e5112e)) (q (w 0x239c00088a110a2 0x4e049895f02c6 0xddc0d882df001d 0x7c003846305f2) (w 0x45b180030e12 0xfcc009868711ce 0xd1c049895f02c6 0x124006400f8002)))) (q (q (q (w 0x4e3ea822708c2 0x2c942bd826719f1 0x7240ff8ce5184e 0x1bdc2a48b9f129a) (w 0x225c4fc889913ca 0x1b6437788a110a2 0x742758960803b 0x17444af84ed12b6)) (q (w 0x2d8c03d89030006 0x4391401d8002 0x1340f58012803f 0x8a2009c00116c6) (w 0x232c0e5807d0aa2 0x21c4b283cb1062 0x34c4ad801312ce 0x225c4508867167a))) (q (q (w 0x2d400e86dd0dde 0x41878b63009a 0x4c0d8401d801e 0x7418780b501a6) (w 0x27e41ba400f801e 0x3f44248127166e 0x6c14f8145173e 0x7241e586f70b02)) (q (w 0x3c4b4401b8a92 0xeec6fe85e8801f 0xc384873f06ee 0xbcc158401d8002) (w 0x82415840418722 0x240c000834b05f6 0x44c2c08967013e 0x34c06340878796))))) (q (q (q (q (w 0xf4007409f92ce 0x2594043895a8147 0x13436b8461001a 0x2b3c0018b630a0a) (w 0x4007800b0146 0x21c184846e810f 0x41928087801e 0x21c0098958814b)) (q (w 0x256400080408027 0x7426588150de6 0x1b5c230800d0026 0x3c0438b63009a) (w 0x9543ae40138002 0x1ac00d89030236 0x34c3c7814d0c46 0x28c56780030d0a))) (q (q (w 0x2564007800b12ca 0x404380a50026 0x2c0518965013e 0xfc0074003801e) (w 0x164c0df40038006 0x4e12c8b24801f 0x23b429284670261 0x341eb8101013a)) (q (w 0xc410482b1044e 0xe841ab834301c6 0x378415e836106ee 0x45b180030ca2) (w 0x13a42bb8b36803b 0xb8c19386af0d9e 0x92405082df05c2 0x4ec3ea805503e6)))) (q (q (q (w 0x15341758a170052 0xc16384fb16c6 0xa1a018c0010dee 0xc401fc00d0102) (w 0x1fd427d854d05d6 0xc60008b630006 0xc4020cf3b11f1 0x764af801d12d6)) (q (w 0x84c1ab82ed04ad 0xa43ea802106a6 0x8541ab40318002 0xfc04081110042) (w 0x43fa8031001a 0x743ad8b6312d6 0xc600085a506fe 0x5ac0008013157d))) (q (q (w 0x227c51489e51156 0x1b6405e86ef1132 0x2be2009c003142e 0x1bdc23c8339039a) (w 0x256c00989bf122a 0xa8c10983f5142e 0xfc01487d50042 0x1c241728b630fea)) (q (w 0x13ec01880010006 0x2e0c020895f003a 0x15dc0da401386fe 0x40098324803b) (w 0xa416883568027 0x1ff46f0803f06c2 0xa60008b630fea 0xc62c086f70151))))))))) (q (q (q (q (q (q (q (q (w 0x4c163802912d6 0x4f201fc30b0002 0x854010404d8006 0xc404589cb07ea) (w 0xc02680bb0596 0xc2c0008b6309a2 0x4e4738013007e 0x1f54135826f0029)) (q (w 0x25a200ac00116c6 0x4e00083250026 0x8600981431e75 0x9542f383510019) (w 0x7448d403f8002 0x72437b8d0b166e 0x47c14b80db01b2 0x18c11883270046))) (q (q (w 0x2d342e6836106ee 0x12401f8903177e 0x2d8c0f582270faa 0x10144ae80130286) (w 0x44b586f70006 0x844ac8013061e 0x9c41878b62803b 0xc0098959003a)) (q (w 0x9a200ec0010042 0x54019404d8002 0xb8403c82df0faa 0x45b18255047a) (w 0xe8417b89ca802b 0x240c34d8c730aea 0x232c0e7847f002a 0x259c36c8b6305aa)))) (q (q (q (w 0x74009814304ea 0x257401089590b4a 0x11200ec0010006 0x76c1d2852f009a) (w 0xc3c00e40218002 0xd8472b40138026 0x1e4357401d85f2 0xbe41b087d5007e)) (q (w 0x2d8c001825503d6 0x400e403f8002 0x116136823e803b 0x1562f583130bd1) (w 0x23da009c01312d1 0xc4ae408189fa 0x239c2888012810f 0x2594120895a813b))) (q (q (w 0x13f44af8087064a 0x4009809d0016 0x20dc4b5408791ce 0xbb204ec0130006) (w 0x1cfa04fc00105f6 0x1f540068117004e 0xe9404f82490562 0xbe2013c00116c6)) (q (w 0x25244b5409f8646 0x2760098003013a 0x1bdc38b83270039 0x4c5b184f912be) (w 0xc4ae8709080a 0x25640e883090002 0x4c1f98279013a 0x1ef436040a1810e))))) (q (q (q (q (w 0x5d419b85f506da 0x35c6488e2b01ca 0x1bdc2c081150e2e 0x28e00084a503a2) (w 0x2963c786e70a29 0x11ec03181f31195 0xc9c0138af90922 0x1bdc092801d1236)) (q (w 0x2c4b28b630a2a 0x2574384840512b6 0x169400980a512b2 0x74418480010006) (w 0x27405080a512b2 0x50c00985a50006 0x2d8c00e4027810e 0x9c4b3401d8002))) (q (q (w 0x4001809e804f 0xb3c0718376813b 0x27202ac84b00aa 0x1f5204ec00116c6) (w 0x145410783a500fa 0xc5b1809d0696 0x14411f407d8002 0x390c57483c90752)) (q (w 0x16dc42589e51452 0x257a028c4790a82 0x257c119809f8ebe 0x259401384f90143) (w 0x21c001895d0016 0x376442540a58026 0x1a6c2f78b350742 0x9c1a287211206)))) (q (q (q (w 0x256c4ae808703a2 0x2d8c2a686f3013a 0x40098003014a 0x101402a8b34816f) (w 0x27419380b712d6 0x257401381d116c6 0x2944ad80870006 0x15604383090002)) (q (w 0x242c469847f00dd 0x7400a82d5064e 0x2d8c11986f712e2 0x427c809f0a82) (w 0x2cd40158af8802b 0x1f448e402b88f2 0xac0e781c1119a 0x9541a5896d04fe))) (q (q (w 0x27419381430b4a 0xd4c504402b8002 0x76c3a384311682 0x1bc481407d8002) (w 0x256c015832708f2 0x1b7c00a86f7003a 0x2d8c02f896b080a 0x25740058965004e)) (q (w 0x1544ac80870006 0x259200ac0010026 0x246a00ec00b0142 0x150429f807d015a) (w 0x5430e85d1080a 0x256c23c800b12ca 0xc4ae801d09f2 0x4c02a8959010e)))))) (q (q (q (q (q (w 0xe8c574402b804e 0x1f448d81c1015a 0x11e4005896512d6 0x22ac301838680bf) (w 0x76c410882713f2 0x15ec208891b008a 0x97c6aa809b1d7e 0xac02f86f700ea)) (q (w 0x174412a823d006e 0x259436f860d0c3a 0x256c03584790016 0xc4ae801d09f2) (w 0x4c02a8959004e 0xae0008087002a 0xa9445580511b3d 0x16142bd884f079e))) (q (q (w 0x2cd47218d730746 0x2efc0e4801704e6 0x1ac01589030d36 0x7427c895b08f2) (w 0x50c2e8860d0dbe 0x1874043800312ba 0x2c4b28027002a 0x417040138026)) (q (w 0x760008118802b 0xbe2013c00105e9 0x408d402b8002 0x146000811c808b) (w 0xb7a02ac0010621 0x435e405f8002 0x1d6000834480df 0xd5203ec0010695)))) (q (q (q (w 0x41b040878002 0x28600083768137 0xeca052c0010749 0x41df40ad8002) (w 0x2ee00083dc816f 0x110205ec001080d 0x422b40bf8002 0x34600084bc818f)) (q (w 0x1372069c00109b1 0x427340d78002 0x36e000855c81b3 0x153206ec00107e9) (w 0x42e340e18002 0x3a6000860e81cb 0x1982075c0010435 0x40f240ed8002))) (q (q (w 0x3ee00082e681f3 0x131a07ec0010409 0x44a040ff8002 0x40e000869e8203) (w 0x37a047c001011d 0x409440df8002 0x42600083e0820b 0x952085c0010219)) (q (w 0x434c410d8002 0x41e0008106821f 0x1e5a088c001051d 0x40c541158002) (w 0x4660008b62822f 0x158a003c001000d 0x403b411b8002 0x476000820c80ef))))) (q (q (q (q (w 0xb1a08fc0010375 0x40d941258002 0x4a6000831c824f 0xc92095c0010691) (w 0x4175412d8002 0x122408b40018006 0x1d2402382bb092e 0x38437940478232)) (q (w 0x45e08c80030e9e 0x1fc0318299044d 0x142c08b406383d6 0x431c8c2680ff) (w 0x300427d854f01c2 0xa4092896b1206 0x25a4001895d0232 0x4c4b0896709ea))) (q (q (w 0x4c4b0815511ce 0x13d44b4837f016a 0x232000c01312c2 0x18c01184950932) (w 0x153c5a685cd0142 0x240c5df86f70092 0xfc4b587d5044e 0x256408c804703d6)) (q (w 0x259c000812d0286 0xc4ae801312c2 0x6009896102aa 0x1fa011c10d0039) (w 0x43e7896902aa 0x4c4b089670006 0xc84193809a8003 0x1a42014c9e50cbe)))) (q (q (q (w 0x95a01fca010852 0x11ac76a404780be 0x18e001880a8093 0x1fe13d81890141) (w 0x2584046c4f711cd 0x13cc4b0409b8026 0xfc08040a18026 0xa420083710b2a)) (q (w 0x25ac37b8ebb1dba 0xc4ae81770aca 0x25644f2801312c2 0xeb201fc0010cd2) (w 0x3b7477280570682 0x225c4fc86f71d76 0xf3c2fc41018cd2 0x31c2988559152e))) (q (q (w 0x25ac03780150d9a 0xfc4818bbf0202 0x256409489650cd2 0x50c0098961061a) (w 0x219c44c8a290232 0x227c455889713f2 0x434281b10dde 0x256c00186d912ba)) (q (w 0x31e1868968807f 0x4c4b0810189ea 0x3042ff41178136 0x159c1f280050092) (w 0x3b7432780290cd2 0x3e4094896b12ca 0xfc48d811712b2 0x279443389f91156))))))) (q (q (q (q (q (q (w 0x226444b889f1452 0x2844ad81b10dde 0x46427a89690db2 0xc4ae80010d0a) (w 0x26c268801312c2 0x16009896102aa 0x1f4031807f1195 0x2564481891b0566)) (q (w 0x1d4c2e08137001e 0x1bcc19385c30b7a 0x27407088e712b6 0x1a1408c850f0a16) (w 0x257c25089610002 0x25a4005896512ba 0x4c00180050f9e 0x6009896102aa))) (q (q (w 0x257a001c36f1349 0x2562002c95d0126 0x12a002c005018e 0x2ac03881ad02d2) (w 0x582007c1d9027e 0x42c0eb811d0336 0x4e09c80e5014a 0x1d40fd85db00b1)) (q (w 0x14c434d80e5022a 0x31ac2d8896b0d6a 0x7141b785890006 0x27e444c89db12c6) (w 0x1bbc4508851112e 0x7fc13240038002 0x2c541e3882d039a 0x25ac009869b1206)))) (q (q (q (w 0x2d744ad8c95020a 0x2144001891b09f6 0x1bbc44c88a11452 0xa60008963096e) (w 0x3cec01484fb114d 0x4002842f1706 0xb14481402992c2 0x11e44b580130d36)) (q (w 0x13ec5ae895b1a3a 0x24fc00188991236 0x3cec4b189611126 0x12dc01486851706) (w 0x25a40008005085e 0x379a001c95f12b2 0x4b2002c10d03b6 0x47c114401386fe))) (q (q (w 0x7ac1114029834e 0x47c504403f80de 0xaa004c009007e 0x3fc024c00d023a) (w 0x84c01d404b81da 0x1bd405f406380f2 0x21641b485310e76 0x335c4fc8851007e)) (q (w 0x1c1c44b88a112ce 0x240c4ad85891c12 0x3ac27689631236 0x436c837f12d6) (w 0x1d5c0f5800480e3 0xf5203ec0cd023e 0x1b642e485a319a2 0x1bf4334822480ff))))) (q (q (q (q (w 0x258c01b80a712ca 0x24e000889710ce 0x24c00680510179 0x214429880970f6e) (w 0x11e445085770aea 0x259c0e48e091ac2 0x3b4481895b114e 0x1bc07584ed0012)) (q (w 0x12bc038896312d6 0x400180130db2 0x14608780488013 0x232a004c00912b9) (w 0xda442882d31c72 0x229c70485711142 0x162408684ed12b6 0x1b644b1891b1206))) (q (q (w 0x13b445340718002 0x1c448d858902fa 0x43403e40718002 0x3b4024407d80f6) (w 0x1c403e89028093 0x264006407d8e12 0xe544b28a09014e 0x27e40f180ed0522)) (q (w 0xcc4233847110ce 0x15dc2bd83270682 0x225c0bc8cf31196 0xc640be8c270aea) (w 0x13b44ad88a71c12 0x1f40e4854912c6 0x436c84af00e2 0xc009800912ba)))) (q (q (q (w 0x8e02280228013 0x4b2004c00912c1 0xc038c37f061e 0x49c00240098012) (w 0x64041875703d6 0x85c01d4019814a 0x175c3b8403b80f2 0x1e62d889eb1096)) (q (w 0x85c01480330455 0x294026808300a2 0x1e4400a402980de 0xfc504811f0cb2) (w 0x3ea019c06f0e96 0x366c68589eb06e6 0x246c37b81c10b12 0x5dc36c896b080a))) (q (q (w 0x162403c404d86fe 0x246c37b81990382 0x1c4b18bbf12d6 0x13400084b70cf2) (w 0xf0a026c013096e 0xf6c20c811d090a 0x1d2c53c80d10faa 0x4074808303d6)) (q (w 0x25940e580b880fb 0x3ab43b5807f1196 0x228443389f910a2 0x224c49f8037112e) (w 0x20c03e896700a2 0x258c03786d907e6 0x1f600080e90b12 0x24e25b800704e9)))))) (q (q (q (q (q (w 0x35dc1b4803f1125 0x1a6c5df89031936 0x7042c4809300fa 0x1b64003804d1236) (w 0xfe0008013096e 0x128c1ef805b0fc9 0x13844b28035199a 0x219c4fc82911a92)) (q (w 0x10746628b3f1452 0x15ec2c283410662 0x228c44c88970aee 0x1bbc6bb80570aea) (w 0x7244ad89630db2 0x4743ea40358002 0x15dc0278083001a 0x1e437483df0076))) (q (q (w 0x1a140f5803504b6 0x258c06b895b0dee 0x400981c90db2 0xd40128966806b) (w 0x256c00c8bbf1206 0x1c4b5840501ae 0x44b184b70db2 0x73c23b807e8033)) (q (w 0x1444658965006e 0x4c05280210052 0x27e4433889300de 0x24fc4508851112e) (w 0x258c36c803312ce 0x47c3ea40218002 0x72c04483951412 0x1a6c58188cb03c6)))) (q (q (q (w 0x24fc45088510042 0xcc4b382750186 0xfc4b1801900de 0x12dc36c80070026) (w 0x258400080030012 0xe4af800300e2 0x47c02f806304ad 0x1ec08680230092)) (q (w 0xc4b44009808a 0x6630a829c8007 0x3c006811d0351 0x16c4082884a801b) (w 0x44b1400f8c2a 0x2d740e8800e8043 0x25ac4ae896512b6 0x2c0108959080a))) (q (q (w 0xc01684f909de 0x34465400f8002 0x294082880319d2 0x256c5ae891b0c2a) (w 0x844b5895d12ca 0xb400785770b12 0xc00584ef09f2 0x62006c95f0002)) (q (w 0x2e64431884b192e 0x209c514847110ce 0x1f7402a400f9042 0x237c41e88c91a1e) (w 0x1bb407a88f311d6 0x416686f709f2 0xe9c30a81048033 0x242448389111096))))) (q (q (q (q (w 0x3f2012c8c90b62 0x22bc51b88611a92 0x10443d6805d157e 0xa62c2857b1a1e) (w 0x41401488b90519 0xe9c36f85c90c2a 0x24443dd8abe8053 0x256c41e802918b6)) (q (w 0x64010802512ba 0x13e433c800b059a 0x13f44b589590dee 0x257c006800309de) (w 0x665ae80f0801b 0x13e4202895d12ca 0x257c000800b09de 0x364b08003001a))) (q (q (w 0xa012c50512b5 0x1c7c45c4029807a 0x5463480e303f6 0x1cb402c86f500ee) (w 0x1724032402d8c4e 0xb2019c6690c22 0x14c401982a70c76 0x9b477380e70e12)) (q (w 0x18fc32084110fa2 0x10c4ee857b0b0a 0x18443348479074e 0x7444b3895b12ba) (w 0x5dc01085c911ce 0x2e4402884fd006e 0x13e403a80e90dce 0xa4001800d12be)))) (q (q (q (w 0x2564001800b12ca 0xce27c895a805b 0x1d3201ac33d0005 0x2de442b80f70c7e) (w 0x17142a186ad13ba 0x130447688df074e 0x19a401a847909fa 0x2e442e480810c22)) (q (w 0x257c01480210dce 0xd60168003001a 0x2c01a84fd11e9 0x31ca01ac00312be) (w 0xe9c2a18c6f001e 0x26e44cb89130dbe 0x31cc481400f9312 0xcc23c895d074e))) (q (q (w 0x2e4401081d1001e 0x257c27c87090dce 0x3401480350016 0x23a2007c02d0006) (w 0x25e423c8c7309fa 0x25bc4b68b2d120a 0x2e44014802d001e 0x344af84f90dce)) (q (w 0x364b080010006 0x3e373878f12cd 0x261c39784ef12fd 0x40058985131a) (w 0x420280188053 0x26c409089bc8033 0x13bc4ae8019015e 0x1e3c27c800b0052)))))))) (q (q (q (q (q (w 0xc006800f0dce 0x13bc001400f8002 0x3e00789608033 0x14e436681fb0029) (w 0x2e4c0074015845a 0x257c00680030dce 0x3e27e8002801b 0x2564007886b0019)) (q (w 0x14c415c80b0801f 0x200c4ed80ad07de 0x185c1d388c30c9a 0x23cc47a87510f52) (w 0x9e400588ed11ee 0xa6000810d000e 0x65c0828a2f1235 0xe9c4b3896b080a))) (q (q (w 0x9e4311802104f2 0x1b9c5c9802912ba 0x3a014c00b12ca 0x644ae402d8026) (w 0x2164084891a8067 0x41423d884b1196 0x1c5df896b002e 0xc3a88021074e)) (q (w 0x19e4006862300d6 0xb400c802912ce 0x34001800f04f2 0x1a6c00a40178066) (w 0x1d1c5df890312c6 0x1c019801700de 0x64007802904f2 0x4006802d0006)))) (q (q (q (w 0x2584001800b12ca 0x25ac39780d4801b 0x3400780cb0042 0xc00589650006) (w 0x2ea001c95f12c2 0x3618a8127008e 0x3e001874112d1 0x4440b806d0b61)) (q (w 0x21442108ee7133a 0x279413189e110ce 0x225c450836b0ce6 0x1bbc60e85d31132) (w 0x160437086130b92 0x4600089630dee 0x256c0e980950ddd 0x21404588cb114e))) (q (q (w 0x43708965001a 0x1604464890312ce 0x474294400d8dee 0xc5448d80dd03ae) (w 0x2594202808b0f56 0x1c2437084d10636 0xc4000810b0dee 0x44473800d12ce)) (q (w 0xc007896912b2 0x3282006c969016a 0xf040a8886d0d6e 0x232c0f985df0cce) (w 0xf2c11a803908ce 0x240c2e4895b0c2a 0x2e5c346850512c6 0x1b844b580eb1722))))) (q (q (q (w 0xc00585cf0b02 0x27c3bc89670002 0x2574001800d09a2 0x4600184d1013e) (w 0x82430a86651d79 0x21c4b1895b0de2 0x1c24363868d0176 0x2bea00ac001008a)) (q (w 0x1ee435282430c76 0x3af403984670cce 0x172430a8061046a 0x1bdc2c0896512b6) (w 0x82419380178e2e 0x8402280bb003a 0x3af414f89348033 0x92430a83cb002e))) (q (q (w 0x6402f896512b6 0x2c370802113da 0x160437b850503a2 0x11bc37b85810152) (w 0x344b3800312b2 0x21a44ad40178022 0x2cbc000896312ca 0x25742a0800b0b02)) (q (w 0x259420280a28033 0x2c38486e112ba 0x5c4ac80030032 0x2e0c006c00d0022) (w 0x34184846f0023 0x1792b2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,1835094),(2,869291496649777309),(3,1581209),(4,8892290020762505682984),(5,2040039),(6,1008911877164245032),(7,16644833404),(8,1117015865776013409),(9,1581080),(10,41377231720729090121578244578529173544),(11,1008923427405168737),(12,9187433380554346258456),(13,20771581015995203001506388574153678856),(15,37783396443450692820533277),(16,100),(17,117110941827229),(18,16711852104),(19,12953559213),(21,12617810068),(23,15100477524),(29,8892371085555798171688),(32,136349642924056),(37,117110605922344),(41,3800484190580992712726),(43,37783396443444093938540569),(52,255044968012293730546609291281),(55,16980123837),(70,15101255704),(71,139104395731104),(72,37783101291036416147709977),(79,14362312789),(88,9298113859840010592280),(89,15101255800),(90,12885893145),(91,564567156693471051244406833309),(98,633883635397106088422939557918),(99,16643530777),(100,136353804877920),(103,139102583201888),(105,16577429668),(108,44734867556760140534030428),(109,139104932823233),(111,126037453179559095659307081),(121,136904298168407),(128,123709487063065),(129,37783396506503286492831773),(131,15385147569556373020745),(134,12953559197),(135,10537312390),(136,132506252222623),(137,508963389251969097),(141,139101174382740),(143,11611185192),(149,125351036977176),(150,524312),(158,14228095063),(165,2393581851056341321034930111848468),(167,32644797613789417134792777),(170,1843241),(171,3579091736499086163988),(174,4353868498393769435161),(188,13909408048058460839965),(203,1121528811319713949),(206,9150287705672744869909),(234,874017103607259134218628964361),(245,132504104607784),(252,2039910),(281,37783101291041913840508953),(291,136896043286552),(297,9445602263833278521502),(301,126459139006569),(305,15385147564608570802221),(316,136902150586440),(322,1013427574171181152),(341,17181909094),(352,8892344059559652221088),(357,117661972242536),(397,1026938377013362809),(433,12886147193),(442,7748189989271539518900845339451422),(448,13245325257006199382081),(528,114860939934234693262360653),(551,16710893640),(582,16980279383),(590,945823066051981443245023961132),(677,37783433323421443952320585),(732,74357239909522245437104278),(745,563016481257619550),(809,9150598488138068787264),(811,1711436585126076507),(818,77380550699842283129634927),(838,16712130662),(869,13208377720165358035017),(907,4612122918174616682528),(911,126034354072502719557697556),(928,8322490455),(930,15100198996),(943,8322211925),(957,9150598488138068492316),(960,9445746381770133455005),(967,136905708413121),(980,9445818439364976550033),(999,117661972242528),(1015,113945760035719670531948623),(1023,99136381775375726545518600),(1041,309520676343139992123599929364),(1050,3514711),(1056,14020088513049668362285),(1064,3514721),(1107,125357748330601),(1120,1540278906819698713),(1175,12544240880419607224340),(1183,1693419988264558693),(1189,9335065932172424085664),(1264,3383639),(1266,3416445),(1276,3383679),(1300,3416405),(1310,4612194978517433884692),(1330,3320765255823988736044),(1438,3514697),(1439,3547417),(1454,125357748035653),(1487,12987070831177568067609),(1488,86867257270295),(1503,85772108210197),(1550,563016480854884414),(1625,1711436585461653564),(1630,1711436585461653596),(1633,9445818447610508075117),(1716,1693419988264558665),(1750,99136086640974748669124625),(1836,14093875484396838723671),(1897,12544348975607361216585),(1946,1720439935150301243),(1949,10201538625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693024 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4400b80190279 0x256400683090006 0xc9c01d804a801b 0x152400f871704b6) (w 0x241bf89030392 0x4c4b4800112ce 0x3400384d10a36 0x4c187800f0006)) (q (w 0xa004c969001a 0x47c0154011827a 0x16086810f000a 0x240c5df81c902ad) (w 0x246c0f5803b000a 0x258c0ae862d04b6 0x13444b3895d0596 0x134418d8001000e))) (q (q (w 0x25a400085810dc2 0x3400180090026 0x36c264811a800b 0x259c3c786c712d6) (w 0x14268809f12ba 0x6a004c003001a 0x18544818b9f03aa 0x1a3400a89630b92)) (q (w 0xfcc2c086e10f1e 0x4c13c89670002 0x232c0e08068802b 0x4340cb87a91236) (w 0x1b844b2801b1206 0x1d44035800b0b02 0x4c00a80210c5e 0x145200ac96704f2)))) (q (q (q (w 0x134413c83f3000e 0x340028009002a 0x21044ac40058006 0x195c79a842114ca) (w 0x27e4428828b1966 0x1fbc60e85d313ca 0x189444c88971142 0x1bdc2c086e1127e)) (q (w 0xc01089690c7a 0x2302004c00f000a 0x29941ba82630d76 0x32cc32b8f350842) (w 0x27844fc88510516 0x1fbc60e85d313ca 0x189444c88971142 0x1bdc2c086e1127e))) (q (q (w 0x92006c9690c7a 0x2400ac1f90226 0x4400bc003000a 0x76119895c8037) (w 0x2400180190556 0x6c3848759002e 0x3a004c0050d0a 0x3e0028003002a)) (q (w 0x4c006c00d0041 0x3c00480050006 0x3e0028003002a 0x396412340118022) (w 0x22a406c89f911f2 0x2c451e8cbd01c6 0xdfc370812b11da 0x4e0008709000e))))) (q (q (q (q (w 0x240078011001a 0x4a006c003000a 0x240078011003a 0x2c4b28003000a) (w 0x94a001c961001a 0xb043c04005804e 0x7ac3aa81ef021a 0x1ce4661870e8013)) (q (w 0x3cec4b4400d8dee 0x244ac800309ee 0xa007c00302aa 0xf142dc4011811a) (w 0x1ffc09184a301a6 0x2cf40a9892f03f6 0x19c59f8a290e3e 0x232c45188991142))) (q (q (w 0x25740fa80ef0dde 0x13cc4ad806f011e 0xc010896b09d6 0x2572009c0b50db2) (w 0x5e001801589d6 0x27e41cb83690019 0x225c193849513ca 0x1bbc02b895b1132)) (q (w 0x4c00b854f0206 0x246c3aa81eb0372 0xc0aa80b51206 0x444b480210db2) (w 0x13dc1b1400d801e 0x344b480030222 0x13d44af400d92be 0xa006c003001a)))) (q (q (q (w 0x13cc4ad400f89ee 0x3400180210c56 0x257c00184f512d2 0x33c4b5400d92ce) (w 0xa008c4d10b4a 0x1b4c05b401389fe 0x2574029895a802f 0x3b4c24e40198556)) (q (w 0x20bc41a8a29117e 0x12942a584d50c92 0x25744ad83cb029e 0x3437080210556) (w 0x140c001401b8dee 0x169406480c711ce 0x76001800d09a2 0x51c26986150295))) (q (q (w 0x644ae8965074e 0x1404473801b089e 0x1d3c285850f01e6 0x842d2801d0016) (w 0x6e001800d0dc2 0x174a008c01112d1 0x1445385930cca 0x4440f580131236)) (q (w 0xc0aa80b50eaa 0x444b480010e12 0x3400d812d0006 0x24b40ce8822800b) (w 0x1dec5d087cf1332 0x194c4b580090222 0x4b40a18005091a 0x3437084d10b4a)))))) (q (q (q (q (w 0x1600d800302aa 0x25640888ba10031 0x142c287850111ce 0xc00d80050e9e) (w 0x8a002c00d0042 0x40868561002e 0x1600289668013 0x364af800f0081)) (q (w 0x257c00684f50005 0x257c0808002801b 0x13cc001400d801a 0x460838014801f) (w 0x252a006c00d12b1 0x36b429888cb03ea 0x3c4ad8b5d01be 0x1bbc44c88a1167a))) (q (q (w 0x1b644b5874500de 0x239c01080050c4a 0x40068003000e 0x2262003c0030166) (w 0x3c4ad8d690022 0x1400380030042 0x257c00180b30db2 0xa12006c741000f)) (q (w 0xc00384d10b4a 0x13fc004400f9e76 0x1bbc0bc890303de 0x1c3708003016a) (w 0x140108625001a 0x16943e7800f025a 0x2600384d10006 0xc004850112d1)))) (q (q (w 0x3e0048968801b 0xa008c13d000d 0x31c00788e70a1e 0xe04365844e8027) (w 0x16944b189650b92 0x2c00380050006 0x400680130022 0xc3af802e8023)) (q (w 0x312004c009000e 0x258c4b287530122 0x344ac895d025a 0x1694004800f0016) (w 0x4400380050006 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h58 h63 h64 h91 h108 h116 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2693024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R u1 Z3 1),(R u1 Z3 1)⟩,Z901,(R Z1842 u44 44),Z2636⟩,⟨⟨Z181,Z3825,Z181,Z181⟩,(R u21 Z1130 21),Z2034,(R (R Z2854 u117 117) u127 127)⟩,⟨⟨Z488,Z3944,Z488,Z488⟩,(R u28 Z1407 28),(R u108 Z2261 108),(R u121 Z3137 121)⟩,⟨⟨Z686,Z4104,Z686,Z686⟩,Z1608,(R u63 Z2388 63),Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,Z943,(R u37 Z1908 37),Z2656⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,Z1180,Z2063,(R Z2906 u116 116)⟩,⟨⟨Z509,Z3970,Z509,Z509⟩,(R u85 Z1490 85),(R u37 Z2278 37),Z3199⟩,⟨⟨Z747,Z4126,Z747,Z747⟩,Z1712,(R Z2432 u127 127),Z3449⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1036 u92 92),(R u37 Z1959 37),Z2766⟩,⟨⟨Z376,Z3886,Z376,Z376⟩,Z1217,(R (R Z2141 u44 44) u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z564 u91 91),Z4031,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1520,Z2341,(R u63 Z3237 63)⟩,⟨⟨Z784,Z4163,Z784,Z784⟩,(R Z1761 u97 97),(R u108 Z2478 108),Z3521⟩⟩,⟨⟨⟨Z154,Z3778,Z154,Z154⟩,(R u21 Z1080 21),(R u101 Z1999 101),(R Z2802 u117 117)⟩,⟨⟨Z455,Z3919,Z455,Z455⟩,(R u121 Z1271 121),(R u108 Z2198 108),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z612 u92 92),(R (R Z4056 u27 27) u91 91),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1545,Z2368,Z3319⟩,⟨Z810,Z1801,(R Z2567 u58 58),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,Z920,(R u108 Z1855 108),(R Z2643 u116 116)⟩,⟨⟨Z186,Z3829,Z186,Z186⟩,(R u21 Z1142 21),Z2045,Z2863⟩,⟨⟨Z495,Z3950,Z495,Z495⟩,(R u28 Z1411 28),(R u108 Z2265 108),Z3158⟩,⟨⟨Z714,Z4110,Z714,Z714⟩,(R Z1630 u64 64),(R u63 Z2392 63),Z3420⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,Z1931,Z2660⟩,⟨⟨(R Z323 u5 5),Z3873,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1194,(R u57 Z2074 57),(R Z2910 u116 116)⟩,⟨⟨Z521,Z3974,Z521,Z521⟩,Z1501,(R u101 Z2310 101),(R Z3206 u122 122)⟩,⟨⟨Z764,Z4134,Z764,Z764⟩,Z1727,Z2439,Z3471⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1970 37),Z2771⟩,⟨⟨Z403,Z3901,Z403,Z403⟩,Z1221,(R u108 Z2156 108),(R u121 Z2939 121)⟩,⟨⟨(R u28 Z571 28),Z4039,(R u28 Z571 28),(R u28 Z571 28)⟩,Z1530,Z2345,Z3304⟩,⟨Z790,Z1771,(R u57 Z2490 57),Z3545⟩⟩,⟨⟨⟨Z160,Z3786,Z160,Z160⟩,(R u85 Z1103 85),Z2016,(R u63 Z2811 63)⟩,⟨⟨Z466,Z3925,Z466,Z466⟩,Z1296,Z2222,(R u121 Z3039 121)⟩,⟨⟨Z648,(R (R Z4062 u27 27) u91 91),Z648,Z648⟩,Z1553,Z2374,Z3325⟩,⟨Z815,Z1811,(R (R Z2589 u116 116) u122 122),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3666,(R u1 Z37 1),(R u1 Z37 1)⟩,Z925,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2648⟩,⟨⟨Z191,Z3835,Z191,Z191⟩,(R u85 Z1158 85),Z2051,(R Z2881 u64 64)⟩,⟨⟨Z499,Z3954,Z499,Z499⟩,(R u28 (R Z1418 u27 27) 28),(R u108 Z2269 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z720,Z4115,Z720,Z720⟩,Z1647,Z2400,Z3428⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z988 u81 81) u91 91),(R u101 Z1935 101),Z2664⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,Z1201,(R u121 Z2100 121),(R u57 Z2921 57)⟩,⟨⟨(R Z536 u27 27),(R (R Z4018 u27 27) u91 91),(R Z536 u27 27),(R Z536 u27 27)⟩,Z1510,Z2329,(R u63 Z3225 63)⟩,⟨⟨Z774,Z4141,Z774,Z774⟩,(R Z1735 u33 33),(R (R Z2458 u44 44) u64 64),Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),Z1983,Z2790⟩,⟨⟨(R u1 Z408 1),Z3907,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1226,Z2170,(R u121 Z2943 121)⟩,⟨⟨(R u28 Z582 28),Z4043,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1537,Z2349,Z3308⟩,⟨Z796,Z1782,Z2541,Z3560⟩⟩,⟨⟨⟨Z173,Z3797,Z173,Z173⟩,(R u85 Z1107 85),Z2022,(R u63 Z2815 63)⟩,⟨⟨Z474,Z3931,Z474,Z474⟩,Z1319,(R u108 Z2253 108),(R u108 Z3084 108)⟩,⟨⟨(R Z668 u69 69),Z4069,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u63 Z1569 63),Z2378,Z3331⟩,⟨Z820,(R Z1817 u97 97),Z2594,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z930 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2652⟩,⟨⟨Z285,Z3859,Z285,Z285⟩,(R u85 Z1168 85),Z2057,Z2887⟩,⟨⟨Z503,Z3964,Z503,Z503⟩,(R u85 Z1481 85),(R u108 Z2273 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z727,Z4121,Z727,Z727⟩,(R Z1655 u92 92),Z2421,Z3439⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1012,(R u101 Z1939 101),Z2669⟩,⟨⟨(R Z349 u69 69),Z3882,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1213,Z2122,(R u57 Z2925 57)⟩,⟨⟨Z545,Z4025,Z545,Z545⟩,Z1516,Z2335,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z778,Z4150,Z778,Z778⟩,Z1754,(R u108 Z2468 108),Z3506⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,Z1076,(R u101 Z1995 101),Z2794⟩,⟨⟨(R u65 Z434 65),Z3914,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1231,(R Z2193 u44 44),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u108 Z600 108),(R (R Z4050 u27 27) u91 91),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1541,Z2358,(R Z3314 u127 127)⟩,⟨Z805,(R Z1791 u33 33),(R Z2562 u58 58),Z3569⟩⟩,⟨⟨⟨Z177,Z3820,Z177,Z177⟩,(R u85 Z1111 85),Z2028,Z2838⟩,⟨⟨Z478,Z3937,Z478,Z478⟩,(R Z1339 u122 122),(R u108 Z2257 108),(R u57 Z3111 57)⟩,⟨⟨Z674,Z4075,Z674,Z674⟩,Z1587,Z2383,Z3338⟩,⟨Z829,Z1824,Z2615,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,(R u1 Z5 1),(R u1 Z5 1)⟩,Z902,(R Z1843 u44 44),Z2639⟩,⟨⟨Z183,Z3826,Z183,Z183⟩,(R u21 Z1131 21),Z2035,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z489,(R (R Z3945 u27 27) u91 91),Z489,Z489⟩,(R u28 Z1408 28),(R u108 Z2262 108),(R u121 Z3138 121)⟩,⟨⟨Z697,Z4105,Z697,Z697⟩,Z1609,Z2389,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,Z955,(R u37 Z1910 37),Z2657⟩,⟨⟨(R Z296 u69 69),Z3864,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1182,Z2064,(R Z2907 u116 116)⟩,⟨⟨Z512,Z3971,Z512,Z512⟩,(R u85 Z1493 85),(R u37 Z2284 37),Z3200⟩,⟨⟨Z748,Z4129,Z748,Z748⟩,Z1723,(R Z2433 u127 127),Z3458⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1037 u92 92) u116 116),(R u37 Z1960 37),Z2767⟩,⟨⟨Z400,Z3895,Z400,Z400⟩,Z1218,(R Z2142 u58 58),(R u121 Z2935 121)⟩,⟨⟨Z565,(R (R Z4034 u27 27) u91 91),Z565,Z565⟩,Z1521,Z2342,Z3301⟩,⟨⟨Z786,Z4165,Z786,Z786⟩,(R Z1763 u97 97),(R u108 Z2480 108),Z3522⟩⟩,⟨⟨⟨Z156,Z3780,Z156,Z156⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R Z2803 u117 117)⟩,⟨⟨Z459,Z3922,Z459,Z459⟩,(R u121 Z1280 121),(R u108 Z2201 108),(R u57 Z3013 57)⟩,⟨⟨(R Z643 u5 5),(R (R Z4057 u27 27) u91 91),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1546,Z2369,Z3321⟩,⟨Z811,Z1808,Z2574,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R u108 Z1859 108),(R Z2644 u116 116)⟩,⟨⟨Z187,Z3830,Z187,Z187⟩,(R u21 Z1144 21),Z2047,Z2865⟩,⟨⟨Z496,Z3951,Z496,Z496⟩,(R u28 Z1412 28),(R u108 Z2266 108),Z3166⟩,⟨⟨Z715,Z4111,Z715,Z715⟩,Z1636,(R u63 Z2394 63),Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,(R u101 Z1932 101),Z2661⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,Z1196,(R u57 Z2076 57),(R Z2911 u116 116)⟩,⟨⟨Z525,Z3977,Z525,Z525⟩,Z1504,(R u101 Z2311 101),(R Z3207 u122 122)⟩,⟨⟨Z771,Z4137,Z771,Z771⟩,Z1728,Z2444,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1044 21),(R u37 Z1971 37),(R Z2776 u53 53)⟩,⟨⟨Z404,(R (R Z3902 u27 27) u91 91),Z404,Z404⟩,Z1222,(R u108 Z2158 108),(R u121 Z2940 121)⟩,⟨⟨(R u28 Z573 28),Z4040,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1532,Z2346,Z3305⟩,⟨Z792,Z1773,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3546⟩⟩,⟨⟨⟨Z161,Z3787,Z161,Z161⟩,(R u85 Z1104 85),Z2017,Z2812⟩,⟨⟨Z469,Z3928,Z469,Z469⟩,(R u28 Z1300 28),(R u108 Z2250 108),(R (R Z3050 u91 91) u127 127)⟩,⟨⟨Z650,(R (R Z4063 u27 27) u91 91),Z650,Z650⟩,(R u63 Z1557 63),Z2375,Z3326⟩,⟨Z816,(R Z1812 u97 97),(R (R Z2591 u116 116) u122 122),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,(R u101 Z1889 101),Z2649⟩,⟨⟨Z258,Z3840,Z258,Z258⟩,(R u85 Z1159 85),Z2053,(R Z2883 u64 64)⟩,⟨⟨Z500,Z3957,Z500,Z500⟩,(R u21 Z1449 21),(R u108 Z2270 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z721,Z4116,Z721,Z721⟩,Z1648,(R u63 Z2401 63),Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R u101 Z1936 101),Z2665⟩,⟨⟨Z335,Z3879,Z335,Z335⟩,Z1202,(R u121 Z2102 121),(R u57 Z2922 57)⟩,⟨⟨Z539,Z4019,Z539,Z539⟩,Z1511,Z2330,(R u63 Z3226 63)⟩,⟨⟨Z775,Z4144,Z775,Z775⟩,(R Z1737 u33 33),(R Z2459 u64 64),Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z2791⟩,⟨⟨(R u1 Z414 1),Z3908,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1227,Z2188,(R u121 Z2944 121)⟩,⟨⟨(R Z587 u44 44),Z4046,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1538,Z2351,Z3309⟩,⟨Z797,Z1785,Z2547,Z3563⟩⟩,⟨⟨⟨Z174,Z3810,Z174,Z174⟩,(R u85 Z1108 85),Z2023,(R u63 Z2823 63)⟩,⟨⟨Z475,Z3932,Z475,Z475⟩,(R (R Z1336 u92 92) u122 122),(R u108 Z2254 108),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z669 u69 69),Z4070,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u63 Z1573 63),Z2379,Z3333⟩,⟨Z822,Z1818,Z2600,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z932 u81 81),Z1905,Z2653⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,(R u85 Z1169 85),Z2058,Z2888⟩,⟨⟨Z504,(R (R Z3965 u27 27) u91 91),Z504,Z504⟩,(R u85 Z1482 85),(R u108 Z2274 108),Z3188⟩,⟨⟨Z730,Z4122,Z730,Z730⟩,Z1656,Z2426,Z3445⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1016,(R u101 Z1940 101),Z2753⟩,⟨⟨(R Z352 u69 69),Z3883,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1214,Z2135,(R u57 Z2926 57)⟩,⟨⟨Z547,Z4026,Z547,Z547⟩,Z1517,Z2336,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z779,Z4151,Z779,Z779⟩,Z1755,(R u108 Z2472 108),Z3515⟩⟩,⟨⟨⟨Z146,Z3774,Z146,Z146⟩,(R u21 Z1077 21),(R u101 Z1996 101),Z2796⟩,⟨⟨(R u65 Z437 65),Z3915,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1245 57),(R Z2194 u44 44),(R u57 Z3001 57)⟩,⟨⟨(R u108 Z604 108),(R (R Z4053 u27 27) u91 91),(R u108 Z604 108),(R u108 Z604 108)⟩,Z1542,Z2361,(R Z3315 u127 127)⟩,⟨Z806,Z1796,(R Z2563 u58 58),Z3570⟩⟩,⟨⟨⟨Z178,Z3821,Z178,Z178⟩,(R u85 Z1112 85),Z2029,Z2839⟩,⟨⟨Z479,Z3938,Z479,Z479⟩,(R (R Z1340 u92 92) u122 122),(R u108 Z2258 108),(R u57 Z3112 57)⟩,⟨⟨Z678,Z4076,Z678,Z678⟩,(R (R Z1601 u91 91) u127 127),(R u63 Z2385 63),Z3339⟩,⟨Z883,Z1830,Z2616,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3654,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z904 u17 17),(R Z1844 u44 44),(R Z2641 u116 116)⟩,⟨⟨Z184,Z3827,Z184,Z184⟩,(R u21 Z1133 21),Z2043,Z2859⟩,⟨⟨Z491,Z3946,Z491,Z491⟩,(R u28 Z1409 28),(R u108 Z2263 108),(R u121 Z3150 121)⟩,⟨⟨Z702,Z4106,Z702,Z702⟩,(R u28 Z1612 28),(R u63 Z2390 63),Z3399⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z957 u17 17) u27 27),(R u37 Z1911 37),Z2658⟩,⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1189,(R u57 Z2067 57),(R Z2908 u116 116)⟩,⟨⟨Z516,Z3972,Z516,Z516⟩,Z1496,Z2299,Z3204⟩,⟨⟨Z749,Z4130,Z749,Z749⟩,Z1724,Z2435,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3752,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1961 37),Z2768⟩,⟨⟨Z401,Z3896,Z401,Z401⟩,Z1219,(R (R Z2143 u44 44) u58 58),(R u121 Z2936 121)⟩,⟨⟨Z566,Z4035,Z566,Z566⟩,Z1527,Z2343,Z3302⟩,⟨Z787,Z1765,Z2485,Z3524⟩⟩,⟨⟨⟨Z157,Z3782,Z157,Z157⟩,(R u21 Z1083 21),Z2009,(R Z2804 u117 117)⟩,⟨⟨Z463,Z3923,Z463,Z463⟩,Z1288,(R u108 Z2202 108),(R u121 Z3027 121)⟩,⟨⟨Z645,(R (R Z4058 u27 27) u91 91),Z645,Z645⟩,Z1548,Z2371,Z3322⟩,⟨Z813,Z1809,Z2586,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3663,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z923,(R u108 Z1862 108),(R Z2645 u116 116)⟩,⟨⟨Z189,Z3831,Z189,Z189⟩,(R u85 Z1156 85),Z2049,Z2869⟩,⟨⟨Z497,Z3952,Z497,Z497⟩,(R u28 Z1413 28),(R u108 Z2267 108),Z3178⟩,⟨⟨Z718,Z4112,Z718,Z718⟩,Z1641,(R u63 Z2398 63),Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,Z981,(R u101 Z1933 101),Z2662⟩,⟨⟨Z332,Z3875,Z332,Z332⟩,Z1197,(R u57 Z2080 57),(R u57 Z2919 57)⟩,⟨⟨Z530,Z3978,Z530,Z530⟩,Z1506,(R u101 Z2317 101),(R Z3209 u122 122)⟩,⟨⟨Z772,Z4138,Z772,Z772⟩,Z1729,Z2450,Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1046 21),(R u37 Z1972 37),(R Z2777 u53 53)⟩,⟨⟨Z405,Z3903,Z405,Z405⟩,Z1223,Z2161,(R u121 Z2941 121)⟩,⟨⟨(R u28 Z577 28),Z4041,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1533,Z2347,Z3306⟩,⟨Z793,Z1774,(R u121 Z2516 121),Z3551⟩⟩,⟨⟨⟨Z162,Z3789,Z162,Z162⟩,(R u85 Z1105 85),Z2019,Z2813⟩,⟨⟨Z471,Z3929,Z471,Z471⟩,Z1305,(R u108 Z2251 108),Z3052⟩,⟨⟨Z656,Z4067,Z656,Z656⟩,(R u63 Z1562 63),Z2376,Z3327⟩,⟨Z817,(R Z1813 u97 97),(R Z2592 u122 122),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,Z927,(R u101 Z1891 101),Z2650⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,(R u85 Z1166 85),Z2054,(R Z2884 u64 64)⟩,⟨⟨Z501,Z3958,Z501,Z501⟩,(R u21 Z1458 21),(R u108 Z2271 108),(R Z3182 u64 64)⟩,⟨⟨Z723,Z4117,Z723,Z723⟩,(R Z1653 u92 92),(R u63 Z2402 63),Z3432⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,Z992,(R u101 Z1937 101),Z2666⟩,⟨⟨Z336,Z3880,Z336,Z336⟩,Z1203,(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨Z542,Z4022,Z542,Z542⟩,Z1513,Z2332,(R u63 Z3228 63)⟩,⟨⟨Z776,Z4145,Z776,Z776⟩,Z1750,(R (R Z2460 u44 44) u64 64),Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u101 Z1986 101),Z2792⟩,⟨⟨(R u1 Z417 1),Z3909,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1228,(R Z2191 u44 44),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u108 Z595 108),Z4047,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1539,Z2353,Z3310⟩,⟨Z798,(R Z1787 u33 33),Z2548,Z3564⟩⟩,⟨⟨⟨Z175,Z3816,Z175,Z175⟩,(R u85 Z1109 85),Z2025,(R u63 Z2824 63)⟩,⟨⟨Z476,Z3933,Z476,Z476⟩,(R (R Z1337 u92 92) u122 122),(R u108 Z2255 108),Z3105⟩,⟨⟨(R Z670 u69 69),Z4071,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1574 u27 27),Z2381,Z3335⟩,⟨Z823,Z1819,Z2606,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z934 u81 81),(R u37 Z1906 37),Z2654⟩,⟨⟨Z288,Z3861,Z288,Z288⟩,(R u85 Z1170 85),Z2059,Z2894⟩,⟨⟨Z505,Z3966,Z505,Z505⟩,(R u85 Z1487 85),(R u108 Z2275 108),Z3193⟩,⟨⟨Z736,Z4124,Z736,Z736⟩,(R Z1657 u92 92),(R Z2429 u127 127),Z3446⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,(R u101 Z1941 101),Z2764⟩,⟨⟨Z363,Z3884,Z363,Z363⟩,Z1215,(R (R Z2138 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨Z551,Z4027,Z551,Z551⟩,Z1518,Z2339,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z781,Z4152,Z781,Z781⟩,Z1758,(R u108 Z2473 108),Z3517⟩⟩,⟨⟨⟨Z150,Z3775,Z150,Z150⟩,(R u21 Z1078 21),(R u101 Z1997 101),Z2797⟩,⟨⟨(R u65 Z443 65),Z3916,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1256 u17 17) u27 27),(R Z2195 u44 44),(R u57 Z3002 57)⟩,⟨⟨(R u108 Z606 108),(R (R Z4054 u27 27) u91 91),(R u108 Z606 108),(R u108 Z606 108)⟩,Z1543,Z2365,Z3317⟩,⟨Z808,Z1797,(R Z2565 u58 58),Z3583⟩⟩,⟨⟨⟨Z179,Z3823,Z179,Z179⟩,Z1128,Z2030,Z2842⟩,⟨⟨Z480,Z3940,Z480,Z480⟩,(R u28 Z1405 28),(R u108 Z2259 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z683,Z4077,Z683,Z683⟩,(R (R Z1605 u91 91) u127 127),Z2386,Z3341⟩,⟨Z896,(R Z1839 u44 44),Z2618,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z906 u17 17),(R u108 Z1853 108),(R Z2642 u116 116)⟩,⟨⟨Z185,Z3828,Z185,Z185⟩,(R u21 Z1140 21),Z2044,Z2862⟩,⟨⟨Z492,Z3949,Z492,Z492⟩,(R u28 Z1410 28),(R u108 Z2264 108),(R (R Z3155 u117 117) u127 127)⟩,⟨⟨Z710,Z4107,Z710,Z710⟩,Z1614,Z2391,Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,Z968,(R u37 Z1913 37),Z2659⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,Z1191,(R u57 Z2070 57),Z2909⟩,⟨⟨Z519,Z3973,Z519,Z519⟩,Z1500,(R u101 Z2304 101),(R Z3205 u122 122)⟩,⟨⟨Z761,Z4133,Z761,Z761⟩,Z1726,Z2437,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1969 37),Z2770⟩,⟨⟨Z402,Z3897,Z402,Z402⟩,Z1220,(R u108 Z2154 108),(R u121 Z2938 121)⟩,⟨⟨(R u28 Z568 28),Z4038,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1529,Z2344,Z3303⟩,⟨Z789,Z1770,Z2488,Z3525⟩⟩,⟨⟨⟨Z159,Z3784,Z159,Z159⟩,(R u21 Z1085 21),Z2011,Z2806⟩,⟨⟨Z465,(R (R Z3924 u27 27) u91 91),Z465,Z465⟩,Z1294,(R u108 Z2205 108),(R u121 Z3028 121)⟩,⟨⟨Z647,(R (R Z4061 u27 27) u91 91),Z647,Z647⟩,Z1550,Z2372,Z3323⟩,⟨Z814,Z1810,(R (R Z2588 u116 116) u122 122),Z3612⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,Z924,(R Z1867 u116 116),Z2646⟩,⟨⟨Z190,Z3833,Z190,Z190⟩,(R u85 Z1157 85),Z2050,(R Z2880 u64 64)⟩,⟨⟨Z498,Z3953,Z498,Z498⟩,(R u28 Z1414 28),(R u108 Z2268 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z719,Z4114,Z719,Z719⟩,Z1646,(R u63 Z2399 63),Z3427⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z983 u81 81) u91 91),(R u101 Z1934 101),Z2663⟩,⟨⟨Z333,Z3876,Z333,Z333⟩,Z1200,(R u121 Z2093 121),(R u57 Z2920 57)⟩,⟨⟨(R Z533 u27 27),Z4017,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1507,Z2325,(R Z3210 u122 122)⟩,⟨⟨Z773,Z4139,Z773,Z773⟩,Z1732,(R (R Z2456 u44 44) u64 64),Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1974 37),(R Z2778 u53 53)⟩,⟨⟨Z406,Z3906,Z406,Z406⟩,Z1225,(R Z2168 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u28 Z579 28),Z4042,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1536,Z2348,Z3307⟩,⟨Z795,Z1775,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3557⟩⟩,⟨⟨⟨Z172,Z3791,Z172,Z172⟩,(R u85 Z1106 85),Z2020,(R u63 Z2814 63)⟩,⟨⟨Z472,Z3930,Z472,Z472⟩,(R Z1313 u58 58),(R u108 Z2252 108),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨Z657,Z4068,Z657,Z657⟩,(R u63 Z1563 63),Z2377,Z3328⟩,⟨Z819,(R Z1815 u97 97),(R (R Z2593 u116 116) u122 122),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3672,(R u1 Z41 1),(R u1 Z41 1)⟩,Z929,(R u101 Z1895 101),Z2651⟩,⟨⟨Z284,Z3858,Z284,Z284⟩,(R u85 Z1167 85),Z2056,(R Z2885 u64 64)⟩,⟨⟨Z502,Z3959,Z502,Z502⟩,(R u85 Z1475 85),(R u108 Z2272 108),(R Z3183 u58 58)⟩,⟨⟨Z724,Z4120,Z724,Z724⟩,(R Z1654 u92 92),Z2404,Z3436⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,(R u28 Z1000 28),(R u101 Z1938 101),Z2667⟩,⟨⟨Z344,Z3881,Z344,Z344⟩,Z1205,Z2117,(R u57 Z2924 57)⟩,⟨⟨Z543,Z4024,Z543,Z543⟩,Z1515,Z2333,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,Z1752,(R (R Z2461 u44 44) u64 64),Z3505⟩⟩,⟨⟨⟨Z139,Z3769,Z139,Z139⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1987 101),Z2793⟩,⟨⟨(R u1 Z420 1),Z3910,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1230,(R Z2192 u44 44),Z2999⟩,⟨⟨(R u108 Z598 108),Z4048,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1540,Z2354,(R Z3311 u127 127)⟩,⟨Z804,(R Z1788 u33 33),Z2553,Z3566⟩⟩,⟨⟨⟨Z176,Z3817,Z176,Z176⟩,(R u85 Z1110 85),Z2026,(R Z2829 u53 53)⟩,⟨⟨Z477,Z3936,Z477,Z477⟩,(R (R Z1338 u92 92) u122 122),(R u108 Z2256 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z671,Z4072,Z671,Z671⟩,Z1582,Z2382,Z3337⟩,⟨Z825,Z1821,Z2613,Z3635⟩⟩⟩,⟨⟨⟨⟨Z61,Z3694,Z61,Z61⟩,Z936,(R u37 Z1907 37),Z2655⟩,⟨⟨Z289,Z3862,Z289,Z289⟩,(R u85 Z1171 85),Z2062,Z2900⟩,⟨⟨Z507,Z3969,Z507,Z507⟩,(R u85 Z1488 85),Z2276,Z3198⟩,⟨⟨Z741,Z4125,Z741,Z741⟩,(R Z1658 u92 92),(R Z2431 u127 127),Z3447⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3742,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,Z1958,Z2765⟩,⟨⟨Z374,Z3885,Z374,Z374⟩,Z1216,(R (R Z2140 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z556,Z4030,Z556,Z556⟩,Z1519,Z2340,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z782,Z4162,Z782,Z782⟩,(R Z1760 u97 97),(R u108 Z2474 108),Z3519⟩⟩,⟨⟨⟨Z151,Z3776,Z151,Z151⟩,(R u21 Z1079 21),(R u101 Z1998 101),Z2799⟩,⟨⟨(R u65 Z449 65),Z3918,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1268 121),(R u108 Z2197 108),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u108 Z609 108),(R (R Z4055 u27 27) u91 91),(R u108 Z609 108),(R u108 Z609 108)⟩,Z1544,Z2367,Z3318⟩,⟨Z809,Z1799,(R Z2566 u58 58),Z3598⟩⟩,⟨⟨⟨Z180,Z3824,Z180,Z180⟩,Z1129,Z2031,Z2851⟩,⟨⟨Z486,Z3943,Z486,Z486⟩,(R u28 Z1406 28),(R u108 Z2260 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z684,Z4103,Z684,Z684⟩,Z1606,Z2387,Z3352⟩,⟨Z899,(R Z1840 u44 44),Z2619,Z3651⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
