import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2728312 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318121808009) (lf 15906611405) (lf 139104127525053)) (node (lf 7674638247921714299016) (lf 11879686289) (lf 139103322218715) (lf 86871082516496)) (node (lf 7895918115861830975622) (lf 9150449853405433594024) (lf 1062977070778040484) (lf 125357211287616)) (node (lf 123705863954589) (lf 106115691405471) (lf 130857723298000) (lf 123705863954589))) (node (node (lf 11074084997) (lf 4094042157) (lf 123709085573265) (lf 1148553160883421374)) (node (lf 29138736029701) (lf 12550824083) (lf 1826911) (lf 125354526933016)) (node (lf 828750302635262088) (lf 68723570860085) (lf 9076870068535266164902) (lf 138552827412566)) (node (lf 1351717) (lf 9371810785588751483038) (lf 2056403) (lf 1351717))) (node (node (lf 13355901063) (lf 7449485359) (lf 120960373522580) (lf 3227941)) (node (lf 10537312389) (lf 34088551858214) (lf 140202833862871) (lf 105563719991326)) (node (lf 121508719763613) (lf 139100906021045) (lf 1941613) (lf 121508719763613)) (node (lf 1026919682631049348) (lf 869299194036617376) (lf 17114783975) (lf 1026919682631049348))) (node (node (lf 756683911430455428) (lf 35737416605737) (lf 6376104027) (lf 3195211)) (node (lf 87421443301523) (lf 106115288719513) (lf 123709958095008) (lf 105565196386356)) (node (lf 8191210140627843104910) (lf 35738356244535) (lf 69826438291503) (lf 8191210140627843104910)) (node (lf 127004935774343) (lf 126458200121478) (lf 8389615675) (lf 127004935774343)))) (node (node (node (lf 1106053) (lf 6789194545579406164104) (lf 14027448519) (lf 1139548160517701820)) (node (lf 1543675923) (lf 7084346957107568115856) (lf 139103053766813) (lf 123154966773776)) (node (lf 144128933447761928) (lf 4501284810151336230938) (lf 1892455) (lf 139650862661696)) (node (lf 123705863954577) (lf 140200686117047) (lf 129757943038128) (lf 123705863954577))) (node (node (lf 13221666949) (lf 7315365933) (lf 14027432081) (lf 3227907)) (node (lf 99516071190675) (lf 522450545680990228) (lf 69825498701903) (lf 86871887822876)) (node (lf 102815008792731) (lf 68723839311925) (lf 57731273498665) (lf 138553498501216)) (node (lf 55528894341157) (lf 292768064666468384) (lf 1728691) (lf 55528894341157))) (node (node (lf 22541129293831) (lf 4228243471) (lf 52232641372183) (lf 3309863)) (node (lf 1237015) (lf 105015642742935) (lf 140202833862815) (lf 125354929586206)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 1639378441399271468) (lf 8117414157133615939724)) (node (lf 30239321546759) (lf 15369609413) (lf 16577781943) (lf 30239321546759))) (node (node (lf 112710479126669) (lf 11215841098488869093392) (lf 14832853147) (lf 3211615)) (node (lf 100615985504407) (lf 136901614297241) (lf 6913040483) (lf 125356405981236)) (node (lf 53328528793629) (lf 35738356211743) (lf 16040911023) (lf 53328528793629)) (node (lf 127005875298439) (lf 1794255) (lf 16980599003) (lf 127005875298439)))) (node (node (node (lf 1089541) (lf 8560118009301034123400) (lf 16040714439) (lf 69827176546398)) (node (lf 12013723795) (lf 3557187603) (lf 139103322218701) (lf 86871619387416)) (node (lf 101715094462601) (lf 12819325083) (lf 495453140528185382) (lf 1884262)) (node (lf 123705863938201) (lf 105015911309471) (lf 1007667) (lf 123705863938201))) (node (node (lf 4764917767) (lf 12684992677) (lf 1794259) (lf 3318163)) (node (lf 12147925139) (lf 103916265447573) (lf 69825364418639) (lf 1277980)) (node (lf 981886983818403986) (lf 33538661785629) (lf 128108608659625) (lf 138553766936676)) (node (lf 125905692598437) (lf 35738154827808) (lf 8121131061) (lf 125905692598437))) (node (node (lf 84122371432583) (lf 12819226791) (lf 1108007568553951382) (lf 3309867)) (node (lf 47832447000599) (lf 9076626847213796245654) (lf 122609976598687) (lf 139648580960286)) (node (lf 52229017165847) (lf 103915996946589) (lf 16980484301) (lf 52229017165847)) (node (lf 56628540137479) (lf 1630279) (lf 16712122600) (lf 56628540137479))) (node (node (lf 96216999387271) (lf 11879702697) (lf 1810525) (lf 3342701)) (node (lf 118209782161559) (lf 101716973658265) (lf 4280131071041755430948) (lf 123157516910646)) (node (lf 35736342732825) (lf 69823350956063) (lf 140203773452495) (lf 35736342732825)) (node (lf 1384489) (lf 7315497029) (lf 16846119099) (lf 1384489)))) (node (node (node (lf 4630683653) (lf 1532077) (lf 8781650092566125265038) (lf 1148555360443678942)) (node (lf 15944596496403) (lf 12550840499) (lf 14832738461) (lf 105563317338136)) (node (lf 720660063086346376) (lf 1548349) (lf 9076870068535266394310) (lf 123159664394326)) (node (lf 123708011454617) (lf 140200551833775) (lf 2023651) (lf 123708011454617))) (node (node (lf 13355786375) (lf 1433647) (lf 14698569875) (lf 3277079)) (node (lf 99516071190661) (lf 828761849185206420) (lf 123710025195735) (lf 126454307012636)) (node (lf 51131384602653) (lf 106115557187765) (lf 15638241449) (lf 139653412798566)) (node (lf 125906229502117) (lf 106115557105825) (lf 17114800375) (lf 125906229502117))) (node (node (lf 92918464454789) (lf 16040583343) (lf 8120967255) (lf 3293509)) (node (lf 47832447049751) (lf 101717107974313) (lf 436900847076114464) (lf 123156577386536)) (node (lf 105014032031887) (lf 7084401006900703232156) (lf 139104127590573) (lf 105014032031887)) (node (lf 96218610196615) (lf 127007486173319) (lf 16712007864) (lf 96218610196615))) (node (node (lf 113810124955783) (lf 106114751766697) (lf 68725987057693) (lf 3252619)) (node (lf 100615985488007) (lf 136902151184553) (lf 130307766132901) (lf 139650191573046)) (node (lf 53330676293657) (lf 34638307647519) (lf 16040960177) (lf 53330676293657)) (node (lf 468400752277372936) (lf 15906513101) (lf 563017031416119356) (lf 468400752277372936))))) (node (node (node (node (lf 155653) (lf 128104447385737) (lf 1695823) (lf 139105000063196)) (node (lf 7674638256168252850316) (lf 12953460905) (lf 123709890977949) (lf 98965710602256)) (node (lf 7896026205551422750854) (lf 9150449853405433495704) (lf 1044961022799544484) (lf 126456722931776)) (node (lf 88521357598865) (lf 140200686117051) (lf 130857723297968) (lf 88521357598865))) (node (node (lf 13221568645) (lf 7315267629) (lf 14027448465) (lf 9408965512754617893054)) (node (lf 29139004465157) (lf 1482805) (lf 69825498701915) (lf 136349643374616)) (node (lf 32437673631771) (lf 68723570860061) (lf 9076870067985174806694) (lf 139652339056726)) (node (lf 29140078370853) (lf 9371806279240076607646) (lf 2056371) (lf 29140078370853))) (node (node (lf 13356032135) (lf 4228243495) (lf 14765555860) (lf 3309861)) (node (lf 12147990677) (lf 34088551858198) (lf 123710025162911) (lf 1294366)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 68726792429645) (lf 6936696433977169445004)) (node (lf 1368103) (lf 869298094524989600) (lf 17114783959) (lf 1368103))) (node (node (lf 86321394720901) (lf 26941055115281) (lf 6376087635) (lf 3293515)) (node (lf 100615582834835) (lf 136902151184567) (lf 1013431976714698912) (lf 1474612)) (node (lf 8191210140627843072142) (lf 35738356244511) (lf 1648378493358686254) (lf 8191210140627843072142)) (node (lf 100617059360903) (lf 181425459019852) (lf 8523833435) (lf 100617059360903)))) (node (node (node (lf 1204357) (lf 8560118009301034123428) (lf 14966989007) (lf 139104060407996)) (node (lf 10134659219) (lf 1466419) (lf 15101305037) (lf 125353990062096)) (node (lf 88520954929301) (lf 12819341499) (lf 495453140528414790) (lf 1753174)) (node (lf 123708011454623) (lf 106115691307167) (lf 1007733) (lf 123708011454623))) (node (node (lf 13221798021) (lf 11879686309) (lf 15101206673) (lf 3252619)) (node (lf 10268876947) (lf 522446697188851732) (lf 69825498701855) (lf 98966515908636)) (node (lf 837756402579759250) (lf 35738221912093) (lf 66527500754985) (lf 139653010145376)) (node (lf 55528894275589) (lf 35738289143856) (lf 1126035161941164210) (lf 55528894275589))) (node (node (lf 13745036271621) (lf 4058562945784431820814) (lf 122609976533143) (lf 3162411)) (node (lf 30238247673875) (lf 7010591510958326464662) (lf 140202699612375) (lf 126454441230366)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 16980484325) (lf 8117414157133615890572)) (node (lf 56628540153895) (lf 13758931077) (lf 16577650871) (lf 56628540153895))) (node (node (lf 112711552868493) (lf 11215908654132681342992) (lf 16846151899) (lf 3244383)) (node (lf 118208171548823) (lf 106115288703145) (lf 15504023779) (lf 105565330604086)) (node (lf 35736342749209) (lf 69823350956087) (lf 17114718415) (lf 35736342749209)) (node (lf 819750800968704134) (lf 14631420108) (lf 16980598971) (lf 819750800968704134)))) (node (node (node (lf 1409359877) (lf 8560118009301034107016) (lf 13893165199) (lf 69827176546366)) (node (lf 14161207443) (lf 3959873587) (lf 123709890863261) (lf 92369177608216)) (node (lf 88520954912905) (lf 12550824091) (lf 131407277777095) (lf 2031736)) (node (lf 123708011454621) (lf 140200551866551) (lf 811059) (lf 123708011454621))) (node (node (lf 4765048839) (lf 15906218149) (lf 1728659) (lf 3350935)) (node (lf 86321931657349) (lf 103915996881045) (lf 69825364418591) (lf 117658213859356)) (node (lf 981886983952621714) (lf 68723570810925) (lf 16712016103) (lf 139653278580836)) (node (lf 99517145063557) (lf 106115691421857) (lf 8389566565) (lf 99517145063557))) (node (node (lf 92918464454791) (lf 11745419407) (lf 1108003719927611542) (lf 3326251)) (node (lf 30238650327059) (lf 9076653869361651826838) (lf 140202699579551) (lf 105564391079976)) (node (lf 3468267126628559306766) (lf 139100905971885) (lf 16980484269) (lf 3468267126628559306766)) (node (lf 10846928735012546469894) (lf 1468220762757849094) (lf 136905708339384) (lf 10846928735012546469894))) (node (node (lf 113809185431687) (lf 106114751783057) (lf 68725987057755) (lf 3211631)) (node (lf 100615985488019) (lf 136901614280873) (lf 4280113054993776934948) (lf 126456051843126)) (node (lf 35736342732817) (lf 34638576148511) (lf 140203773452463) (lf 35736342732817)) (node (lf 26940786663461) (lf 7315628109) (lf 1144052860663316666) (lf 26940786663461)))) (node (node (node (lf 4630814725) (lf 1532079) (lf 1712209) (lf 1148555360443678910)) (node (lf 29138736029715) (lf 12148170899) (lf 16980353181) (lf 1245208)) (node (lf 828750302635278484) (lf 35738222026805) (lf 9076870068535266394278) (lf 125358687682646)) (node (lf 123708011454609) (lf 140200551833759) (lf 2023635) (lf 123708011454609))) (node (node (lf 11208351879) (lf 3288719399) (lf 14765670596) (lf 3293463)) (node (lf 10268876933) (lf 846776247694688404) (lf 140202833862875) (lf 138548935098396)) (node (lf 88521223397525) (lf 106115557187741) (lf 136904835899561) (lf 139654620758136)) (node (lf 125906229436549) (lf 869299194305118384) (lf 16712130791) (lf 125906229436549))) (node (node (lf 92919001325701) (lf 1450033) (lf 6510272537) (lf 3227975)) (node (lf 47832446984199) (lf 101717107974297) (lf 123709890896033) (lf 125355600674856)) (node (lf 122608365592727) (lf 9298023808194401632412) (lf 1135037413527748780) (lf 122608365592727)) (node (lf 127005338443943) (lf 127008023044231) (lf 2056315) (lf 127005338443943))) (node (node (lf 783713206245908614) (lf 11879686313) (lf 68725718491165) (lf 3187075)) (node (lf 118209782210711) (lf 136902151184537) (lf 128108474179749) (lf 1572928)) (node (lf 53330676293649) (lf 69823216672815) (lf 15906709681) (lf 53330676293649)) (node (lf 468400752277356552) (lf 14832738501) (lf 563017031415988284) (lf 468400752277356552))))) (node (node (node (node (lf 155655) (lf 128104984289417) (lf 6375989319) (lf 139105000063164)) (node (lf 7674638256168252850312) (lf 11879653521) (lf 16980353243) (lf 1179664)) (node (lf 1253401) (lf 4228358203) (lf 1062975421309026468) (lf 136352327729216)) (node (lf 106113677910169) (lf 106115691372719) (lf 130857723101360) (lf 106113677910169))) (node (node (lf 13221601413) (lf 4094009381) (lf 15101206733) (lf 3162371)) (node (lf 10182728842672787832836) (lf 270245118056103956) (lf 69825498701911) (lf 138548666662936)) (node (lf 10404369013426366930962) (lf 35738221977645) (lf 1908841) (lf 125359358771296)) (node (lf 29139809902597) (lf 1581121) (lf 1859795) (lf 29139809902597))) (node (node (lf 7305658333200028598407) (lf 3154436111) (lf 1761367) (lf 3211559)) (node (lf 12147925125) (lf 30239925518358) (lf 140202833862863) (lf 117658348077086)) (node (lf 8117288054694580748428) (lf 106115557138605) (lf 68726792429613) (lf 8117288054694580748428)) (node (lf 30239724216359) (lf 1613893) (lf 17114783927) (lf 30239724216359))) (node (node (lf 95117487743109) (lf 35737416605713) (lf 14967087323) (lf 3342667)) (node (lf 118207768879251) (lf 101717107875993) (lf 123709957996704) (lf 117659824472116)) (node (lf 1318945) (lf 69823350956091) (lf 17114718439) (lf 1318945)) (node (lf 127005875364007) (lf 1695949) (lf 8523833403) (lf 127005875364007)))) (node (node (node (lf 1204359) (lf 8560081976655523119240) (lf 16040730831) (lf 2089087)) (node (lf 10403094675) (lf 3691421747) (lf 16980386013) (lf 139647641436176)) (node (lf 88520954929289) (lf 12685107379) (lf 495453140528414758) (lf 1835104)) (node (lf 88521223381137) (lf 140200686117039) (lf 958515) (lf 88521223381137))) (node (node (lf 1105927) (lf 12685025453) (lf 1008921229322190992) (lf 3260675)) (node (lf 99516339626131) (lf 522450545680875540) (lf 69825364451415) (lf 100066027552796)) (node (lf 981871590655615122) (lf 68723839311917) (lf 66527500738601) (lf 126459138850916)) (node (lf 10773348923201055662084) (lf 35738289143840) (lf 8389599349) (lf 10773348923201055662084))) (node (node (lf 22541129293829) (lf 11879702695) (lf 1108007568553951430) (lf 3195179)) (node (lf 30238650343447) (lf 9076653869361651925158) (lf 122610245099679) (lf 136350046027806)) (node (lf 1302559) (lf 139101174472877) (lf 15906676941) (lf 1302559)) (node (lf 56627600613383) (lf 15369543813) (lf 2039929) (lf 56627600613383))) (node (node (lf 918828892453707908) (lf 106114751783081) (lf 16846119067) (lf 3318163)) (node (lf 100615582834823) (lf 106115288703129) (lf 15436906723) (lf 1490998)) (node (lf 35736342749201) (lf 35738356146207) (lf 17114718383) (lf 35736342749201)) (node (lf 1035923583082487942) (lf 1679437) (lf 17114816731) (lf 1035923583082487942)))) (node (node (node (lf 2483101701) (lf 163831125229612) (lf 16040845519) (lf 69827176415294)) (node (lf 7748434236364146507923) (lf 3691405331) (lf 139103322218653) (lf 98966247473176)) (node (lf 101715631349909) (lf 16845856923) (lf 131407277777063) (lf 2064508)) (node (lf 106113677861009) (lf 140200551866527) (lf 549502932790951986) (lf 106113677861009))) (node (node (lf 10134560903) (lf 12684992653) (lf 14698602707) (lf 3178773)) (node (lf 99516339658901) (lf 846777897163571364) (lf 69825364353055) (lf 123155772080156)) (node (lf 1286173) (lf 68723570810909) (lf 15638257833) (lf 136354877866086)) (node (lf 125906229469349) (lf 106115691323553) (lf 8389566517) (lf 125906229469349))) (node (node (lf 92919001325703) (lf 16040452263) (lf 1108007568553853078) (lf 3178801)) (node (lf 47832446984211) (lf 9076653868811560468630) (lf 9371954918371161129118) (lf 1376296)) (node (lf 105014166282391) (lf 139100905971869) (lf 15906480301) (lf 105014166282391)) (node (lf 10847144907794660253702) (lf 127008023109831) (lf 16712122552) (lf 10847144907794660253702))) (node (node (lf 96217938927759) (lf 12953460911) (lf 68725718605853) (lf 3285391)) (node (lf 118208171532435) (lf 136901614280857) (lf 4280131071041755185188) (lf 136351656640566)) (node (lf 53330676293661) (lf 69823216705591) (lf 131407143362735) (lf 53330676293661)) (node (lf 468400752277372964) (lf 14027432133) (lf 2072701) (lf 468400752277372964)))) (node (node (node (lf 9463472261) (lf 12483674284) (lf 53331750395921) (lf 1148555360443547838)) (node (lf 29139004465171) (lf 12550856883) (lf 139103053652125) (lf 117657945423896)) (node (lf 828746454143238280) (lf 68723839311931) (lf 8781695141208057757862) (lf 126458199326806)) (node (lf 7084274890716363292816) (lf 140200551768223) (lf 2023603) (lf 7084274890716363292816))) (node (node (lf 13355835527) (lf 4228259887) (lf 14765670548) (lf 3244315)) (node (lf 12147957909) (lf 846777897163456660) (lf 123710025195679) (lf 139648446742556)) (node (lf 103914386186381) (lf 139101174472891) (lf 16712016041) (lf 139654889193596)) (node (lf 810742502202318980) (lf 869299194305118368) (lf 16712130775) (lf 810742502202318980))) (node (node (lf 92919001391241) (lf 35737416622121) (lf 8120885273) (lf 3293511)) (node (lf 84023517438318590189256710) (lf 136901614297269) (lf 123709958095056) (lf 126455112319016)) (node (lf 8191075032088930599054) (lf 9298010295745849426076) (lf 1957999) (lf 8191075032088930599054)) (node (lf 100616656707719) (lf 117661570228358) (lf 8523849851) (lf 100616656707719))) (node (node (lf 927837191354310790) (lf 106114751766673) (lf 12839366271999406604316) (lf 3219847)) (node (lf 118209782145159) (lf 136901614182553) (lf 130307497435301) (lf 117660629778496)) (node (lf 88521357631641) (lf 69823216672799) (lf 15906513073) (lf 88521357631641)) (node (lf 92919941079177) (lf 15906480325) (lf 563017030879117372) (lf 92919941079177))))) (node (node (node (node (lf 141838207991812) (lf 128105521160329) (lf 7449862223) (lf 139104999932092)) (node (lf 1204243) (lf 12953460881) (lf 14832853149) (lf 117657408552976)) (node (lf 18143619768341) (lf 4094124083) (lf 1062977070777794724) (lf 138551351017536)) (node (lf 123705863954585) (lf 106115691372703) (lf 130857454665904) (lf 123705863954585))) (node (node (lf 11074183301) (lf 7315234853) (lf 123709085556881) (lf 3187075)) (node (lf 86321931657363) (lf 522450545680990244) (lf 53332690001951) (lf 139648178307096)) (node (lf 87421711769747) (lf 35738221977629) (lf 66527500755045) (lf 126458870415456)) (node (lf 55528894308389) (lf 35738221944865) (lf 1859763) (lf 55528894308389))) (node (node (lf 13745036271623) (lf 7449468967) (lf 6376054807) (lf 3227943)) (node (lf 6641530511650192507012) (lf 34088551759894) (lf 123710025097375) (lf 123155906297886)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 1639370194458083372) (lf 8117414157133615939732)) (node (lf 56628003282983) (lf 178125984538628) (lf 16577781975) (lf 56628003282983))) (node (node (lf 95118293082253) (lf 35737416572945) (lf 16846135515) (lf 3178845)) (node (lf 87421443301511) (lf 136901614297257) (lf 123709823778976) (lf 123157382692916)) (node (lf 35736342749213) (lf 35738356211759) (lf 16040911055) (lf 35736342749213)) (node (lf 127005338427527) (lf 1794253) (lf 17114833147) (lf 127005338427527)))) (node (node (node (lf 9798992004) (lf 8560118005452542083208) (lf 14966972615) (lf 69827243663423)) (node (lf 12013707411) (lf 3959857203) (lf 15101304989) (lf 85772107743256)) (node (lf 101715631349911) (lf 12685107355) (lf 468430992672604198) (lf 1867876)) (node (lf 106113677893785) (lf 140200686117023) (lf 1007715) (lf 106113677893785))) (node (node (lf 2617434119) (lf 15906250925) (lf 1761491) (lf 3293443)) (node (lf 10537312403) (lf 103916265447589) (lf 69825364451359) (lf 105563585773596)) (node (lf 981886983952629915) (lf 68723839311901) (lf 15638257893) (lf 136354743648356)) (node (lf 99517413531813) (lf 35738289045536) (lf 8121131109) (lf 99517413531813))) (node (node (lf 22541666230281) (lf 12819243183) (lf 999917328870719638) (lf 3244331)) (node (lf 30238247673863) (lf 9076653869361651925142) (lf 140202699579599) (lf 138549069316126)) (node (lf 52229017165851) (lf 139101174472861) (lf 15906676909) (lf 52229017165851)) (node (lf 56628540203047) (lf 125358017388676) (lf 136905775456441) (lf 56628540203047))) (node (node (lf 87420906365063) (lf 97318524493969) (lf 9224371956933029675162) (lf 3178861)) (node (lf 118207768879239) (lf 136902151184565) (lf 4280131071041755430980) (lf 117659958689846)) (node (lf 53330676293663) (lf 69823350956079) (lf 16040714415) (lf 53330676293663)) (node (lf 1035927981531652230) (lf 6241755205) (lf 17114816699) (lf 1035927981531652230)))) (node (node (node (lf 2483200005) (lf 1433773) (lf 14966972559) (lf 69826371108926)) (node (lf 1220629) (lf 12282405043) (lf 16980353229) (lf 100065759117336)) (node (lf 6789122479188201341064) (lf 9224227824150620029082) (lf 128108608413863) (lf 2080894)) (node (lf 123705863905425) (lf 105015642808479) (lf 2056439) (lf 123705863905425))) (node (node (lf 11208302727) (lf 15906349229) (lf 14430134419) (lf 3227927)) (node (lf 10537345173) (lf 846777897163571348) (lf 105784551419033653416149022) (lf 125354795368476)) (node (lf 51129505521685) (lf 68723570745373) (lf 16712016101) (lf 138553901154406)) (node (lf 125905424130181) (lf 106115557171361) (lf 7852564533) (lf 125905424130181))) (node (node (lf 84122371432581) (lf 12819226767) (lf 9076798001593970114710) (lf 3211569)) (node (lf 30238650327047) (lf 106115288719541) (lf 1843297) (lf 117659019165736)) (node (lf 122608365609119) (lf 139100905906333) (lf 139104127590605) (lf 122608365609119)) (node (lf 100617059377319) (lf 118211393151111) (lf 136905708339384) (lf 100617059377319))) (node (node (lf 113810124972175) (lf 11879702673) (lf 68725987057741) (lf 3342703)) (node (lf 118209782145171) (lf 106115288604825) (lf 130307766132933) (lf 138550679928886)) (node (lf 35736342700049) (lf 69823216705567) (lf 1144045712428351662) (lf 35736342700049)) (node (lf 468396903785332744) (lf 14832771277) (lf 563017031416119388) (lf 468396903785332744)))) (node (node (node (lf 10000343173) (lf 3288703013) (lf 15101206735) (lf 1148555359906676926)) (node (lf 29139004497941) (lf 12282388627) (lf 9298167940976811278492) (lf 123155503644696)) (node (lf 828750302635278472) (lf 33539064504349) (lf 9076843046387410583718) (lf 136353804124246)) (node (lf 8265006124671624773776) (lf 7084410014100092207262) (lf 2056419) (lf 8265006124671624773776))) (node (node (lf 11208417415) (lf 3288719375) (lf 14094467220) (lf 3178789)) (node (lf 99516339626117) (lf 1499191) (lf 123710025162959) (lf 100066161770526)) (node (lf 103914654638229) (lf 103916399665309) (lf 1117020816129425576) (lf 103914654638229)) (node (lf 1026915284316102788) (lf 869299194305052832) (lf 16712130743) (lf 1026915284316102788))) (node (node (lf 684626317392527492) (lf 35737416622097) (lf 8120967193) (lf 3162443)) (node (lf 84023517546408279781031942) (lf 106115288719529) (lf 1013431976714698912) (lf 139649252048936)) (node (lf 8191210140627843104918) (lf 1564735) (lf 69826438291535) (lf 8191210140627843104918)) (node (lf 127005875314855) (lf 126457663250566) (lf 8389615707) (lf 127005875314855))) (node (node (lf 7674566190327676371080) (lf 12953460909) (lf 15101305051) (lf 85771570872336)) (node (lf 6715326495144419672198) (lf 7084382990303170461848) (lf 1062977070778040516) (lf 123158187999296)) (node (lf 88521357631633) (lf 106115691405495) (lf 15638077617) (lf 88521357631633)) (node (lf 128104447402149) (lf 13758931085) (lf 563013732344234044) (lf 128104447402149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cfe0b383690759 0xb4a3a0c057001d 0xb3a165c2cb0b3a 0x177430a42d3852e) (w 0x8723a2c37d0e87 0xada1c1c383071a 0x133c226474785da 0x164c16247498b86)) (q (w 0x12ac3a2474b8a1e 0xdec0e282c08e9b 0x18fc32781ad042a 0x189431486270c56) (w 0x169c28d474f800e 0x1cc04047518b3a 0x1862039c3eb00da 0xf3a3a9c59b0b42))) (q (q (w 0x10ec21e854b0052 0x1d5621885e90c06 0x23609d808d0255 0x5140a5830f0265) (w 0x18542c882c28277 0x131c25e83ea828b 0x1d662d0843c8eaf 0xa34161475b8c06)) (q (w 0x180a3afc0d90ebb 0x170c22847618bce 0x17ea3b2c0eb0ec7 0x39c00747678bba) (w 0x166c22a476981c2 0x27c154444f889e 0x1dae2cb860288ab 0x8723b6c187023d)))) (q (q (q (w 0x47a1c0c3810716 0x179c303438b830a 0x1dc605e843c8edf 0x1dce2ea85b90e2d) (w 0x1b1a330c67d0cc1 0x47c3bac199030a 0xe7410e477785ee 0x1b643bb86fe8ef3)) (q (w 0x6640c386c08eef 0xb3a3bbc11f0eee 0x130c228477b8b96 0x1dfe2f386048efb) (w 0x1aa23c0c36b0c29 0x2f43554783831e 0x1e162ce82b68d57 0xb0213cc2790439))) (q (q (w 0xaaa122c249048a 0x16341524249851a 0x2f437142a5855a 0x16362a5860a855b) (w 0x198a318c6310c75 0x8541f186510cda 0xd342b6821c8c77 0x16f42ea4663867a)) (q (w 0x1e262df85d48f0f 0x1e2e058829b056d 0x181a3c6c0b1001d 0xc64303478f8692) (w 0x85431986528f23 0x194e217843c8c67 0xb2a3c9c5c5059d 0x164c279479583ba))))) (q (q (q (q (w 0x1e661aa86068f2f 0x8723cdc5530439 0x134c3b2479d8bd6 0x1e7e0be81188ecb) (w 0x92231bc6790c6d 0x2dc35542498b62 0x1e8624d843c8d57 0x1266243849907d5)) (q (w 0x182a3d1c22b0439 0x127624e87a58aa2 0x8723d3c1d70595 0x66437047a98726) (w 0x63c37f46e18dce 0x5f436347ab8322 0x150430547ad8322 0x1ec60c881188f5f))) (q (q (w 0x113a3d9c3270d61 0x178c30a47b58986 0x166c2d482d08f6f 0x1eee24884dc8f73) (w 0x1752328c6510429 0x9441d147bd8b72 0x10442bb47bf8616 0x1f0e1fd83ea8f83)) (q (w 0x3a3e2c2830781 0x4823e3c0ef01ca 0x1b123e4c18f016a 0xb423e5c7c70ed2) (w 0x38c00747cd8b96 0xc9c15447cf81da 0x11e419a85fa8fa3 0x1f5614682a88fa7)))) (q (q (q (w 0x1e3637180c50f19 0x3a3ebc4790bf5 0xec23ecc0bb0156 0x17ea3edc25b02ca) (w 0xdac16047dd88e2 0x1f5e19787d68fbf 0x1f8605980a7001d 0x16aa3f1c0b30241)) (q (w 0x22c00745f18be2 0xf8c33086728fcb 0x1e023f3c5630ce7 0xdc41d747818b22) (w 0x1fae2f386188fd3 0x1c32786790c51 0x1fbe1a9821c8fdb 0x1fba3f8c4710881))) (q (q (w 0xa3415347ef8682 0x1fd614682c08fe7 0xd0e1a183570439 0xadc1c882310439) (w 0x1fde14b82d30572 0x8723fcc1a703e9 0xdac3fa47fb853a 0x1ffe1bf83bc8ffb)) (q (w 0x160c204855507d5 0x8bc2c048018b0e 0x16042ad88038b0e 0x201e2f7821c900b) (w 0x18a63158629000d 0x160c2c383f90ab5 0x2026094815e8c57 0x17da405c4350be1)))))) (q (q (q (q (q (w 0x1fec16743f187e2 0xa5c15a480d83ca 0x20460ed821c901f 0x8523f6c7ed0429) (w 0x164c160464f8c9e 0x205619c821c9027 0x205e1a8833f0439 0x140240cc231056d)) (q (w 0x334163481b8ab2 0x207e2c88614903b 0x189400348218fbe 0xdf440e46258c4e) (w 0x20761b482c68c4f 0xb12411c5e70c35 0x11c421e4825851a 0x12141f54827812e))) (q (q (w 0x20ae1e685029053 0x17ea416c2dd0bad 0x20c6154882f8b22 0xb3a419c5b50551) (w 0xa0404148358516 0x20e61e68442906f 0x20ee15480970881 0x20f6219829f0b55)) (q (w 0x1fa1cac3950c45 0x32408b483f80ae 0x210617485d6822f 0x1fd2421c2fd0bb1) (w 0x10bc228484586d2 0xc5418985aa908f 0xc561b886148627 0x19861f186610cd1)))) (q (q (q (w 0xe52334c063107d 0xcd435743958bde 0x20561a28814907f 0x110a424c23106b5) (w 0x102426f484b878a 0x213e217843e909b 0x13c218ac4b30629 0x160a428c2ab0b26)) (q (w 0x1f2429c58707f2 0x9cc40a407d84a6 0xad242ac3c1077a 0x165c2ce860509f2) (w 0xad227cc5d90baa 0x8bc30285a30456 0x85c10c83a08457 0x2c004810090af))) (q (q (w 0x216625f844c8203 0x216e21a84b90899 0x172c07b843708a5 0x217e07b800e90bb) (w 0x872430c04f0d09 0xad219dc33b0696 0xd2e10c8299037e 0x218e020804305a1)) (q (w 0x21962af85610c75 0xb3c431825103d9 0x219e078845305a2 0x2e409080210571) (w 0x21ae259874490d3 0xcea436c2750781 0x21be1e083c3070a 0x9d410e833b0ffd))))) (q (q (q (q (w 0x18123ffc86f04fe 0x9fc1c048718a82 0x1392439c3bd0786 0x130c2724875883e) (w 0x107c25f84e490ef 0x12e424184e090f3 0x186c28a82cc90f7 0x145c16845158712)) (q (w 0x46a28bc0f108a6 0x176243ec11f003e 0xc2c424487f8a66 0x872424c2b9056e) (w 0xf0c1bf838504fe 0x16b43b34881877a 0x22161bf821c9107 0xb32443c129062d))) (q (q (w 0xaf2444c5c50712 0x1c42445c01f0042 0x152c302488d8a56 0x1e8e12787a2911f) (w 0x1e8a448c0390a3d 0xf0c15b82bd0532 0x225605e843e9127 0x225244bc5a70571)) (q (w 0x9d440a4899885e 0x22760f482d09137 0xf0c1e083851029 0x228603a8162913f) (w 0x1ea2451c30b0741 0x86c1ad47a98732 0x229e0dd82b8914b 0xb42454c2550599)))) (q (q (q (w 0x22ae14b82d304a2 0x1432456c5410b09 0x22ac45148af89d2 0x206415c42d385a6) (w 0x228e26087629033 0x22c600580090205 0xb4a459c4e90a1d 0xa5c15b88ab0fee)) (q (w 0x22d6403861a85a7 0x22de0c583810781 0x87245cc48d0879 0xd7245dc34d067a) (w 0x186a45ec2170436 0x13ac28c48bf8b46 0x230e011843e9183 0x23162cd80bb0242))) (q (q (w 0xc52463c5dd0c25 0xcbc35648c98bba 0x15b440348cb8dee 0x1ae2466c6210c3a) (w 0x1ac2467c737065e 0x2332468c715065e 0x17042b283950ef2 0x227c44d88808ef3)) (q (w 0xd1413f83c2913f 0x180c2cf850491a7 0xd2444983bc91ab 0x187c2cb86209127) (w 0xa5c14d81028c3f 0x235e25987428c43 0x174201dc03b00f9 0x16fc416407d8b7a))))))) (q (q (q (q (q (q (w 0x1f2617687c8905b 0x2072334c18d0cd1 0xd4c115481d81b2 0x20362e4880c8457) (w 0x145228bc5c70a2d 0x22ac3fb45158b8a 0x18be31780068fef 0x852003c62d000d)) (q (w 0x193410a462d8c96 0x192e32f83e2842b 0x18b21f1c66507c5 0x19ec325462d8cf6) (w 0x85633e82148c97 0x191a320c6790c81 0x19e432d46478cf2 0x1e33a80068c9b))) (q (q (w 0x197232cc66d0cb1 0x19b4317465b8cda 0x197640682ca8c5f 0x219a32fc3e70ea9) (w 0x2403946658b96 0x19b60d3885080e7 0x19d63a9856b07d5 0x16942ff85410a09)) (q (w 0x19e6221843f08e2 0x13d233dc3690ebd 0x1e5c15344f5834e 0x13141f5467d834e) (w 0x10c42a886750eab 0x19d6246843d0eb6 0x1e5e19383290d75 0x1fb2406c52d0e1d)))) (q (q (q (w 0xaa40d28291051e 0x16dc33e4851854a 0xda406c82c28cfb 0x23662e4851e90cf) (w 0x10942c048db83be 0x12ec3aa48dd8a9a 0x237e11b86068eab 0xada3afc37d0ebd)) (q (w 0x168c2f7881906b6 0x6d414d82b891c3 0x1e4e3d4879291c7 0xec2472c3710759) (w 0xc9c47248e7864e 0xdc41b486f891d3 0x23b60d982b891d7 0x23be2d685af0e61))) (q (q (w 0x1314478c41f09b9 0x23d6219800e91e7 0x23de36183690dd9 0x1ba62d785b10dd1) (w 0xf0247cc32f0e7d 0x9f4442438d871a 0x22161e183bd04e6 0x9cc47dc3850781)) (q (w 0x1102442c8851176 0x9c15a48fd878a 0xd2e1a5829911ff 0xef4115824f043a) (w 0x1e72115c8930786 0x8be3058607045e 0x71e0e381cd0fd9 0x6fa0e6c3490455))))) (q (q (q (q (w 0xad415b80270466 0x8ae30586070b46 0xd2e14c834b056d 0x9ce13e82730439) (w 0x1eda065c0cb0c51 0x3340a244a38946 0x3d404a414586fa 0x1c31c479d886e)) (q (w 0x224e14a82c28f6f 0x1b2480c5eb0c0d 0xac1e7490387fe 0x241e061843c920b) (w 0x185a484c1cb0a1d 0x10f2485c37d0956 0x13341f5490d818a 0x1644160490f89a2))) (q (q (w 0x244e0e482c49223 0x185248ac2d7059d 0x33c065491786ee 0x25c3f840cb858a) (w 0x1fc606682c2819f 0x17ea48cc4d1089d 0xc8e19185e18bc2 0x217a48dc5c30c45)) (q (w 0x904309485f81fa 0x154c1c1491d847a 0x8ec488891c923f 0x18b432a4911847a) (w 0xada135c26b0cab 0x211a490c29705ae 0x3ec42349238b96 0x164c28749258b96)))) (q (q (q (w 0x24a611e82c0924f 0x211a2f0c31d0bc1 0xc4287492b8b8e 0x24be1a48920925b) (w 0xb02496c02f1259 0x247c3bf493186be 0x24ce2b28586923f 0x54a277c4e909dd)) (q (w 0xd244074125824a 0x18cc338415385ae 0xd942f28614926b 0x24e62b2861e926f) (w 0xeb249dc42f0881 0xd941d6493d8632 0x241e2178906927f 0x3a48ac2971229))) (q (q (w 0xd8c1d649418056 0x8fc0924943863a 0x8fe2a981be824b 0x1d0a4a2c01703ed) (w 0x172c48a49478956 0xf44250844e922b 0xdb41d749498192 0x253606682c49297)) (q (w 0x253e21f83fb093d 0x8724a8c56b0fd5 0x108c041495384ee 0x19dc2b1495580ee) (w 0x24fe18e893e8cef 0x255e2b481e50a35 0x1c4a4acc59f0c45 0x1e04161495b88be)))))) (q (q (q (q (q (w 0x25761c188cc8f03 0x9fc13a83831169 0xd1c0618920916b 0x3241e8844e9243) (w 0x258616e878692bf 0x10f421f83fb079d 0x259600580b112c7 0x18124b3c7670e2d)) (q (w 0x72c16349698bd6 0x25b61b5874292d7 0x25be36784ab0e79 0x18124b8c5db0c29) (w 0x8743f789738aa6 0x113402080fe92eb 0x1f0c21f497788a2 0x167c28c47c3887a))) (q (q (w 0x134c38b49798c32 0x134c36148f791ee 0x14cc2e8497b8e2e 0x1c44299807c92fb) (w 0x26062ae861692ff 0x25fc29484e91211 0x1c3c2de844d07a2 0x260e4b086ed085e)) (q (w 0x25fc4c2c0cd12d5 0x23de37688f712f6 0x12844bf81cb1041 0x1bb44c188f706d6) (w 0x20864ad86fb12c2 0x256c41082ef0f0d 0x9fc13a821c9043 0x115c2d2851e91ef)))) (q (q (q (w 0x258613b808292b7 0xada3c0c36b0f01 0x32416348ff91fe 0x21c618c887092ff) (w 0x20124c1c437001d 0x1a40a548058ad6 0x154424b8760930f 0x9dc03a80829313)) (q (w 0x30c40b82b69317 0x2086410870a931b 0xad24c7c5b90ba1 0x167430288ff047e) (w 0x97c4a5423f8b2e 0x26461fe83ce9297 0xb024c9c03307a5 0xb124cac367039e))) (q (q (w 0x7404141d183a2 0x75c1664997810a 0x266e265844c9333 0xf7a4cec3290bf1) (w 0x144e289899f8822 0x122c4d0c47f07d5 0x103c22583dc9347 0x36c0ea444b8082)) (q (w 0x21400e806c934b 0xdac1d6401d8106 0x2162e2882280db 0xb3a4d3c4a10c29) (w 0x123422149a98742 0x26b62a586029357 0xcf445d88f711f5 0x172444e49af9102))))) (q (q (q (q (w 0x26c6078811a913b 0x22d62e085651169 0xf7a4d9c3190fb9 0x114c25f89b58072) (w 0x3ac3be49b788a2 0x224601b88908efb 0x4724dcc0211055 0x1dfa4ddc2d1006e)) (q (w 0x15b445d83bb0af2 0x78c16545799046 0x26f602b81208eff 0x114a4dfc051001d) (w 0xf7a3dcc0f10f72 0x114c22889c1881e 0x234c1c183bc9387 0xac27d81be938b))) (q (q (w 0x46c01a8120938f 0x272e40c81be9393 0x27362a781b90a01 0x174a4e7c4eb0a01) (w 0x96445445d38a6e 0x3cc07c800e9153 0x3e6217845281e7 0x7942b988bf1111)) (q (w 0x15ce01f81ec83cb 0x271a444c42f0875 0x123430549c79032 0x22160cd888493a3) (w 0x10f24e9c0fd01f1 0x25024eac43b0052 0x275e15e82b70536 0x18624ecc56d0c3d)))) (q (q (q (w 0x4624edc5c10aca 0x10bc3b249dd80ae 0x277605989dc8ecb 0x187a426c4bf1099) (w 0x27862b589df898a 0x114a4f1c1850235 0xbac15e49e58b8e 0x103c22949e7836a)) (q (w 0x16f422849e988a2 0x114c20784d493d7 0x27be14687f093db 0x27c621e83fb087d) (w 0x1d224a7c94f0879 0x133c4f549f387aa 0x27de13383ae93eb 0x27ba2ddc5bb12f9))) (q (q (w 0x122c221497d86fa 0x1134020845093df 0x27ee1eb844e93f3 0x27f61b4816f075d) (w 0x27fe2de842f13f1 0x114a500c54b0a01 0x15441e74a03807e 0x12944b64a058a96)) (q (w 0x20ce1468832940f 0xaa40d080970cf1 0xbdc1084a09854e 0x2dc3d04a0b80aa) (w 0x181a507c42f141b 0x16844fc4a118b42 0x5c41d64a138b2e 0x285e0b583ac942b)))))))) (q (q (q (q (q (q (q (w 0x25250cc2830b11 0x394054829b086e 0x2876219843c9437 0x287e10582510781) (w 0x27ea4b4c54b12d1 0xdac1d549fb81de 0x12ec2f6846e9443 0x28964fc800e9447)) (q (w 0x10ec513c5a10c05 0x13921fcc3f507f2 0xdac1614a298332 0x27e2516c28d1457) (w 0x2dc3294a2f886a 0x28ce2b785829463 0xeb251ac1f10a7d 0x15ac2c34a3782ea))) (q (q (w 0x28ee1ef844c9473 0x27c424f83e908ca 0x28fe05e8652947b 0x1142520c35f05a9) (w 0x3b44dd4a43886a 0x29162e582d49377 0xb2a523c5e71359 0x123421d4a498712)) (q (w 0x293624687609497 0xae2527c1df05a1 0xa408e4a51817a 0xe43dc4a538046) (w 0x13523dcc5cb006e 0x16fc4204a5587ce 0x23a60b388e894af 0x2542497c0bd125d)))) (q (q (q (w 0xca41d64951898a 0xf9420f880494b3 0x11441ed8982900b 0x21024c1c5c7089e) (w 0x9e2420c5cb0a6e 0x9c4108427984da 0x17241664a5b83b6 0x297e2e0851894bb)) (q (w 0x146c28e85c707b9 0x298e01581bc94c3 0x142c287824703a5 0x5ec0b786808a1f) (w 0x4c6188813094cb 0x872042c7a90109 0x181c30182370616 0x170c21a899a8623))) (q (q (w 0x1e7e073879e9337 0x1f4a098c13102b9 0x244c0d6415d8bba 0x193c317864101b6) (w 0x89c2ff46418ca2 0x26623e9c333054e 0x145c3324999870a 0x199606288ec8a2f)) (q (w 0x23b619781670759 0x47a423c4c1108d 0x123451f4a678f72 0x29ae2d482b894d3) (w 0x1e1a536c009079d 0x16842284a6f85ea 0x29ce0cc83c094e3 0x21b253ac2f50ba9))))) (q (q (q (q (w 0x271446988150706 0x1f161c487c490db 0x27162df82e70bad 0x181a3d7c3190f5d) (w 0x25c4254a77892a 0x123450888b89097 0x29e620584e69423 0x182a53dc2fb0ba9)) (q (w 0x10942c44a7d8aa6 0x10ac2724a7f8aa2 0x22e2541c1971503 0x10bc4f54a85885e) (w 0x22ce29388b293d7 0xfe24fac42f13e9 0x16e430e43f987ee 0x274e2e589d2950f))) (q (q (w 0x197a52dc53514b5 0x16dc27a465f890a 0x23862f388e089eb 0x5724a5c16d1295) (w 0xb5c44f415d8b6a 0x287e1368a1e913f 0x19b20f2c5c903c9 0x1664290466d8b6e)) (q (w 0x10cc4b2451d8a3a 0x25962d887d48a43 0x1cb20f2c39903c9 0x54a544c52b0a5a) (w 0x16dc2794a8b835e 0x1e62279c4e9034e 0x1e6624d80c30eb2 0x1a6a546c88d0da9)))) (q (q (q (w 0x24b43f64a8f90c2 0xa9c11e83050112 0x1fd416281f50556 0xa9a3f6c1cb051a) (w 0xa343f681f50442 0x4c15547ed8396 0x1fb60fb828d0fda 0x13a40e585290b6e)) (q (w 0x6ac1554a91834e 0x2a561fe860a9527 0x294254bc2dd0f11 0x166c2ce8895138e) (w 0x271e17a80bd0baa 0xb024e2c53d1389 0x1432182c305060e 0x8f6120823d1026))) (q (q (w 0xc1e01584fb079d 0x204e05e889513e2 0x2a662a983530c15 0x1206240849107d5) (w 0x2a6e06a82950589 0x29424dec0b91379 0x4824e5c0bd1396 0x76c51e4a9d8332)) (q (w 0xee44588209102a 0x4844ea811d030a 0xa5c2ce805b0012 0x6cc15e83470692) (w 0xbb433285a9017a 0x28f623c88829163 0x129e25584a70e45 0x129c36284a50da1)))))) (q (q (q (q (q (w 0x2a7e0ec8208894f 0x8242ea859b1025 0x204e17683b90422 0x2a8615b85a912c5) (w 0x279e17680bd13ce 0x80c09088130e25 0x279c17680bd03fe 0x282c00741ff9162)) (q (w 0x80409048139162 0x14844094a0b8772 0x2f41768a0b036a 0x282e290800e9027) (w 0x204c0fe811d007e 0xbb405e81b503fe 0x8720ffc8b113ce 0x3c02a8279153e))) (q (q (w 0x7fc15c8a9f8536 0x2f44f383450672 0x2a7a0ffc8b105da 0xaf415c83450672) (w 0x279e45882ed017a 0xfc0da88b11415 0x2f44f381fd023a 0x2f455041fd85da)) (q (w 0x279c0da88b105da 0x2a8622c870a953f 0x4740ff870d01de 0x7f454f88130406) (w 0x282c17680bd13ce 0x7f645889e7036a 0x3720ffca7909c1 0x80e16182c1005e)))) (q (q (q (w 0x204e05888e30a41 0x22c601a8039089d 0x2c26180f51305 0xdf406c82c681eb) (w 0x109c21083ea91c7 0x279e1b88a16884f 0x752505ca0f0d71 0xeb2324c62f0c92)) (q (w 0x135250bc37102de 0x12144f64a7988ca 0x2a7e3a882d093db 0x190e0d6862f0c85) (w 0x18a4328863d0249 0x191c0e941258c5e 0x3dc22841d38c9e 0x2a5231ec4370b96))) (q (q (w 0x69c1554a9587f6 0x198e33188229547 0x208e10880210415 0x139a552c5a30c05) (w 0x204428e4aa78332 0x3bc45881189553 0x248e07889229557 0x11f6325866708f9)) (q (w 0xa9c15480170c85 0x85c10d83588c87 0x158e12085628c97 0x199e05c82db114d) (w 0x1992453c5c9149d 0xe41ee4a4f85b2 0x2abe04b8248955b 0x1462558c52f0a35))))) (q (q (q (q (w 0xb42559c51b0086 0x22c0904ab581e2 0x72c3fa4ab7823e 0x1d0c25788649573) (w 0x10bc51d4abb8c26 0x2afe2de89ff157b 0x15ce1668573059d 0x482560c0bb1539)) (q (w 0x66c2734ac38176 0x2b1e2e0861a958b 0x13fa2fbc5dd0bed 0x2592531c50114c6) (w 0xb844d84ac9812e 0x394055811c9363 0x2b36078811e9597 0x272a567c16b0fd1))) (q (q (w 0xb024e5c29705b6 0x10bc5254ad1903e 0x123421789d495a7 0x112622482c695ab) (w 0x896112822909e1 0x1fe2114c48f120d 0x1f7a483c5290396 0x462493c1cb124e)) (q (w 0x2b424dac453136a 0x72c1b589270892 0x280e0218a028893 0x17e256bc04307bd) (w 0xf3c21d4ad98bba 0x2b7605b811a95b7 0x61c075887d1305 0x146028811e95bf)))) (q (q (q (w 0x2b860d385b7054d 0x6f201ec03d07bd 0x157c3084ae3804e 0x72431444a98952) (w 0xb7c1e046118c9e 0x75410a864495cb 0xdbc1b2865095cf 0x2b961c38ae486cb)) (q (w 0x20e2564c3191591 0x163c2864ae98182 0x2bb606d862895d7 0xa9a577c0bb0239) (w 0x2bc61d587f503e6 0x1fb2101c7b70405 0x2b723dbc1a709d2 0x5ec4fb47ed831e))) (q (q (w 0x29de1aa8a7695e7 0x8aa57ac5450bf1 0x171439c422b8692 0xa9257bc2d10b92) (w 0xa9257cc1a7064e 0x2bd257dc3250352 0x260428e4af5865a 0x29261708a489303)) (q (w 0x2bf61708389059d 0x87228fc1e90a3d 0xb3c57fc37f070a 0x4e00989449603) (w 0x1d3a48bc5e5122d 0x1d3e0d3828d0346 0x14bc2b284eb14bd 0x2bf62e28afc928b))))))) (q (q (q (q (q (q (w 0xaf2581c2e10235 0x61c3544b0585da 0x68c19882a4960f 0x2c2e2b28ac69613) (w 0x170427585651561 0x17141c4861c9563 0x14460e58510961b 0x3a0fdc22703f5)) (q (w 0x167c27f4b0f81da 0x2c4e29784fe9623 0x2c4a449c0d51125 0x66435a4b1389d6) (w 0xd9c3284b15831e 0x2a060cd8a80962f 0x1e0a58cc33d04f1 0xdfc13c4783830a))) (q (q (w 0x23ea58dc3c3077a 0x2c6c19e88bb04f2 0x1fbc1ce89d884f3 0x1e40988162873b) (w 0x1644153407981ce 0x190c10f83aa81cf 0xc943284131854e 0x39c2fd46438636)) (q (w 0x1eb458386b481cf 0x5f40c1867e8f5b 0x1aa40c686808307 0xe743b748fb8306) (w 0x1e560768794873b 0x2766138827b0439 0x51c03381290439 0x872583c3430296)))) (q (q (q (w 0x2b921c8c3970722 0x8c43054ae59632 0xc940d482a69633 0x2c7614f88a68353) (w 0x2c7e0c881970cfd 0x236e45385a711b5 0x13c2121c24303a9 0x2b9458d4b218a82)) (q (w 0x14e40e04ae58316 0xfaa591c2090422 0x158c1d54b25898e 0x107c27145638c26) (w 0xe44404821c89c7 0x2c9e48e83aa9013 0x2c4246dc53511b5 0x2c464d685390a96))) (q (q (w 0xcea1dfc8f7077d 0x9b658d886f04da 0x21be07481870235 0xa5c40c8b0105a5) (w 0xa5c4cc88149637 0x2ca655682109333 0x146a595c1b11035 0x131c2714b2d8ad2)) (q (w 0x2cc62b78584965f 0xaf2599c53d0bb1 0x1a1205ac0b5102e 0x1644309417782ee) (w 0x120c24983ea966b 0xe3e1c78a868907 0x2ca2136c19304d9 0xa743a8841113b2))))) (q (q (q (q (w 0x229e0ef88a711b6 0x3a46dc36f164d 0x24d42a34a87824e 0x2c9e21284e6926b) (w 0x2cca136c2df04d9 0xcec1e14b2985fa 0x97c1d7433b831e 0x2c5e1b08b1684bf)) (q (w 0x107c59bc42507d5 0x1d3e0d2874e9673 0x13c2117c24f045d 0x8fa278c4e9034e) (w 0x214211fc2ef0692 0x1ebc33648519612 0x434453466d854a 0x2b923d7c1df0422))) (q (q (w 0x2a2c57f48a785be 0xefe1c083be9517 0x22ea572c03500bd 0x25a447b4b098ad2) (w 0xc341858a5c92d3 0x1e6c3054b3b93b2 0x181c2cf85eb12ae 0x2a7e2e48a9e967b)) (q (w 0x21259fc55107d5 0x2161a183570ada 0x4622b6c56f0b01 0x14bc4e74b4181d2) (w 0x2d0e17485d4939f 0x131c26e4b458b7e 0xba4074811e968f 0x190e31786429693)))) (q (q (q (w 0x1e421acc30b06b1 0x2c6440d47918bb6 0x8c428245598ab2 0x2c660d182a69037) (w 0x293a481c0251205 0xa5c3334a4f852e 0x1e5617287948ccf 0x17da279c52909e5)) (q (w 0x17244ab45f78b5a 0x2a4e2db8a9292af 0x6a24adc5c712b5 0xbac4cc41a98b6e) (w 0x2d2e0c987fe9333 0x9e24cec5b51339 0x16d43e9427985be 0x2b7e2618ade8fa7))) (q (q (w 0x17ea03cc00d00f1 0x73c11e4b4d8b5a 0x13c629484f0847b 0x176427b89d5079d) (w 0x180c2cd843b07fa 0x2d3e2ea8597091a 0x1e23e2c2df0f89 0x16dc278407987d2)) (q (w 0x182c2f5879a89e3 0xd0e1a1879b8c0e 0x20225a8c56f0b0d 0xe72404c3911142) (w 0xb844d7439d8992 0xd2e1a0834a9143 0x7360cc82ed0399 0x1b725a9c80d0da9)))))) (q (q (q (q (q (w 0x1b6e54486db0a4e 0x1b762cc85a7059d 0x13ac4e7823114c5 0x1fbc480821c9513) (w 0x1c3c29387109203 0x296c5568aa896ab 0x1c4a52dc21b0ad2 0x69c3364aa98ba2)) (q (w 0x152c544858c8cdb 0x108426f4a898a5e 0x121424b83ea96af 0x2bc21987a096b3) (w 0x2d6e1718b4e8f43 0x110a5aec5690b0d 0x237c3b04027804e 0xd7c41a48df8bce))) (q (q (w 0x274241ac3ad0552 0x58a1abc3570aa6 0xf0a5afc4c700ee 0x872117c3bd045e) (w 0xcc43284b61849e 0xfd41e74b63863e 0x2d9e14782a896cb 0xc94152821f0761)) (q (w 0x2a8e2db8aa296d3 0x1ff25b5c45b0e19 0x1c4a4d2ca2d134a 0xf241f54b6d88ba) (w 0x2dc61e2867c96df 0x1902117c193045d 0x8ba320c1a70346 0xa34320422f869e)))) (q (q (q (w 0x1276042849c8c83 0x26925b9c5bb16d9 0x1a6a323c64f0c8e 0x18d405249a596e6) (w 0x5fc58340a58c4a 0xdec0e287f48c4b 0x8c5a0813a8c6b 0x38c58e413b804a)) (q (w 0x2743174b0785ca 0x2d06037807e963b 0x36625980d90f01 0x2cda259c0db1225) (w 0x244e27381ff0cbe 0x2cec3d74b73891a 0x77c1728b73167a 0x1ebe2e4848d0a6a))) (q (q (w 0x23f2450c1991141 0x23f6336867d012e 0x19f633e884b0549 0x197233bc6330ced) (w 0x154c1df465d95fe 0xefe303860b0bd6 0x212e04e80a30c5d 0x2d8a59dc3cf1495)) (q (w 0xa34570484b9096 0x22ec1d9877e967b 0x271e4e385d88eff 0x1612549c0a31525) (w 0x72c1624b638816 0x26425bbc28d16eb 0x2dda5bcc43b13aa 0xbac1dd4b7b81a2))))) (q (q (q (q (w 0x72c40e4b7d8506 0x1ce01c8072903b 0x2dfe10b82190745 0x247c1a683830cc5) (w 0x207436143838b72 0x20764c884408cc7 0x247e2a9822d0b09 0x86610b8219073d)) (q (w 0x180a2abc55707d5 0x2cf43874b7996f2 0x9ac02686289703 0x18d411183750c9e) (w 0x1fd40fb8a9b0966 0x72c483852909e2 0x1e22026c1a7051a 0x21c457044b385c6))) (q (q (w 0x2de23c4c28d09e2 0x2dba438c5970b36 0x2a6e4d68b110bd2 0x263a4e3c2f5138d) (w 0x13e411f4b118a6e 0x8fe1a482ef0baa 0x13d227cc19916e5 0x16842a08441078a)) (q (w 0x164c590860289eb 0x123447e8ae10b42 0x13d430348fd834e 0x25c47e831913a2) (w 0x1c3c27ac48d0cda 0x12341db891291fb 0x2c862d0843a9227 0x16125bcc45d0d35)))) (q (q (q (w 0x2e0e20f84e3082a 0x2b8e2828ae30881 0xcf445d88f71661 0x2e1625d89da9663) (w 0x13d25c3c48d11e5 0x291c38b4b898b6e 0x2f43a34b8b891a 0x11740e6869a8e8f)) (q (w 0x1a4c05e8674839b 0xda41d446df8dbe 0x1c2434686d104ce 0x65c0c383190cea) (w 0x2f45b98a1102ca 0x2c058881c8753 0xfac2188a230256 0x2624526839d170e))) (q (q (w 0xea418186a70696 0xafc24687990dbe 0xd2e0158a508257 0x19d437c82db1396) (w 0x2f43b889ab0b52 0xd2c4d54675891a 0x2f414b82db1396 0x154448282b88697)) (q (w 0x22e43ad89ab0b52 0x22ec3cd46df891a 0x20765ac8a9a8f37 0x2cac4ec8a330439) (w 0x14e42a5859f0bd6 0x4045728b22920b 0x221457f81d70f4e 0x85c14182df114e))))))))) (q (q (q (q (q (q (q (q (w 0x197c59f875a8203 0xfac4c487168f4f 0x29b422048858cbe 0xd6420c813f07c2) (w 0x187c271831104ae 0x237c262859b0b82 0x179c3b789510ad6 0x1c5c20f83e5091a)) (q (w 0x19941e74359888a 0x2f417889ab0b52 0xf823b7c48d0ee2 0x67412b841900e6) (w 0x13141ce861f09c6 0x15bc20f83e907ca 0x14d438b8a991202 0x2404138856f0b0e))) (q (q (w 0x1dbc54c841f088a 0xf9424683590f32 0x12344ea8b3a80e7 0xe764828a9a86b3) (w 0x148a271c19903fd 0x79e2ba81e707b2 0xd621ecc08b018d 0x274430385510b42)) (q (w 0x1dbe24689130aeb 0x2644453c5a11495 0xac406289d10c0e 0x24162bb858491bf) (w 0x2d1a489cb890da9 0x105c0404951883e 0x240c26e819d0046 0x7fc4a8857b1322)))) (q (q (q (w 0x1e9c3ad89ab083e 0x123446f457b891a 0x15ee54c857a8f4f 0x26b446fc5970ba1) (w 0x229a481c48d0a6e 0x12344e8860709ee 0x155c5138a4a89ef 0x237a2abc48d16de)) (q (w 0x13de246860709ee 0x1eda453ca991201 0x116438647b78396 0xdbc12e83ae91bf) (w 0x272e1a486e292a3 0x7604182350039 0x167c1a6834914c5 0x8d62a589ad0b1a))) (q (q (w 0xace46a82b30881 0xfaa220cb210c0d 0xec2214c4290846 0x237a195c32b04c2) (w 0x4dc4b248d589ae 0x91c32341398272 0x1f3c08e46478c2e 0x160c206881c9447)) (q (w 0x152c29c82831432 0x35606a8aec903b 0x148a50cc3610429 0x2a2c5be4a278b3e) (w 0x149c3804a338692 0x10341f54a4b8e06 0x229c1388b5c949b 0x1b4c27a870094db))))) (q (q (q (q (w 0x1b4e5b984f90dc2 0x1a4c35084f50d29 0x1bea27ac6e90da6 0x73434c469389f2) (w 0x235446f84f50d26 0x1b9a0e6c6db08ba 0x1b6437887250f6e 0x23f436a46958e4e)) (q (w 0x1ba434a86e30da7 0xea234ac6db11aa 0x1b5438886ed0892 0xe9434a88df16f2) (w 0x4aa1d4c6db039a 0x4ae1d285cd00da 0x4ac33a88e50d7d 0x2f40c38a110632))) (q (q (w 0x237a095c165020a 0x1bea33acb790d26 0x259437146938692 0xc64246875b012e) (w 0xea4376854b13a2 0x5945c1469591be 0xdac51083ad04b6 0x2e2c1598b6f0dda)) (q (w 0x16842f486750d2a 0x12344e886030632 0xace1d4854b11be 0x17ac08a810b1351) (w 0x2a943ad864b0b2e 0x152c2c689ad148e 0x2dcc3d584f5030e 0x2de4246810509f2)))) (q (q (q (w 0xacc46f88d5151a 0x1b7c27e875a8753 0xb6c05e8a511356 0x163234ac297091a) (w 0x12341d481cd0d26 0x2e2434541cd91be 0x2ec1e743a98d06 0x274450884410aa2)) (q (w 0xea413383b10632 0x65c0b2848d0daa 0x1ba436943a996e6 0x1a0e46f8a8d0dc6) (w 0xec4345c2670d09 0x1b0c59781650312 0x17a42c6831916de 0x2b8a2f4c48d135a))) (q (q (w 0xc5436a85e91036 0x2e2c2cf85a10bb6 0x1a0c2a5858d135a 0x7360e688df091a) (w 0xacc0e6869516f1 0x1e4418a41cd91be 0x34451642b391ca 0x18bc06a81d0862b)) (q (w 0x3561b08b170c9e 0xaca039c0731109 0x1b0c5b98165091a 0x1a6c33a8b73030e) (w 0x19d41d281cd00e6 0x26b20e8c45d11be 0xace46f848d073a 0x28820e6c1d1039a)))))) (q (q (q (q (q (w 0x235427a41d184b6 0x237c0e689a5020a 0xe741d489a4873b 0xeaa1cec1cd11be) (w 0x183403943a986de 0x24dc323407391be 0x1ff41b581a9088e 0x1b8c38b828d145a)) (q (w 0x73428480730e1e 0x19d41ce83a503e2 0x11143d786ec888f 0xe7446f81cd134a) (w 0x1e3c37d439d888e 0xe7424687710b42 0x4ac5b9444791be 0x111c46f839d0696))) (q (q (w 0x1a6c0b886b08257 0x4ae0958b788697 0x832223c21b114d 0x147452d8aad055e) (w 0x29b44ec8569083e 0x204429a8607114e 0x8362468a99088e 0x165c2cf8b2d1201)) (q (w 0x111c4088535041a 0x1114106c48d1532 0x4ac1ce88df039a 0xdc43d983ac8257) (w 0x1b0c37d80730e2e 0x2dcc0b28191030e 0x7344d286e309f2 0x8340958b5311be)))) (q (q (q (w 0x2d4c46f81cd088a 0x22405240738256 0x182427e82ba814b 0x3c0f387ee8257) (w 0x7342468a8883cf 0x4aa106c07311be 0x26ac5b783cd03ce 0x16842d484330862)) (q (w 0x8343b880bd0b36 0x73403984eb16f2 0x1ca095c8df091a 0x1c4c039c12b0566) (w 0x1b543c486e28257 0x165c0e6c7110e1e 0x1bb20f3c12b0ba2 0x79e0f3812b14ae))) (q (q (w 0x8362dc8a7b0df5 0x1c3c36a804d0e2d 0x79c29f820d0e22 0x2d14376404d8dc6) (w 0x79c29f804d041b 0xabe2f381cc809b 0x7341b584a512e1 0x134157870d0e2e)) (q (w 0x79c29f8b450dda 0x73622d869a809b 0x15e2026c04d0e1a 0x195413441e78706) (w 0x1b542948912855f 0x1b8c02687110e1e 0x1c4c4e381cc809b 0x736026870d00e6))))) (q (q (q (q (w 0x1e9c438857b0ba1 0x4ac5a789c7047e 0x734246804d0f32 0x1342dd812a809b) (w 0x85418d82a6809b 0x75432486450356 0xb0c06d81a90b6e 0x36e14687f51126)) (q (w 0x255c28c88010439 0x2b1c2cf85ed0bde 0x7361c48565116a 0x11320eacad70595) (w 0x10dc4db423f885e 0xe0e2b388c08567 0xc5e1dd831711ed 0xc221cec1c50c21))) (q (q (w 0x131c5ab41238246 0x114c26883de888f 0xe7406544a588a2 0x32e146809b0142) (w 0x221a27ac1cf115d 0x22da28cc5970b3a 0x15a646988731136 0xb522bcc0730df9)) (q (w 0xd34305457b8086 0x12ec58645e98aa6 0x28cc080879a8c23 0x13f42204101891a) (w 0x12340a9834913a2 0x1cc5ad871282a7 0x54c246822a8693 0x26444e8415385ae)))) (q (q (q (w 0x3dc580834d15a6 0x8ae14f800b0b96 0x1acc296809f0cd9 0x2d6c11782d78e3e) (w 0x1a7436b871b091a 0x54c1a4822b0dca 0x2b5406388b88457 0xb5c38d434d885e)) (q (w 0xd34372869d0dae 0x8ac2468b5b045e 0x54e3b781530692 0x155c25f863d1449) (w 0x1c2c2e5842f15aa 0x54e1a481530cbe 0x2a541f541018202 0x18f416784bf0766))) (q (q (w 0x9e41a6829f01ee 0x172c5698a3304da 0x54c16f865f0202 0x208c02f82108203) (w 0x8ae208858482a7 0x4020e3c1c703f1 0x169429141019142 0xfaa117c5c7089a)) (q (w 0x2407f426d8812 0x17f42c585fe84f3 0x15c41ea8a5e85af 0x1a1407087408693) (w 0x48408d89c90d86 0x13f61c3877a8883 0x10e4a280431561 0xfac5b7848b0875))))))) (q (q (q (q (q (q (w 0x16961708b4a8b17 0x11422fec3331631 0x165c2d085db134e 0x191e2d489f08bff) (w 0x6ee0dd88971055 0xada239c47307c5 0xa8c18c832f0d56 0x19b61938a168cab)) (q (w 0x874403830d0a29 0x7941e083bd045a 0xca450b41e58712 0x145619482a6861b) (w 0x11f233ac54b139d 0x198425b468387e6 0x248c4e084528cc3 0x1a4e21785cb01e2))) (q (q (w 0x198234ac9f1079d 0x10241ef46d38abe 0x14344c9850a8daf 0x1b6e24784428db3) (w 0x3fc36b818b10ed 0x138236fc451089a 0x4fc27343f787ee 0x11fc27046e1952a)) (q (w 0x2af2373c4b90dcb 0x187a374c3e90972 0xf7c36f84110712 0x113236fc4c10b86) (w 0x3ac3da47418b7a 0xef43d183c28ef7 0x1d0626087408f23 0x1e6263818700f1)))) (q (q (q (w 0x27e23ccc4bf13f1 0x66427047a78972 0x1ece2158ac48f5f 0xcdc13181fb0bf1) (w 0x98e05e82b683f7 0xc1e4f88307087d 0x225219bc82f15c1 0xf541c146958d2a)) (q (w 0x9e01580268707 0x174e2df82e30ba5 0x14523dac4cd1485 0x1fec58048118b6a) (w 0x11fc245826c8ff7 0x2dba40dc4e109ca 0x260c2298465081e 0x2162411c5c7085e))) (q (q (w 0x9a417c5c707aa 0xd410848599346 0x14d41ed81e108a6 0x122c59341e18b8e) (w 0x21ce1af875c90e3 0xa92442c4eb11b1 0x299a443c09f066a 0x12e452148a185c2)) (q (w 0x22d62668b6e915f 0x10f2460c0b70d79 0x2dc36d4487890e 0x88410f82a48db7) (w 0x2366197806c91ab 0x48421e802311e9 0x64424786db1392 0x24060b689f691fb))))) (q (q (q (q (w 0x10f2229c0e508a5 0x244e23884790d56 0x268249bc3c913dd 0x210a4abc4e1083e) (w 0x1b5c22748438a76 0xe8e18583a292e3 0x258a4c1c009018d 0x99c0fc499387b2)) (q (w 0x139c25c8b3883f3 0x144c3a0426789c2 0x2682289c5a11426 0x99e133887910e2) (w 0xe723a0c3db13a5 0xe3419d49a18526 0x14dc2e8433b831e 0x16ac23685f2871b))) (q (q (w 0x22ec4b443138626 0x11ac2d5427584ea 0x23e045808f08a2 0x119c41180910b55) (w 0x10bc047843d087e 0xe0a047c4eb0b8e 0x153458940918b8e 0x2c047438396de)) (q (w 0x266c51783de811f 0x11ae18c8b4c88cf 0x11b64a2804307b9 0x1d222d5c5c7047d) (w 0x103620684090ea6 0x290a2f9c36b0c25 0x8fa3a4c5bd01d6 0x12ac0a247538b7a)))) (q (q (q (w 0x208e1f28a54828b 0x15ac26785c30fd5 0x24629780909177 0x27924a2c5c312b9) (w 0x3dc168495d87b6 0x230a4b4c5cb053e 0x2dc3d848c38176 0x27fc3f289ea8f63)) (q (w 0x266e24583ea8fcb 0x2b624c1c00d1305 0x9643f549a78b5a 0x9662f3861d0622) (w 0x10bc4ea87e50ca5 0x1f961b58af28623 0x2d824d4c0eb0715 0xb524dbc30b045a))) (q (q (w 0x77c3a8851d0896 0x1c52225c5c90a6a 0xd8c316451d80e6 0x10e42f849c186da) (w 0x17241ed851e8873 0x147e5bc870a87b7 0x18222f8cb6d0e3e 0x1cc385471f892e)) (q (w 0x20643c982d293a7 0x5b436342d3852e 0x2dbc27f46898d12 0x101c23087e693b3) (w 0xeac30a86130482 0x1d9c2ee899d07e6 0x1e8a3f3c5ad0652 0xdf416347a3853a)))))) (q (q (q (q (q (w 0x158c1f9867293cb 0x17742d688830bf2 0x16b42ee85fb08c2 0x158e4638743080e) (w 0x211a083c1070759 0x90c16246738b86 0x88c2fc42438586 0x582423c32d0756)) (q (w 0x237c38941298252 0x2496261892493df 0x17c23a4c4cd0e91 0x6245af45f1820a) (w 0x6ee06281ba93ef 0x13f2308c5ed0c21 0x10d43d344fd81f6 0x114e21b8452886b))) (q (q (w 0x732206c4cf0819 0x16d42fe41cd8b8a 0x1e9e07688a08bfb 0x2aa2404c17f1011) (w 0x2f434a48a18b9a 0x39e2da80e68d2b 0x26d219bc5b3066d 0xa409d49b593d2)) (q (w 0x4ee29487b68053 0x2e121f0c6df07c1 0x1ea446646df8bda 0x93428d47b78b8a) (w 0x9362e0859f100e 0x229220cc41f0831 0x11842fd4807842e 0x24a40fa44618bbe)))) (q (q (q (w 0x16d419a84548bbf 0x22960d387f288ab 0x166c42186650d29 0x1b8c17a85d50b3a) (w 0x27e217ac6e3138e 0x2872332c5c30982 0x14dc03e40af815e 0x130c1fb88768d2b)) (q (w 0x210e215896087ef 0x12fc1f583f90dc1 0x125456983110ca6 0x12f437244958cbe) (w 0x1b8620684e4897b 0x1d2a372c3cd109d 0xdf4367474b8396 0xa0c17b83c090ef))) (q (q (w 0x3564ca80d4919b 0x21a646185a910d1 0x16c43f9884b0491 0x10c423f87709097) (w 0x230c0108a6a9253 0xa5c3e64021817a 0x39421b88a2817b 0x1f361b48900886f)) (q (w 0x228e2d7852709dd 0xec24b0c37d0fe1 0x269a508c261065a 0x110a112c545044a) (w 0x22a42b943cb8796 0x22a614089528a8b 0x28da2d9c5b315e9 0x19c41b495386d6))))) (q (q (q (q (w 0x285e2388882906f 0x14ac493895f058d 0x7ba4afc36b0396 0x104c01e41ef806e) (w 0xef444d83c0807b 0x104e0e285de877b 0x18122efc4c510e9 0xcd44b246059662)) (q (w 0x1ebe25d87ae90eb 0x2054371489b88fe 0xfbe1f783f0902b 0xfc621a879907d5) (w 0x1e66275852f1399 0x262a459c1cb1165 0x1d40bf8161027a 0x166c16d82d2827b))) (q (q (w 0x5fe47a896282c3 0xf2a47ac9d30e25 0x3bc4ae43cb8916 0x238647086e2943b) (w 0x2682086c10d10d1 0xb6c5284869852a 0xd7c3fa49a1852e 0x229418c83bb1467)) (q (w 0x72c48385b704b6 0x271c3714a478daa 0x14f443f8711148e 0xbec2ec85370e1e) (w 0x1b5217dcb450dda 0x1b0c2ec853d130a 0x21fc34d86ed0e22 0x234c1de838106be)))) (q (q (q (w 0xbec37184b305de 0x13e027826a877b 0x13a469c3c509e5 0x7dc1118635060a) (w 0x14a42788907114a 0xe3a027c1cb034e 0xe242b9422389a6 0xe3e03e870a860b)) (q (w 0x1622269c4550d61 0x121424b8583149a 0x14dc11a82750a96 0x13c61c78235809a) (w 0x1c4438785b7009d 0x2afa027c5330a6e 0x1c5c4bd80c913ea 0x72c027894d058a))) (q (q (w 0x1bb438886d5051a 0x1f425985bb0a7a 0x15ce1de83a50e16 0x1c4217cc2f91665) (w 0xa3406885bb16ea 0xbec34d82f90daa 0xbec34d8573077a 0x1b540d38886877b)) (q (w 0xef425986ec8ae7 0x1dcc02786ec877b 0xbe436a83a50966 0x25ec53844b38bb2) (w 0x324068870b0446 0x72c4a682c50d86 0x14cc02787110e2e 0xbe436a83a50b9e)))))))) (q (q (q (q (q (q (q (w 0x88e17186ed051a 0x134e146819309a5 0xe3a299c98f0e2d 0x88c269870d08b6) (w 0xef425982e30dda 0x88c0f38716871f 0x1c2c2de84f1009e 0xbe436a83a5046a)) (q (w 0x1c2a027c38f0e2a 0xb8c2e98787009a 0xe3c38a804f0dda 0x13617d869b05f2) (w 0x1c340c588e30d85 0x14f436a81cb08b6 0x1a6c54b85d90dda 0x1dcc177887f0e22))) (q (q (w 0xef402686e305de 0x1e1c385404f85f6 0x134371804f05de 0x73c11e824a809b) (w 0x13e1bd82450ac2 0x15840e789110495 0x13820e7c37b048a 0x188a0f3c193091e)) (q (w 0x132c5214223944e 0x275c42742358b86 0x916200855a847b 0xfaa125c335134d) (w 0xb2a171c61113c2 0x17da177c037006a 0x155448242f988e2 0xdfc57f838511ee)))) (q (q (q (w 0x6645bc437b87ca 0xe3e385887106ff 0x1c5a1bfc37f0e15 0xe1c1c486c311ae) (w 0x298c56d43bd86be 0x1c52200c599118a 0x1f3a1dec101077a 0x10c420087fb13aa)) (q (w 0x139c1f5857f0afa 0x169444088bd09c6 0x9fc466889f0202 0x17743ee82e10782) (w 0xc641de82e30e2e 0xdfc28f82e11102 0x1c542d6870b071e 0x2754007427f8202))) (q (q (w 0x268c1f584b90c7a 0xb8e21785cb07e2 0xc8c12d8099038d 0x15042c2810903f6) (w 0x1b545468a8f0bee 0x1c44342869b0b5a 0x150412540998bba 0xa0c52785850dc6)) (q (w 0x11c400887170132 0x32400783e10822 0x20bc31e823f09ba 0xb8c20f84bf13d2) (w 0x172c080871507e2 0x6640cd8165085e 0x26613381930d62 0x1b8c2bb88ad0495))))) (q (q (q (q (w 0xdec1dd8999117a 0x71e14182df07ca 0x78429a81df02a5 0x172c16f8283038e) (w 0x243442f891482a7 0x1d0c1af85730dc6 0x1284260871702a6 0x122c2c584dd0e1e)) (q (w 0x2641f283e7084a 0x64c0cd869b0d62 0x9fc21782670332 0x11aa04cc1010e2a) (w 0x26c455041018bba 0x38c0558b0282a7 0x71e0f281cc8327 0x71c0f0c8830e2d))) (q (q (w 0x2204358831908f2 0x1c344d787150ffe 0x1c520e3c2e10132 0xd7c1d9874312e6) (w 0x7a444e82cb0b46 0xb843e7800f0cba 0x7960c286c30956 0x10bc07888c30239)) (q (w 0x7940f4c0bb1542 0x145c55041e585c2 0x112c30d85a10b46 0xe2449c8565039a) (w 0x172417081e50e2e 0x129c3a18714839b 0x2b2c38b835f11ea 0x2c1c0308afd059e)))) (q (q (q (w 0x2c006829f01c6 0x71c0c28195039a 0x264386804d0b92 0x27b449141c785c2) (w 0x1e6c2e5842f01e2 0x12ac3a1871511ea 0xd7c1c483850e2e 0x7360c286c30e1a)) (q (w 0x57438a877f12e5 0xa7c00781e30ff6 0x1f3c16782cb0b46 0x63c35882e103d2) (w 0x7a62e58aa083cb 0x280c52441e583ca 0x171421780f10d26 0x7340f287171542))) (q (q (w 0x14fc31541cd8e1a 0xb3c2a287cf0cce 0xecc1dc81e9052e 0x7f449787471032) (w 0x73437182ad052e 0x28f20e6c2e10e1a 0x1d1c38b86b10632 0x1b8c14b886d1242)) (q (w 0xb844d787150e1a 0x1c5c2e2830483cb 0x1c5409a815d117a 0x7340a941e98546) (w 0x264386804d038e 0x7a43ff86b082a7 0x1340e689af03ca 0x71c04c870d05c2)))))) (q (q (q (q (q (w 0x1340e682e11102 0x54a0f4c099038e 0x1c5c0ae86b1016e 0x7344d7871503ca) (w 0x26438682e1009a 0xe241e04153838e 0x7a414e88f702a6 0x2640e381cd05c2)) (q (w 0x1a4c5504153809a 0x12ac30a41e58f2a 0x7941af83870d86 0x54c3e287170bba) (w 0x71c0e689af0e2a 0x264386804d05c2 0x71e4ba86e282a7 0x1a6a0e6c2270549))) (q (q (w 0x1c340a981e588be 0x1cc38e41538132 0x7ee039871883d3 0xfaa0fec04102c5) (w 0x16444ce42278872 0xb7e196863284ff 0x19f213fc27f0551 0x11c419b42e3834e)) (q (w 0x126c329430585c6 0xdee41086e28647 0x1c2a1bfc66d0d61 0x2c415d438f934a) (w 0x27744df43b38536 0x20bc3e143bd8232 0x20ca1f8c47f07cf 0x8ec06d44018652)))) (q (q (q (w 0x10e6238876681b7 0x1ff406481c312b5 0x21a4163444b945a 0x15c44ef446b8586) (w 0x134e1468af08967 0x145e2da84f18652 0x246211ec23d0dc5 0x13437d454581d6)) (q (w 0x121e21884868ab7 0x204228bc36b0a2d 0x1c522b9c28d034e 0x9c535457d940e) (w 0x2b9a2bfc90d018a 0xa8411345838636 0xa861b48a58844f 0x17f441980cb0c9d))) (q (q (w 0x144c30f40cb851a 0x144e26085b90c3a 0x1b8a2d2c53d131d 0x4dc15445cf85e6) (w 0x16d414688d90ece 0x130c38d45d3865e 0x28b437146118d92 0x1c2c37682f301a2)) (q (w 0x14f403e89c51666 0x2ca434d85a50e2e 0x2ba179c04d0df6 0x16f442d40af891e) (w 0x188e45489968b4b 0x10ea1a3c3470dc5 0x206c3a9465d96de 0x1c7607589e28cfb))))) (q (q (q (q (w 0x268a3a9c8ff0dc5 0x139627284e7098a 0x268c1f584bb09c1 0x12ee43884e5083e) (w 0x1b8a272c37d0eb9 0x30c37142298452 0x1dce25f88f08187 0x2c4a3bfc4250f75)) (q (w 0x20c23cac54b16de 0x132c23347bb8b6a 0xa6c371446787d2 0x1f1605d83ca8537) (w 0x2da2176c2ed0dc5 0x1b8a3eec171013e 0x6bc371435186a2 0xad615a86e2835f))) (q (q (w 0x1b8a15cc2b90dc5 0xb7437142b7856e 0xce619c86e285bb 0x1b8a1a2c3450dc5) (w 0xaf437142bb8576 0x31e15180c6857b 0x1b8a05fc0bf0dc5 0x2a437140ad815a)) (q (w 0x2c605886e28153 0x1b8a05cc0b90dc5 0x31437142b18562 0xbae17586e2818b) (w 0x1b8a178c2f10dc5 0xb6437141b38366 0xb6e16d86e285b3 0xd7214bc2970dc5)))) (q (q (q (w 0xa64371435d8546 0xcfe19f86e28533 0x1b8a1a0c3410dc5 0x6e437141b5836a) (w 0xbfe15182fe8373 0x6f2180c2a30601 0xa8c0e041bd8546 0xd561aa86e28383)) (q (w 0x1b8a1a9c3530dc5 0x1f2437147718ee2 0x1fee40786e28f93 0x1b8a3fbc7f70dc5) (w 0x20b4371480f902e 0x205e44586e29023 0x1b8a40dc8950dc5 0x206437148219132))) (q (q (w 0x20b642486e29033 0x1b8a3f7c7ef0dc5 0x215437148319156 0x215644b86e29093) (w 0x1b8a42dc2a31179 0x148437146218c42 0x21a64c686e28a43 0x1b8a436c9d70dc5)) (q (w 0x286c371478f8f1e 0x220648686e290ff 0x1b8a443ca6f0dc5 0x2944371488b94d2) (w 0x225e51f86e2912b 0x1b8a44cc9bd0dc5 0x199c37148139026 0x192e151864a8ccf))))))) (q (q (q (q (q (q (w 0x1b8a44eca770dc5 0xa8c591489f9636 0x1e163c286e2914b 0x1b8a05ac0b50dc5) (w 0x229c37147478e8e 0x195632a86e2914f 0x1b8a0ddc1bb0dc5 0x2a5c37145698ad2)) (q (w 0xf6615183d89157 0x1b8a1a6c2a30699 0x98c37148ad960a 0x1e2e3c586e284c7) (w 0x1b8a45ec2a31325 0x273437142d385a6 0xa8e1518982918b 0x1b8a466c9290dc5))) (q (q (w 0x29ac37140bd817a 0x8601086e291af 0x1b8a471c9a10dc5 0xecc371416182c2) (w 0x43608686e28767 0x1b8a3ccc7990dc5 0x15fc37148f594ea 0x1d0c20386608aff)) (q (w 0x1942330c5dd0c26 0x18e406e837306f2 0x141a003c0070c5e 0xdce2a6858907ea) (w 0xcfe14c833f0575 0x19721fac469025d 0x22c5124639885e 0x170c2178ad51172)))) (q (q (q (w 0xb7a045c6730982 0x2ec41c42df863a 0x9fe2da827e8cbb 0x2594371c3350d51) (w 0x177455d48398e8a 0x11d436948f78526 0x11d644188c70e86 0xcbc23a847b1105)) (q (w 0xb042c9890888eb 0x17b426586188da7 0x72c4f245ed8b86 0x2b545028ad291ff) (w 0x249437b490593a2 0x241e39486cf0e42 0x2b4c4f488af16dd 0x65c44c490d885e))) (q (q (w 0x24562ce82b89223 0x1b4a370c4c10dc1 0x35c16246d38396 0xfcc2a340d78392) (w 0xca42da85fb133a 0xb160e587fc8393 0xb1c018829501b9 0x72c29586d30fbe)) (q (w 0xdac32786770c6e 0x3760c585688063 0xca43cb848f0e51 0x14ae2c885f8852b) (w 0x7ea23cc4790f75 0xcbc3b341fb891a 0x10c621883ea8a8f 0x2562020c0410af5))))) (q (q (q (q (w 0x15b43f745698b32 0x15ee43883ea8adb 0x9622ccc5b10fa1 0xcc0e946378b72) (w 0x74e18d8b668067 0x18e03180bf0295 0xf7a05fc21f0fe5 0x52e2de85a5086a)) (q (w 0x87e25784b507c5 0xf8e48e823b15d5 0x52e2dd83e90295 0xbe3fa802f0eb9) (w 0x4ba21ac4910f49 0x9e2097c095067a 0x2d3c2f842798016 0x12fc2c685a5876e))) (q (q (w 0x113a3d2c48d03fe 0x1e9447847d187b2 0x169430347a5891a 0x1e941ac85a1085e) (w 0x169624681ff07ca 0x1dbc0ff83b709ed 0x1f420ffc48d169e 0x79c26e843d0812)) (q (w 0x1a7425f8ad5085e 0x16940ff86a300e6 0x1b520ffc48d09c6 0x13438942f785ee) (w 0x1614584853e89c7 0x109427383b914fe 0x124624885510c16 0x229227bc6e70af5)))) (q (q (q (w 0x87402f858504aa 0xd642488b651322 0xd3c1db83b90546 0x197c2ab87b3067a) (w 0x10bc48284f71172 0x13e43858ad315aa 0x173424680730bd2 0xd620ffc1ff09c6)) (q (w 0x272c4e885510b1a 0x7fc246878f0b42 0xcf60c38b7284ab 0x1d7432283671431) (w 0xa3400280890486 0x90e24685748113 0x1dc401387cf02c1 0x2912013c8e3055a))) (q (q (w 0x78e07e81e3072e 0x17ea00fc01f109d 0x49c3ce434f904e 0xee61b587e6876f) (w 0x1246146809f0b31 0x1c32179c2f30da9 0xbb44b188c3153a 0x138e385842f055a)) (q (w 0xd1c19c83f510fd 0x208444b886d001e 0x13de15682ed0e3a 0x11943c289cb093d) (w 0x66401c88b101f2 0x3bc4e4811d0fda 0x20841fd82ad05da 0xf34271453f912e)))))) (q (q (q (q (q (w 0x1c2c410853f09ee 0x84e10986d489c7 0x13da0dac1b50da9 0x1d3436144f78042) (w 0xbb429f84f68aaf 0xa6c15c44f78e16 0x25144b340a98152 0xc641a2894f08ca)) (q (w 0x14fc11e89130f92 0x135c1768897085e 0x13dc15685ad0bea 0x8f2271c4e30e16) (w 0x272c17682ad0a7e 0x1c4c38584e30e2a 0x142271c70b110e 0x27bc2714051832a))) (q (q (w 0xa643a34195809a 0x22b40ca81990f22 0x108400e44f785da 0x6fc21f89f116de) (w 0x95c48888cd112a 0x24c40a82731092 0x138c22281030c42 0x13dc19c8345068e)) (q (w 0x664176811b1392 0xa1c0ad83c0803b 0xbb408d801d1502 0x2724030401d8332) (w 0x6641768a9d0042 0x204c081401d803a 0x111410088b70127 0x287c40a4103868a)))) (q (q (q (w 0x1114176809282b7 0x8141e0838109c6 0x48408d810302b6 0xd1417684e31392) (w 0x65427b801d0332 0x72049c153003b 0x24c389401d9156 0x1b5200ec2ad003a)) (q (w 0x1094553405580aa 0xd3c41940938926 0x2dc47e41038b6a 0x280c52486ec82a7) (w 0x56e00780ef0b86 0xed43e0854f0b09 0x1bb41658aff070a 0x10b421d83cf023e))) (q (q (w 0x3e44f4882314f2 0x1440ad89f91406 0x3c077811f0332 0x1bb2028c9a91596) (w 0x3c50e80510b96 0x20e438b40519596 0xcd4358415b8e2a 0x740cac71512ca)) (q (w 0x81610786d48403 0x56a107c2fb0e25 0x11bc046821b0f36 0x7404b83fd07d6) (w 0x7404b815b0c06 0x86e5028602811b 0x1c5c19a84ab0f05 0x23410d896f12ca))))) (q (q (q (q (w 0x1ca2046c01d012e 0x2c5410d825790ea 0x7404b8199011a 0x26a43b18a1313f6) (w 0x3bc08f811d0fda 0x23621d8051041e 0xdf455c881d0da9 0x1c443618717003a)) (q (w 0x2874411815b079e 0x80210dc4a1003a 0x133c1f583fd0ec2 0x1444d4821b046a) (w 0x25c08f81990fda 0x10ec10780ef023a 0x28cc18b4201811a 0x1140e186050c02))) (q (q (w 0x105c20585970b3a 0x29e424f89e907ae 0x7408f81991046 0x1fb44d48465025a) (w 0x652022cacb01de 0x11426783eb092e 0x25c3f6820108ca 0x14410780ef023a)) (q (w 0x12ac3714045803a 0x56c4b7871712ca 0x4b412b8b14825b 0x1d8c4fd808d16b2) (w 0x26a400e820f008a 0x47c0cc87ed00a2 0x116077811d012e 0x133c1a4859f13b5)))) (q (q (q (w 0x8ec324405187d6 0x36e06d87f4811b 0x132c096c98907d5 0x1bc543415b9176) (w 0x19da0afc16302be 0x8062f98195880e 0x292107c591103e 0x86e01780a5802e)) (q (w 0x1f3a11ac2dd0f79 0x5bc3544257821a 0x15c340427382ea 0xa1e354800f02e6) (w 0x5b400780570cfd 0x484071828702ce 0xab40b2811b1392 0xab4437405785b6))) (q (q (w 0x46a02bc2db00ae 0x2dc16d816d82ca 0x48416d825700ae 0xb6c02b80b702ca) (w 0x95e532868880af 0x3b4071800f1132 0x15c16d816501d2 0x15e02b870c850f)) (q (w 0x15c0b681750d55 0x1a6c02bc2db050e 0x5d601b8b4082db 0x5b2143c16b0d85) (w 0x1cc359417782ee 0x15e02b834a85bb 0x57c404835100c5 0x18c0ba800e85db)))))))))) (q (q (q (q (q (q (q (w 0x1d5c034898b101e 0xb544fb848305da 0x5220bac42b052e 0x20dc4aa81590906) (w 0xe4440780670502 0x872033c42b072e 0x20dc28c80691316 0x57c03781750eae)) (q (w 0x10ac031800f01e6 0x1a43ab406380ce 0x203c09e80751086 0x4a431140698856) (w 0x1d5c4fb807701e6 0x1be21584930906 0x18c09380ad028d 0x15c033806900de))) (q (q (w 0x5e4386817702ca 0xa1c0b6405782da 0x2b54386405780ae 0x18e21789f9001e) (w 0x2dfa033c0730ddd 0x11fc0cc87af097a 0x1be2e58a4080d3 0x10fc21d849b018d)) (q (w 0x1de00e869a80eb 0x582056c1050a3d 0x44408640c7803a 0x4461f28382821b) (w 0x111a093c5c308cd 0xca432a41298312 0x51e2b084f4827b 0xf8a0a4c5af0449)))) (q (q (q (w 0xca413f41598482 0x9e00e802682bf 0x236a005c00b0051 0x6341de40298bba) (w 0x5b6300856c82c3 0x1b520bac1a50c81 0x14f436a417785fa 0x89613d86d482f3)) (q (w 0x1b520d7c1af0da9 0x14ec36a427b8506 0xa0629c86d484ff 0x1b52141c5310da9) (w 0xb9c36a42878a6a 0xbae17586d485cf 0x1b52142c2850da9 0x9bc36a427184e2))) (q (q (w 0x17602e86d484df 0x1b5202dc05b0da9 0x14c36a405980b2 0x6ce0d986d480a7) (w 0x1b52172c2e50da9 0x81c36a42d985b2 0x75e0eb86d4840f 0x1b520ecc1d90da9)) (q (w 0x77c36a41db83b6 0x6c60d886d483bf 0x1b520dbc1b70da9 0xbc436a41dd83ba) (w 0xbc62e786d485db 0x1b52105c20b0da9 0x84436a42098412 0x7ae0f881ea8423))))) (q (q (q (q (w 0x6fa0f6c1f103d9 0x7c40de41bf83e2 0xa260f88288837b 0x18217ec1f10605) (w 0x7c417f406183e2 0x7c60f8830085ff 0x140a018c2930061 0x8cc0de4301836a)) (q (w 0x1c5a119c50309fe 0x45410943038b8a 0x22fc16641138226 0x33c15243178b8a) (w 0xc2c1ae40cf81ce 0x11c42c8883a81cf 0x14142a082d70bf2 0x7aa067c0cf0342))) (q (q (w 0xb6c13141eb84a2 0xa041804263852e 0x5dc0bc85d885af 0xce62dc88f48603) (w 0x170c26083e1047d 0x55407f4347885e 0xabe48e82ae81ff 0xb1c1498247041d)) (q (w 0xdac2f985b30586 0x25a4007420f8bba 0x2ad21a5c2e500b6 0xeea1a7c5cb05ca) (w 0x9c410e435185d6 0x77418b4383844a 0xf24283431785ca 0x16c56043858a9a)))) (q (q (q (w 0x2adc587811e8723 0xe5c177800e872f 0xed603986a485df 0xeee1cb8055001d) (w 0xb2a1dec0550089 0x7521e0c1dd01fa 0x172c21780f913d2 0xf2602e811e83ab)) (q (w 0x1bc21ebc0c90eb9 0xf8606480f109ca 0xc121f1c45f0e19 0x1ffa210c52d0652) (w 0x16e45a1442b85c2 0x75607881d4885b 0x20b440381ed0599 0xb6c14b82631376))) (q (q (w 0x10fe156801d0b8a 0x15742c989311235 0x111e0e585111212 0x2bba233c1b311c5) (w 0xa14109446f80b6 0x13ac0db882a88ff 0x26cc15b41b78506 0x2cd43f84483887a)) (q (w 0x1ee4022449386fa 0x11621782e10012 0x1b1a271ca790879 0xf40b143e187c2) (w 0x2d643b54163889e 0x139621789f913f6 0x139426a841516c5 0xef213ac54b04ea)))))) (q (q (q (q (q (w 0xef6004842f05ee 0xd3c108829d0705 0xf34410434f85ca 0x47c0f880b8882b) (w 0x59449e44e58232 0x13de069864289eb 0x72c4af84a115a1 0xe5e56183968a07)) (q (w 0xaf2207c40f15ad 0x5e205cc0b90366 0x141603e878705fe 0x13541a18aa503c5) (w 0xf3c1fd83fd0546 0x27fc03a896313d2 0x16f4006800901fa 0x197c03e8537085e))) (q (q (w 0x1e84060800e801b 0x10bc4e140758646 0x78e01c80f88183 0x16f42dd842f094a) (w 0x7e011801e8647 0xd2a0f1c03503c5 0xb6c44f44a583be 0xa6c0da82b88a0f)) (q (w 0x7b214dc2ed0a42 0x3dc4b482cf04a2 0x1e8c10841ed853e 0x872128c2cb05a2) (w 0x1ea414e82cb03ae 0xc4c04a42cb8f26 0x36c09843138866 0xbc1d58893132a)))) (q (q (q (w 0x36e1b3828d09a6 0x4c60ef82870421 0x6600d80190491 0x221200dc32116cd) (w 0x812219c1df0506 0x26dc105425184a2 0x16423f4511859a 0xdbc2b088c688ff)) (q (w 0x8ae204822a8a33 0x1fe40fb804904d5 0xc7c425809d073a 0x69c55184130662) (w 0x1261468a93167a 0xdc10e81af0425 0x8c40e041f783b2 0x15ac20685868463))) (q (q (w 0xcc60d7820a84d7 0x168c1a281af0569 0x15ac2678619128a 0x18f21cec2eb0b86) (w 0xd2c007885d081e 0x2cb21a5c05500b6 0x1ea0edc28703b6 0x27ec3bd822f04a6)) (q (w 0x12fc1ea84191506 0x247c144858480f7 0x29f43db422f8aee 0x161451a838284a7) (w 0xac0de42898b02 0x1622204c559037b 0x1036140854f044a 0x170c26086651475))))) (q (q (q (q (w 0xf34122822a881f 0x8641cf884f049e 0x10dc491810b001e 0x554479842f0cca) (w 0x17bc370867313c2 0x170c11f84110c32 0x14bc46e410b8982 0x24cc401824c849f)) (q (w 0x1044207424d8aca 0x1304217823f0c3e 0xbdc0cc83c2873f 0x106617b8a728787) (w 0x1a428fc5df07d5 0x1064438830b06ba 0xbdc0cc833b0786 0x17a034c27b003a))) (q (q (w 0x7dc105405f83b2 0x21c444d83ea83b3 0x15542c241f78332 0xdf455c430b884a) (w 0x1cdc37b86cf0677 0x21c44ab435d8e7a 0xfaa298c1991452 0x62c1fb84bd10f2)) (q (w 0xb841c883ba8317 0x2c920c9c1990326 0x24c1f543bb897a 0x24e0cc887910f6) (w 0x64c10587bf0831 0xa1c13d82f70786 0x66429888710776 0x6c42a789ce87ef)))) (q (q (q (w 0x7de26281f68a6b 0x3a29cc1b10a01 0x14f602a853b80b6 0x6bc3fd453f853e) (w 0x77402982088a9b 0x77407e80bc80a7 0xd4c2a640bd85b2 0x267c22640fd85b2)) (q (w 0x187430f85a11426 0x14ec10943538b86 0x2d419f827103b2 0xbb40548281016e) (w 0xb9456640b5836a 0xfac20f8a3883b3 0x9c614081b506e6 0xfac265848904a5))) (q (q (w 0x21645d849d010a 0x6e00d893502bd 0x57e16489b70411 0xeb401782210b05) (w 0x5bc1b489fd0476 0x12941284221908a 0xf6c0ef80f105ca 0x4c2129c28309d6)) (q (w 0x38c1c9853d0706 0x1d441728a9f14ba 0x4c62b2828703be 0x167c1268349166d) (w 0xb2636f84c113b6 0x38609080e10a79 0x1462b285ed00a1 0x1421a4c5c112f1))))))) (q (q (w 0x9ec2b2828710a6 0x209405b811680a3 0xe0c40041178386 0x13241ca87790692) (w 0x1b7c14385650b82 0x1ea41c183308693 0xb640ef8a5d0726 0x111a198c287052e)) (q (w 0x114422785a107a2 0x59c47343738b86 0x2ddc064837282cf 0x6360c68986872b) (w 0x7143ae84f709a5 0xa3406b884506d2 0x7b7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1744443222983347055652775141621764),(5,544759511011577729990475849861),(6,5152358512251300070831924188340277),(9,468396903785209861),(12,544973491754409989),(13,2535588432771522699445232151658516),(14,12953264180),(15,14429528197),(16,828746453270700084),(19,120958561230900),(20,572025876515356719),(23,34088551882759),(24,11602018592498214711982074808562220610060055461912),(25,21460573363691889757585447),(29,113260906135695),(30,15436669071),(32,9076694405056833142919),(33,140203236565127),(34,968380035038912647),(36,299612925304902570389738430493),(38,2040001),(39,4685941425712012869679),(40,1148544913002471464),(41,55617340003327623834951720),(42,84121834545192),(43,100609676443681),(44,79723788017704),(45,84121834528808),(46,84122371432488),(47,52896666505286962776145960),(48,648593671881523241),(49,9335160508865586544736),(51,1139528365683712054),(52,77078319172861790747041832),(54,571992890830938144),(55,7932924208294592167999),(57,16979533911),(58,139102650605702),(59,12952436760),(60,8301967165713808564359),(61,8781690634309157380249),(62,16712007895),(66,1148557007630295197),(68,252559415088166876883751968787),(69,140204712927447),(70,30829416361257694270636036),(71,1040457422702567571),(72,127008962699471),(73,1013428126611644569),(76,123708011634809),(82,1365185175439756402694),(84,828752501658509364),(86,14362288153),(87,15100780691),(88,10000425012),(90,1031410636598706216),(92,6936804518167793008680),(94,968374534258720808),(95,4279914871318385139757),(96,1108011966599970950),(97,10537312308),(98,10000310324),(99,7785350241959946649652),(101,309503145848709327832360493081),(103,567044850050027677664407945269),(106,2089303610390326816050881071562756),(107,247725470047789063),(108,572004985794387999),(109,35062058795060036347797551),(110,1013416031379775540),(112,55616491376532992619085864),(115,9298019304593834606645),(121,100615985488004),(122,1040455223410417811),(124,135254360244374),(126,1139511322648936488),(127,57732923226604486394003590),(128,851250156950986844),(129,7748195527985669267509),(131,2398355985746165424149),(133,77078319172873887052988569),(134,689133765310586932),(136,127008962724045),(137,70124191530241297738801192),(139,455612413013654104781242163253),(145,36874525164759746403885085),(146,1048257536285724293920558600276517646350991364),(147,140203169374423),(148,1013430876330254481),(149,16980574295),(150,140204712870094),(151,344401981046658782732799406614358105686163),(152,1148544910854660136),(156,4464530930843183751197),(157,4280108551391263760425),(158,6789203543979815608381),(162,572010482681241625),(163,4685941425715099918383),(164,38388007003775639980097581),(165,136904298946775),(169,123707407442073),(172,572014334193311791),(173,140204712911063),(174,572025878662783005),(175,472950223541218124266982146088),(176,5792966772361092284561),(177,69521425950588288814538902),(179,292763116058697757),(182,76473118375285377283366964),(186,215419098289421144135301373970),(187,136901614051368),(188,16712015912),(191,125354258776196),(193,725166961448943632),(197,123709488111775),(198,66498484090637877402304657),(201,1013416031312617512),(202,4095636603756207259692),(212,454899300049502253),(215,95118829191208),(216,125905692565544),(217,90718635196456),(218,125905154768936),(219,127008962027560),(220,125905692565556),(221,1044961019980455988),(222,887303695665373225),(223,1026915284114505769),(224,1026915284114505781),(227,1139548157161881652),(228,110016861820443816769265708),(230,490925348289355796),(231,572013781216280623),(232,797206957395509303),(233,522453294862737428),(234,8486470652292232568985),(235,100617059360808),(236,7932924198398114988072),(237,1108012517094187048),(238,100616522227752),(239,127005875298344),(240,1143983032949768252),(241,135254359744647),(242,10201538657),(243,123709957873821),(244,1139537163924217958),(245,860287595594170409),(246,609136020495963651069638131753),(247,1035927981531652233),(248,9150449853405432553513),(251,1148541615004459161),(252,3837215523849904463880),(253,1139532216121892960),(254,67102725648525156399825031),(255,139103321989173),(256,2576168107864461350941290377101356),(257,1744440747103489872843257378029572),(258,8560118003803140194344),(259,128105520898088),(260,6789194543930004275240),(261,8560118009300832780328),(262,16711360566),(263,38388006918205595376345110),(264,8560118009300832550952),(265,8560118009300698333224),(266,216057927548972),(268,864796144030818462),(269,153521189556928375632842383381),(271,1837538473331490847),(272,30831187361287559513964575),(273,631423777755140872551546732710),(274,11879686184),(275,9076816011044274528403),(276,123709487816756),(277,129756265242800),(279,345768926414258358594878222341092171448361),(280,1026924629963341877),(281,70126147164355527891656745),(282,140204444147764),(286,7932946729590055813172),(287,135254830145734),(289,139103523578044),(290,1135037413527888044),(292,544965795038658580),(293,4686036011203349094429),(294,1148555909259911376),(295,1071983720276959437),(296,609136623815170812868958421032),(297,74357461333504272507281448),(298,16980385985),(299,1008893187613794337),(300,1148557009710989532),(303,292768063793922065),(305,103366375186484),(307,15101255840),(309,1148545462758400176),(310,119860794851527),(311,97318524297256),(312,77077470622648143599534120),(313,711654509541597217),(314,42208120882845048719664514126784438407),(316,819742003801809029),(317,12953460776),(319,136904835899432),(320,15638241320),(321,128108608659496),(322,11879456808),(323,15638257704),(324,74962182529262065777508538),(330,9298154361448183603253),(331,12282388532),(332,12550823988),(333,689132116713570344),(336,4611978782643293782047),(337,702645114753835061),(338,32988905898004),(342,10268876852),(343,38387896039554180803002384),(344,103916265185332),(345,74357424422001724364054665),(346,846777896962129972),(347,846777896961998900),(348,828760198978109492),(349,846774597487591476),(350,846777896022474804),(354,4685936901221664596009),(356,1148545463832289495),(357,9408668240540165390376),(361,74356022284786945529905204),(363,1031448572635545640),(364,101717106917416),(365,101717107744820),(366,1139528363938881564),(367,1842040971433844782),(369,8117035822322813411369),(370,101717107744808),(371,136901614297128),(373,106115287646248),(374,101715093651496),(375,57430765657760713921413252),(376,136901613223976),(377,2039848),(378,16711360564),(379,106115288473640),(380,995365345026842732),(381,16711688345),(382,9150449853405433364521),(383,7084382990301290471465),(384,16711360552),(385,16577388670),(386,4612154448317998604329),(387,128107198849172),(389,1071980420131061933),(390,4686035998006323879967),(392,136904097628375),(393,628949711360424896934249136275),(394,4685864843627626668057),(395,77077802506396240417185832),(401,1121514515386777737),(405,292758717542432797),(408,1148544910853832744),(411,4612140932571314167849),(412,140204443902004),(413,4685936895723972141087),(414,139103321710745),(415,842263300809064500),(416,139100906020916),(417,139102986289309),(418,106115557072948),(419,631418941572174994578355667078),(420,1148544913673281576),(421,8486470648441861120040),(422,76472860093818156591759413),(423,70125630461850188782829608),(424,7121298999746991915048),(425,1148544363716599998),(426,139100905775156),(427,139103321825437),(428,1139536065151516876),(430,628949710769930917195077296169),(434,1819524072808636460),(441,631416523351308100938479624233),(445,8412152194057900466201),(447,5755956161480732614687),(448,106115691282591),(449,12483698728),(450,127558718431396),(453,7121271962204766388360),(454,16712122597),(455,15503900824),(456,8301904129062719234088),(458,631416523351100934802643525673),(459,828762947488784520),(462,9408807865324161892392),(463,9408947489559142916286),(465,9371806280889344049310),(468,571992890830880815),(473,103365100068916),(474,684615321202122776),(475,7932901679850490855571),(476,38388007003774538052198453),(477,1013432525396377759),(478,968380033025499176),(479,9335043399330544484511),(480,7932955736791659372584),(481,8301904131263286157352),(484,6789122479188201316392),(485,123708816654469),(491,83017289097269),(492,5756068781163868618805),(493,35061247093280947623419908),(496,554662123192514910529805615157),(497,15033376793),(499,8523409191831168762004),(503,563017031415865413),(504,8523409193480436203668),(506,995397782834741403),(507,76775312954707036444237864),(508,16980254925),(512,562985691240636436),(516,5132024103121443125865275728502825),(518,125908041441320),(519,9408875429215654789326),(521,3837170492802037260324),(522,1031442522436575284),(524,8301904132362797785128),(528,4612231009511999447081),(531,123709689569425),(532,14631444625),(533,869295344135151769),(534,140204444147865),(536,14161658060),(537,1040457421293019176),(538,139103322087612),(539,1148541614467260563),(540,995365345026801724),(543,631425590848506180246937436201),(544,6789122479188066156560),(548,38387232159450402621153321),(549,4706091023448653364388929567383605),(551,122060220711062),(553,1108003719121936531),(554,562979093835128857),(560,563013731471810620),(563,824242853374230568),(565,2287643987311497232388),(566,1148544913942167758),(567,828746454143115304),(569,15053106167432971141196),(570,21104030033898618830230241173674639389),(572,4612122900580148682772),(574,3542193746400837730332),(575,8560118002702353473576),(576,139103322218702),(577,519990433655269480112784834612),(579,14698127508),(584,4464404830053617344537),(585,572017629506822169),(586,1139547610023649437),(588,14832746653),(593,69825498669118),(594,69823399006939383589814312),(595,1144031963700273247),(596,572024229798355023),(601,1148544913673674942),(605,17114603680),(606,123709756276895),(617,35061247124809994245414953),(625,76775054691292153923223700),(626,5030513005692728290866909575946281),(631,4280131071041889673284),(632,37783211800350326656507945),(633,463926291520200745),(634,103914653884478),(636,139103321989273),(638,7932969247590541836447),(641,532352604752062255020540092457),(642,9187446928192572686389),(643,76775866167856072209104948),(647,727940178971584252433408524294),(648,4990047223805073543605530114949160),(649,9408961002007292469438),(650,4612208471721847963684),(651,4686035980413466746921),(652,572025879065534511),(654,8322490455),(655,1148541614669004960),(656,15302025268),(661,563013732343971891),(664,123709957873817),(665,16712007806),(666,127008962355240),(668,8707908163813707718696),(670,84122438541352),(671,824257148368265256),(674,968387732626989209),(675,4686036008453496381469),(683,711638568502304823),(685,2039872),(689,38388007003774538052255804),(692,1148548762098712766),(697,4612140917727571648553),(700,1139528366354800704),(701,123709689544864),(702,9297731023634443018295),(703,120958628175924),(709,1031448024357421262),(716,4464404828953904390164),(725,127008492937414),(729,563017030409134125),(733,2040039),(745,4686035980413466746909),(752,563013731270271035),(760,16644751385),(763,572025880273846364),(766,562979093835259945),(767,1130521714037350462),(770,9335178530960208158913),(776,8412728730129971986462),(786,76472675441731484377055377),(787,571987391796207641),(788,218254266122244),(789,9298230997419579277484),(790,213858904293420),(791,222652312633348),(792,3318039),(793,224854020571180),(794,571987392802971689),(795,1148557009912316124),(796,1031445275578392782),(797,3320765255823988736044),(801,19647295310230786880356356),(803,13758783636),(805,864795044049289269),(806,3252551),(807,217707194990636),(808,222105241501740),(809,14765711508),(812,3318085),(813,3318087),(814,125908846583941),(815,2072795),(816,314474552452529780388885151774),(817,5829635045886955806761),(818,1148541614467727495),(819,1031424930250530868),(820,7674552683927042113669),(822,4685909879623765975069),(825,140202833797270),(826,139103724937380),(827,4095636594410358423596),(828,69218235035286125534937148),(829,391848905400557599),(830,1121520017173307552),(833,4021822604766240948252),(837,79169199677481),(841,1035946124077375622),(842,16711983319),(873,3837386676580274069545),(875,126457864577158),(876,98531513050719486512644174),(877,123708212748441),(878,1022421581367271574),(879,140203236532443),(882,125908510998661),(883,123709756727456),(884,9076834035889151336582),(910,7932969247588931018900),(911,1139548160517578940),(927,292766964819157021),(928,127008022913159),(929,69827377741886),(930,572025878461472799),(932,1121516718168203417),(933,3837386676579804192790),(934,572025878662799391),(935,314454301432251563378183651334),(937,846777896961876020),(938,140202833862860),(940,16846127252),(941,139104060407956),(942,34088551882774),(943,572004985123282975),(944,140204713017564),(946,140202162249881),(947,572025879938170940),(948,87421443301508),(949,139104798736604),(950,8301863582922177691784),(952,120960373170228),(953,123709823836367),(954,869283249036984350),(955,455608181404255965171851526174),(957,1013428126947205273),(958,9076811512392851906713),(959,139103322226893),(960,572008834085085206),(961,869283249036443676),(963,16711868600),(964,76473781926588440723759145),(965,103366442246196),(966,10000318516),(969,9408668240540568223894),(970,1139537714687459534),(971,1134992872366907445),(972,127008962355252),(973,139102986444974),(975,5866771764703707332743),(979,7932969247039242313863),(980,140200551833772),(981,725165861937872960),(982,725163659088871452),(984,1013396238090027144),(986,1108005919286091926),(989,563000534983155732),(993,119860861976724),(994,123708816695429),(995,118207768879236),(997,689133764974657566),(998,292764215100563473),(999,100615582834820),(1001,563000534513369133),(1002,522450545815232532),(1003,4612235521360111607837),(1004,10268876934),(1005,97317584117820),(1006,292763115857354777),(1007,571992890495352870),(1008,86321931657350),(1009,6789122481387425824901),(1010,4685909879623900274705),(1011,38388007003774538052255797),(1012,571992890025443359),(1013,1148557009711120606),(1014,869295893689606294),(1015,139100905914420),(1017,522450545815232548),(1019,74355727132364972410175540),(1021,846777897297674292),(1022,571992890495377446),(1025,130857454665901),(1026,9408974512256620175567),(1029,9076816018191838306482),(1030,125352446599209),(1032,136904768413748),(1035,846777894210412596),(1036,828760199582089268),(1037,115461875507252),(1039,69825297104947),(1040,118210654576692),(1041,1144037465621373086),(1042,30240126844950),(1044,139103053660364),(1047,1040455223410835663),(1048,9076626847213594787892),(1050,40877493286884628375772194670289092628),(1054,1126035161940942995),(1055,7084252354570109820981),(1056,1121522215726538905),(1058,292764215905927199),(1059,4612235521357964099629),(1061,36572035423906712019771398),(1062,8302025743298712887456),(1063,14430011540),(1064,287220224957064503152223617030),(1066,1022418281489924148),(1067,1144019871287582878),(1068,123708883902597),(1069,1135011021691519029),(1070,118210789040275),(1071,118209782145156),(1072,79167588868105),(1073,9076694401758298259591),(1074,38387490413869084560539692),(1075,391848905400533023),(1076,828760199649271860),(1077,572025877991710751),(1079,8301863596116719902868),(1080,15101173920),(1081,105007051874326),(1082,4612230984222426505236),(1083,9297870651718048931895),(1086,828750302635278469),(1088,120960373006388),(1089,572025880273715260),(1091,136903627317300),(1092,14765711556),(1093,1139534415212519476),(1094,126451958226985),(1095,139105000005820),(1096,9076843046387410083975),(1098,828760198978150452),(1099,120960708714548),(1102,1139548159778988084),(1104,16712122600),(1105,544994935452770372),(1107,139102986289204),(1108,12483698833),(1109,16711606324),(1111,1108009218089869462),(1112,122060220211335),(1113,4464575992129365925929),(1114,8449613206687204286623),(1117,140204712845519),(1118,68916520053189935857958965),(1120,1143998427991883804),(1122,1044961022799355956),(1123,69827377872958),(1124,572025877991792671),(1125,9297978754048064987190),(1126,123709756219444),(1127,9298194926832661831741),(1128,138548934615101),(1129,887265758219247657),(1130,29140346839060),(1131,950360687451996212),(1132,4686035980413466574877),(1135,15033376855),(1136,77078282130749906077515828),(1137,100616321048628),(1138,571992890830749727),(1139,292763116058705949),(1140,571992890360979485),(1141,1144014365272825887),(1142,562985691710218269),(1143,138553766912117),(1144,123709958095055),(1145,140202833838287),(1147,2576175535806227528339347684556831),(1148,562985691240456221),(1149,725163654659670032),(1151,4685936895723166752790),(1152,292768063391260689),(1153,139104932896993),(1154,139103322169532),(1155,9297717512285737893918),(1157,572017632325591071),(1158,9335160512714548895894),(1159,122609976574111),(1161,7748321630426986422324),(1162,1112490274037334068),(1163,69825297080351),(1166,69827176046639),(1169,122060220588185),(1170,123709488029855),(1171,38387232159441056772317225),(1173,127008492937366),(1174,468430992672219143),(1178,4021840609816753848364),(1179,125909182554260),(1180,140203236507838),(1181,120960709066900),(1183,572025876515348512),(1184,108312969494662),(1185,562985691508899871),(1187,572025878662856735),(1188,118203875909655),(1189,35737282273297),(1191,9298167939327006572692),(1192,571992889958408224),(1193,4685909879624235933725),(1198,1040449725516660871),(1199,549710361891531115279700910121),(1200,571987392601514009),(1201,125358419640452),(1202,544968543952085012),(1204,968375087236694163),(1205,463904850170945558),(1206,572025878461554743),(1208,8486502191235196960902),(1211,609133602644441514852582883474),(1214,571987392802840601),(1215,83017289097254),(1216,70126220825214540153864254),(1218,3800308532600386084889),(1220,17114833101),(1223,17114800360),(1224,130307430326404),(1229,123709890969806),(1230,563017030878896181),(1233,15101305038),(1235,572025880273846332),(1237,139103322013844),(1238,139105000005852),(1242,609136020496080732015968829588),(1244,1044961022799061125),(1248,1751935993403244575),(1252,828750302635262087),(1257,16980295801),(1258,14765670533),(1260,8707908163813708087502),(1261,140204511650014),(1264,140202833731774),(1267,571992890830741529),(1268,1108003719927685270),(1269,136904097587350),(1271,16644833367),(1272,14094540948),(1273,1148544913002610895),(1276,1108007568553951367),(1278,436884901674221599),(1280,1139538264443338916),(1283,4686035998007800373303),(1284,69218234859628143518851122),(1285,9335088447419096809500),(1286,139102315061401),(1287,139102650605721),(1288,562985690569449504),(1290,292768064666312729),(1291,995365345026842684),(1294,1040449725516685447),(1296,571992890830938160),(1297,6789226061979496546436),(1301,571992890495352854),(1302,571992890495377430),(1303,1108007568822427783),(1304,120960708747417),(1306,1117020816129425449),(1307,436884902144081949),(1317,8486529200182671515712),(1321,887310291930628229),(1328,71939646596776409689276550),(1340,9371954918371362455710),(1343,1139538264174731440),(1345,123709957546129),(1346,139103322169492),(1352,463926290647785513),(1360,14362288225),(1361,454892702778335252),(1365,8191322730618124664967),(1367,671102868623106084),(1368,140203236565158),(1369,9076870068535266394247),(1372,463904850171043881),(1380,851262251309916213),(1383,571992890025435161),(1384,572008833883758630),(1385,139103322169540),(1386,139103322169477),(1387,126457663250599),(1389,1026941675414061188),(1390,828750302903738518),(1391,8523409190179820527769),(1395,30829748429675369062522886),(1396,125908846616709),(1397,554003234286264358),(1401,436884902143926289),(1403,55617340012335922936791142),(1404,3726535066004918345748),(1405,454899300049461268),(1408,74356059178275094828253334),(1413,140204511649982),(1416,17114800357),(1417,129757876101316),(1422,14942101406429315383300),(1423,1013398437112283152),(1435,123709689569486),(1439,139104127500494),(1442,16711606425),(1444,9187302795410767290504),(1448,1044949476652220591),(1450,126459139006569),(1452,16980353230),(1461,15033098265),(1463,125908712800453),(1464,7268485594932174037033),(1467,463901001746030614),(1468,10201538647),(1469,3800421122591875735577),(1471,1144019320927789214),(1472,1026853704080728105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728312,get4 s2728312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdce0e5897f06e5 0x1ae2223c8d10e7d 0xdce1b488ed06e6 0x212a244c2991015) (w 0x922209c28d0826 0x34c00381a50026 0x35c55c8b770396 0x21f41774007851a)) (q (w 0x1bac00e86968027 0x2ac402181ea8493 0x7ae14685fc8087 0x21639880850d6d) (w 0xd9c1b083290195 0x1b7c12783ea8197 0xc6438f424f8aca 0x10ec04b83fd12ca))) (q (q (w 0x21ca177c49713e2 0x170c1a984510192 0xb940ea4353885e 0x22ec414825887fb) (w 0x48224ec5c31312 0x8f40078141003e 0x27e414d83fb093e 0x225c15682ed024e)) (q (w 0xfee21785c31042 0xf7a24fc49d0e29 0xfea0fec03d03fa 0x1c3422f869b0fd6) (w 0x11344fc83df0822 0x88a1fdc5c3085e 0x1d74412835f0386 0x15c41ea84570192)))) (q (q (q (w 0x1cfa111c42f0b86 0x1c1c36786bb0f2e 0xd4c376444d8dee 0x70c2b48a6086a7) (w 0x324161882506be 0x10bc2e18a1d08a2 0x1bb40f28223051a 0xd4c38682870aca)) (q (w 0xd4e3b281e48447 0x4821fdc22307f5 0x121c02d847f033e 0xa6c1f5800f1282) (w 0xab417689f313e2 0xa1c2178a1d1042 0x88c1fd81e500a2 0x14638683530e1a))) (q (q (w 0x144111c92303c9 0x153c29c40518e1a 0xf0c13c88bc86a7 0xa0412282370432) (w 0x17bc1c1826b0456 0x23cc0aa8619091e 0x10bc207839f0ad6 0x170c11f8673093a)) (q (w 0xa1c164421984ce 0x19402c80808457 0xe0c206819d117a 0x1ea41cd83891246) (w 0x99c33982190726 0x199436b803d073e 0x23cc24785c3047e 0x166217822b081e))))) (q (q (q (q (w 0x81c1e780250101 0x213c0ce827104d6 0x1e34085838311c2 0x1641ce81550bde) (w 0x15ac4798619091e 0xe7c01e86d707ca 0x99c115840f0dd2 0x1443398665047e)) (q (w 0x14621785c3093a 0x24e202cc0cb09e1 0x4ec032c71110e6 0x3c05d86e50e1e) (w 0x11444fc80c901ca 0x10bc2e186ed0d36 0x88c1f180510b62 0x284423540cb8e1a))) (q (q (w 0x324072800f0022 0x11444fc836902de 0x1d9400e86c30df6 0x794028842f0b86) (w 0x4624f80cb0dda 0x42065c1f90d09 0x192008c70d0446 0x203433980c9072a)) (q (w 0x10dc00780bb0dca 0x44376842f0cca 0xfc41b9406580a2 0x8a400e87710df6) (w 0x1b9438a880d00ca 0x1b0c00780630176 0x135c2e18765086e 0x1bb4217866500a2)))) (q (q (q (w 0x79c35840638022 0xa3402c84550df6 0x1494164888c80b3 0x1c42032c01100a2) (w 0x10f44d1882f0e96 0x1c542d680590f1a 0x14437680630d36 0x19cc064842f0cca)) (q (w 0x22c2e1823f07a2 0x275202cc0650022 0x10bc41780639346 0xf342b480ce80cb) (w 0x10841d6870f06be 0x5ac032840f0822 0x170c11f80510652 0x199433980f7001e))) (q (q (w 0x1b0c491869b085e 0x1c542d68059124a 0x18a032c0110116 0x3c1c483470966) (w 0x10bc332867301ee 0xfc451a880480c7 0x1e3444086e51346 0x3c03186fb00ca)) (q (w 0x22c02c892301ee 0x14400886730cca 0x632008c42f0b9a 0x2dbc49d4051816e) (w 0x10bc15689f080b3 0x1c1c50786ae80c7 0x1cc2032c16f02d2 0x164221831916e2)))))) (q (q (q (q (q (w 0x1461f580b700a2 0x132c1f589890e29 0x27c202cc011099e 0x283c35a408b816e) (w 0x33e19483270e52 0x1ac2085ca0f0e29 0x4ee4f8809708f2 0x44644681111019)) (q (w 0x4ea0aac329107d 0x10bc04586b1066a 0x4426784cb07d6 0x1b0202cc69b00b2) (w 0x22e13986af02d2 0xfac02c80630d35 0x16600884cf0996 0x4402c84c107c5))) (q (q (w 0x4600884c10e1a 0x77c1a789690a79 0xa040e04059850e 0x5a600887168277) (w 0x1be145806f103d 0x9620b7c92d01bd 0x19da0adc5c302b6 0x5e42e8418d8482)) (q (w 0x79e38981c18b7a 0x1d8431b84cb167d 0xa8c06041f99176 0xc9c4a9420787b2) (w 0x88e14185008433 0x1bb2115c2e70bb1 0x13cc38742378faa 0x1c5c09384cf16de)))) (q (q (q (w 0xf142dd830d0e22 0x90618888890d86 0x1c4438785290609 0x222426884cd16de) (w 0x9042dd83290622 0x90623881e70e26 0x91635080b70d6d 0x22d212cc8c10d4d)) (q (w 0x16ec388426b89a2 0x1cca13cc71304e3 0x14dc17f84f3010a 0x1f43c383c5016e) (w 0x21609a88890ca6 0x167c50081bd09fd 0x3428241bd935a 0x3403a42a380ea))) (q (q (w 0x135c151871480eb 0x1c4c13c80850c1a 0x11c41d281e70482 0x81a042c4711462) (w 0x16ec217865313aa 0xb1439942078b7a 0x1f45a285370dda 0x1a5439842a383f2)) (q (w 0x81a151c2070546 0x234c44442c988e2 0x11c404282a305cf 0x9e4389824103ce) (w 0x14dc2a581bc810b 0x99c09f8904837b 0xb9c392813f950a 0x7041a18217037a))))) (q (q (q (q (w 0x21423885bb0e22 0x279c13586c6837b 0x85e194869f0e4a 0x1a5430889e70d41) (w 0x85e1948445042e 0x9063958b110e49 0x90434a84c10e65 0x13cc3884217842e)) (q (w 0xc4444483c5042e 0x52c59b42178b76 0x28c410b81c08483 0xa8e2798732842f) (w 0x11c40de82170e29 0x22a418541bd810a 0x8bc2f5821d0aee 0x109421a86030c96))) (q (q (w 0x16ec3b983eb0aa2 0x9020fcc65f03f2 0x85e26084dd11e2 0x7e2120c1bd0591) (w 0x2d1435f41f9874a 0x5941d6836b06e2 0x109426e84e70986 0x1e5c3b9814b07d6)) (q (w 0xa8a0fcc70d03f2 0x12fc25c83c516de 0x7e439c83111112 0xc0438682170b76) (w 0x21423881bd0482 0x224403040858e26 0x197c3b983ea837b 0x65c1e441f98efe)))) (q (q (q (w 0x1c4c042855a842f 0x12e425f8638810b 0xa8e17d86fa8483 0x56e45d8b5902b5) (w 0xb26246824103f1 0x1c74055c0ab0a79 0x1b92173c0eb0716 0x28c10142ff8176)) (q (w 0x162051c28d013a 0x159c03d405985ca 0x46c053853c80f7 0x72c42240a7823e) (w 0xc2e25584d88407 0x1b22188c37f0d85 0x266c1204343924a 0x3bc4f44241897e))) (q (q (w 0x9044914347801e 0xd3e2ad87128483 0x7be10581ef0425 0x1d9a096c8bb0259) (w 0x3ec18843698652 0x141400680750182 0x135c1d285bd0b76 0xda2006c34f0e26)) (q (w 0x3438787150b6e 0xd3c04287130d2a 0x1234103400d8e2e 0xd0c3924075827e) (w 0x1d41b4871481f7 0x1a54386870f0b6e 0x341a780850e26 0x27a43e1400d8e2e))))))) (q (q (q (q (q (q (w 0x1c54194833680eb 0x49c0bc812d0e1e 0x342dd807d1622 0x363898085069e) (w 0xba45a4815703a9 0x208c53c8ada83ab 0x1a4c49189e90012 0x3c42de85bb085e)) (q (w 0x5dc0bc85d6840f 0x1fc11741778b7a 0x10ec30583ff0c96 0x2d642a883f9022a) (w 0x2dc17d85bb0baa 0x86435d407f93e2 0x1e5c3dd873d0dee 0x25c05b807f03aa))) (q (q (w 0x27a401e83eb13e2 0x10bc4f580f90646 0x5dc15185bd0b76 0x1cda01ec74901d6) (w 0x19b435c407f8a2e 0x19b435641d58d96 0x7560ea82c50d7e 0x1ce437c82030da1)) (q (w 0x28345a281d5045f 0x1bca0eac42f0b76 0xc3437b407f80fe 0x1fe03f82c50d7e) (w 0x8ba103c841040d 0x16ec0ea820700fe 0xf40bb82a309ae 0x43c08a8074807b)))) (q (q (q (w 0x16f40a582670baa 0xf601e870d085e 0x1bcc39b85730e59 0x72c42286ce80ff) (w 0x1b240d38514822b 0xa3408a85b50406 0x5e4151807f0dda 0x1d94216807d025a)) (q (w 0x16ec01e81271622 0x360428713001a 0x146a01ec4eb0445 0x1f627581df0506) (w 0x17743b386830bf1 0x193c1b2825e80ff 0x11c02586290c5e 0xb4429f8250808f))) (q (q (w 0xb942e4828703be 0x21624d86248097 0x61c43780ab072d 0x38c29e411585ca) (w 0x49e218843c81c7 0x2c3e780af02c1 0x2dc36d819107d2 0x65c02e8396825b)) (q (w 0x52e151869a80bb 0xd3a006c00d0e15 0x14ca0b0c00d062a 0x1bb40b0871302f2) (w 0x58638981790456 0x5840068b7b0dd9 0x116c006417784f2 0x90c18c82e2801b))))) (q (q (q (q (w 0x149429b848d0e1e 0x16fc0b088a10e1a 0x36006871302ee 0x5820bcc38d0e1d) (w 0x16fc0bc8329060a 0x5e4294871302ee 0x9e41a7800d0e2a 0x1c4c0bb85bf02c2)) (q (w 0x15ac40187a8801b 0x340a5416193c2 0xc0434d414b8e26 0x1a6a0bbc713001a) (w 0x179c3c4400d801a 0x2ae413c41798dda 0x1c5c0a5836b02ee 0x5de389800d041a))) (q (q (w 0x2c4438781790e29 0x9c40068b450602 0x1bb20bcc71302ee 0x2d141808b111702) (w 0xca43898177001a 0x2b9a006c14b02f2 0x41c154414b805e 0x1f2083c00d0b62)) (q (w 0x7a439b407d8b92 0x5e616e86ba82ef 0x1aa20d3c2550df9 0xc220eac6ad124a) (w 0xa3c48b8377029e 0x14320a7c5dd0642 0xb32019c50b0066 0x69c39041e983ae)))) (q (q (q (w 0x16c429582a8834f 0x217c4864203801a 0x1be2103c5cb15aa 0x1c82106c6ef0022) (w 0x1b42111c73d0022 0x1bf2115c6c50022 0x1caa117c7090022 0x7e2121c7190022)) (q (w 0x4fc48341f9891a 0x190c08341d583aa 0x13c1b58a2b005e 0x13e04d80a1051a) (w 0x80a033c0670ded 0x74a04dc333039a 0x1e6a050c00d0b62 0x152c0ed89d9090a))) (q (q (w 0x171c143809109d6 0x16c405f8a20820f 0xbba05fc325001a 0x3416483590bfe) (w 0x1fca0e6c42f06d6 0x28b42e984010436 0xca400685b106d6 0x3dc14f8b0083a7)) (q (w 0x2443ca40f78b96 0x2c4c24084088407 0x13ac29786750a96 0x584021421b8122) (w 0x11b4297841f0966 0xa3c18f82a88087 0x1c620b0c00d0b62 0x95439541a7834e)))))) (q (q (q (q (q (w 0x69e11181a70022 0x52e1b5814b0ff9 0x97e39980110e35 0x1c3437d81ff0e29) (w 0x1b0a0ffc00d08be 0x1c2a13cc34d01ea 0x5a4006428f82d2 0xc644f382788547)) (q (w 0x117c3868905027e 0x342e685f1001a 0x7fc3888715051e 0x12844c041ff801a) (w 0xdac3fe844b0386 0x130c142819c84f3 0x7e409f826714fe 0x4fe217852506b2))) (q (q (w 0x7fc222838f02ed 0x11740064177801a 0xa1622f800c83ff 0x1c3216ec9d30019) (w 0x8ba174c6fb04aa 0x5bc08441a7834e 0xd941578631008e 0xeb42c885930522)) (q (w 0x1664474816111ce 0xc9c0b884910fba 0x181a023c00d013e 0xc6438685ff091a) (w 0x28b402789650192 0x13e00682e906d6 0xcc287855f07a5 0xdc42ff860682c3)))) (q (q (q (w 0xc6408480c901be 0x16c415582a9002a 0x40018445001a 0x194432d81608007) (w 0x75200ac2150c8a 0x542c9800302d6 0x1944318848d0002 0xe17484450142)) (q (w 0x6b415283191209 0x284316863f0006 0x2b3c0ea400385d2 0x13c386800311aa) (w 0xe1748445008e 0x11e04b8a850e19 0x152445140038006 0x1dcc1f583ed078e))) (q (q (w 0x4386848d0cbe 0x18cc00a86590ce2 0x11140508afb0ca2 0x11c274800d05d2) (w 0x5dc142804f0006 0x12dc326866a8003 0x178c28584050db2 0x184c30b8acf0b1e)) (q (w 0x42b0815906de 0x5dc14282e9088a 0xb2409f400185ba 0xa1417483a50e1a) (w 0x600689d30002 0xe37682070e1d 0x1c3400188d315a5 0x344e982e9058a))))) (q (q (q (q (w 0x60bb82850002 0x4006816913a5 0x4435940018e2a 0x11dc23940038d7a) (w 0x1bec0c586c2802b 0xa14386870b008f 0x1bec04c86ec809f 0x13a06fc70d0143)) (q (w 0x13ba027c00d08ba 0x32084c3ef0a86 0x25f4050413f81be 0x13c142870d001a) (w 0x3422e800d051e 0x56619489e6809f 0x1ac40b0c48f0ca5 0x7fc04f80970e16))) (q (q (w 0x8da04fc2850e1a 0x56438586c3124a 0x566194800d0b62 0x5be36189250dd9) (w 0x13c0ff809f02b1 0xa3c142870d0002 0x6a000c00d03fe 0x6e00685b10136)) (q (w 0x2822000c0010d35 0xf72027c00d0b62 0x94c208804b01da 0x42e4807d0866) (w 0x1f645782408097 0x68401e8541134d 0x342d88329054e 0x39c1e1403d851a)))) (q (q (q (w 0xbdc13d81530832 0x9344ed409b8002 0x3c49b8226813f 0x10bc10e8a1d0fb2) (w 0x76c04881b70a6a 0xf0a073c5c709d6 0x2b7c13d84190746 0x3d429e811881db)) (q (w 0x3d600080eb030e 0x99a076c2f701d9 0x8c41fb41598332 0xbdc13d83910786) (w 0x1641dc86ec82ef 0x1bb20d6c00d0002 0x75600081b780b2 0x41447480a30b31))) (q (q (w 0xdac017828d0002 0xc640e840a3801a 0xfac38a843514fe 0x9e406483d5115e) (w 0x171c0d681d5145a 0x2341d541ad850e 0x1b444758845005e 0x25c04481ab01ea)) (q (w 0x16c419484010fe6 0x3414681a90022 0x139c18c87da8113 0x1204212843514fe) (w 0x88c32f807b07d6 0x6b412f820d0112 0x340008059050e 0x3b442d83c280f7)))))))) (q (q (q (q (q (q (q (w 0x34008809304f6 0x17d437d800100b2 0x1f64542844c8113 0x28743be87ab0332) (w 0x171c000842f04ce 0x1ec044800100b2 0x1ee38687110e16 0x29c3e7805b0fc5)) (q (w 0xf82044c00105ca 0x27a046c00101d6 0x1c42049c41f098a 0x1ec000870b01ce) (w 0x2324361407b8e1a 0x43768115013f 0x1c3400680730e2a 0x32053c13f00f6))) (q (q (w 0x3403987150772 0xeec29840e780f6 0x2076c19910e2 0x1c3407386fb02ee) (w 0x1c5a053c0a70c1a 0x1bb4073c0010262 0x4c61a4871681eb 0x1b7c40281650af5)) (q (w 0x1c5436187170542 0xa1c00680730262 0x1ec38680a701ea 0x2dc3cb896481eb) (w 0x4c6000800d012e 0x39c37580690df1 0x3405380730002 0x39e07a807b0e1a)))) (q (q (q (w 0x1bec034c0690e2d 0x3415f80730002 0x1c3405380f501ce 0xf438a40a780f6) (w 0x1ec039804b0dda 0x1bea01ec00d014e 0x3403985350136 0xf403d870d014e)) (q (w 0x1c5c049824e807b 0xf438680a70506 0x46c055811e807b 0x21d4357404b8002) (w 0x40068097016e 0xf601e87108127 0xb9407884a50239 0x1c2a04dc7d90dda))) (q (q (w 0xf2053c001036e 0x34053850908b2 0x2ae22c800c814f 0xf2073c509007a) (w 0x39c14740f58442 0x294154413f801a 0x41400685b1054e 0x2dc04240a58002)) (q (w 0x400681790d0e 0x12844958721094e 0x91c1d7861702f6 0xc6c0a582390476) (w 0x2fc3ef802f014a 0xf43ae80c90432 0xdac306828d0a12 0x3244954085814e))))) (q (q (q (q (w 0x1f9c042813e8297 0x4fc1b5800d0a12 0x1cc2be4085814e 0x142401e813f010a) (w 0x1bec042c0a7001a 0x16c3e58adc814f 0x16e00082f701ce 0xbdc02d81170421)) (q (w 0x29c13d82870002 0x1acc17386a880b7 0xf43a6878300b6 0xbdc073813f0a12) (w 0xf40ae8001014e 0x1c2a02dc13f0a12 0xac109411781ce 0x41c427817f0046))) (q (q (w 0x1c2c1de87d90e2a 0x16c073828704f6 0x16e00080a705ee 0x16637e80590dd5) (w 0x16408b83bd0135 0x404280e700b6 0x16e550800c80b3 0x1324000818709c1)) (q (w 0x1942042c67b0d86 0x123c2f086b1163a 0x5c06d808508e2 0xca44b285b10fe6) (w 0x26e00680730e2a 0x26c00280d5005d 0x16c43f98017051a 0x1cc38a832912ca)))) (q (q (q (w 0x11c40424005801a 0x1c5414680050fa6 0x147a002c00d00e6 0x61c25e801790e2) (w 0x1bec0028716810b 0x1602d803d0e1a 0x201ec0590e21 0x14055870d00d2)) (q (w 0xa3c00682bf00e6 0x38c0254005801a 0x1d62034c001072e 0x171430d83170fb2) (w 0x163c27481c88137 0x268c04d855d0066 0x9944e089e10cde 0x250c1d683b106be))) (q (q (w 0x1a1436181651296 0xb9402e811500d2 0x419486ed0e2e 0xb2c36e83528067) (w 0x27844d1865d0f9e 0x107c093405d85ca 0x10341c2811309b6 0x1743d481b1044a)) (q (w 0x1bb438b82e500d2 0x1c34019852516aa 0x437d803d00b6 0x1c54002800d00b2) (w 0x1bb2019c00d00e6 0x64c46f4005800a 0x340008033000a 0x1bb2002c00d051e)))))) (q (q (q (q (q (w 0xce00286fb140e 0x12c4256813908f9 0x220c3a183ad07e6 0xdac194800d134e) (w 0x1401986ed0df6 0xce00680730e2a 0x1da4376886b0d85 0x1c340cc83910096)) (q (w 0xcc17b80050156 0x3403987150002 0x45404f86fa8067 0x14055870d0002) (w 0x2ac38640058066 0x401980050326 0x1c2c00680730e2a 0x53c4238632800b))) (q (q (w 0x16c41b888e5043e 0xce194800d0bba 0xf600681690009 0x26d429e859d076d) (w 0x1b3c35d817d0232 0x28c21780010262 0x1451680c9088a 0x1ac202dc03d00b2)) (q (w 0x55202dc05b141e 0x24c21e8103091e 0x1bb202ec42f0bba 0x1a6000810503a6) (w 0x24e51680c90399 0x24c09882950879 0x28b401780a5019e 0x4146836b0146)))) (q (q (q (w 0x24e0028445085e 0x1a601e80690df5 0x1bec22280a300b6 0x16e0028001007a) (w 0x283c304854b0d6d 0x11c41f988a30e2a 0x195c134841d09b2 0x49443282150032)) (q (w 0x12ac48580d3039e 0x16c03280f513fa 0x2942ff83190636 0x28b401784a30192) (w 0xa341b580a3017e 0x111401e86fb0002 0x1bb4034800d000a 0x23a419e86be8033))) (q (q (w 0x24c37b8a0f0d5a 0x1c34002803d0002 0xcc3a1402f8032 0xca42fd83f306e2) (w 0x342ee899d0b62 0x1ec423a86ac8067 0xf7c0fe88b106be 0x3ac0c384c3109a)) (q (w 0x11c401986bf0ef6 0x74c28c83290bf6 0x16c4082802f0bba 0xf4000800d00b2) (w 0x64386844500f6 0x2b24482402f800a 0x1bac02e8707150a 0xf400c870d005e))))) (q (q (q (q (w 0x1ac200cc00d000a 0x282c39b402f8216 0xc3c447894e80b7 0x258c04a83f508d2) (w 0x304007859d087a 0x3242ed846f0fda 0xdf425582c30c2a 0x10bc26b828d00b2)) (q (w 0xef43ec82f705ce 0xb9c3618001000a 0x400c82f7000a 0x13e435d403d807a) (w 0x564386405d8d6a 0x6401e8001000a 0x13ec02940198dda 0xe841e7819f04de))) (q (q (w 0xa74411843b016e 0x55c53c8a2304a2 0x27a41a581dd10c6 0xff449180f908de) (w 0x135c217804b0d26 0xb94006801100b2 0x400c80f10b96 0x215c09d403d800a)) (q (w 0x7741e0820904a2 0x1fa405987e104b6 0x5941a587ab023a 0x3402c80110112) (w 0x6407885cb05ca 0x53401e80050002 0x14e47486b08097 0x6415f803d01bd)))) (q (q (q (w 0xacc29e4065801a 0x6407885cb00b2 0x192034c0050002 0x20d2025c04b00a6) (w 0x76408e8165012e 0x3c42e582e50b62 0x3400280010032 0x1ee01e870c80cb)) (q (w 0x1ddc3d6832700c9 0xb9403d806903b2 0x14000801901e2 0x222025c04b007a) (w 0x3401e82430322 0x6400284450002 0xa7c29e8064807b 0x19619380190002))) (q (q (w 0x5cc12182170d19 0xb3c1af83ad146e 0xf4001832700ca 0x44222804b045e) (w 0x3c42e582e5001a 0xf600280010032 0x16400083bd0d25 0x1601e8019000a)) (q (w 0x16c44a8832710a1 0x1bb200cc00d000a 0x28c02d403d945a 0x408282c503a6) (w 0x1bec3768445000a 0x28c0c184e28097 0x1f6421780110fca 0x3422280050002))))))) (q (q (q (q (q (q (w 0x24ac4f4811b0dda 0x10bc50e87d90b8e 0x32401e40598002 0x17340f886fb00b2) (w 0xa3c025800d000a 0x134a01ec00d088a 0x90c37f836b019e 0x16c422280010de2)) (q (w 0xf601e800d000a 0x1ac2025c0b7090d 0x9cc21e80970032 0x426a8a790096) (w 0xb4217800d0022 0xb605b879e8033 0x26d432381570081 0xfac06080f91246))) (q (q (w 0x3c421789e90f6a 0x2d6421d40418b96 0x1664122879704d6 0x10404b8aa30552) (w 0x78c0378019005a 0x4142d880c115ae 0x10bc4f480f9000a 0x248c25085cb01e2)) (q (w 0x1f0a00cc00d0002 0x1d043ec84e30f6a 0x248c00680110032 0x4078842f13d2) (w 0x6637d803d0b96 0xb6002825d0751 0x6615180190e19 0xf600080b702c2)))) (q (q (q (w 0x11340e980330d7d 0x1e5c0168001020a 0x23a401986ba8083 0x1f2016c797005a) (w 0x11c417180fb01e2 0x172c01686cf1106 0x6426b87970082 0x34002803d0002)) (q (w 0x694557811a805b 0x1ab448083db163e 0x16c400088e906e2 0x1afa019c00d000a) (w 0x1ab2020c6a90146 0x23a41b8803307ae 0x142e681f10082 0xf40294033801a))) (q (q (w 0x2be410386c88083 0x1043548a85012e 0x1114002802d0066 0xb6151803d0032) (w 0x1db408d80390fb1 0x3ac3bd85cd03e2 0x400c802d030e 0xb4492800d000a)) (q (w 0x48a00cc6fb0032 0x34c3a785e5063e 0xdf406b82c30826 0xb60068005051a) (w 0x34217895d1119 0xce00080ef000a 0x1bb410c8517005d 0x1114000870d051e))))) (q (q (q (q (w 0x1c5201cc005001a 0xa3c376821b0a2e 0x111401c888d101a 0xe600c8005001a) (w 0x4336830d005d 0xbe0068445051e 0x1b0c017807d0e19 0x203400080f10b96)) (q (w 0xe400c8005001a 0x1ed408883ea805f 0x22344068091005e 0x172c00680050032) (w 0x1bec000803901e2 0x1bc419d86c68033 0x1400682430e4e 0xe601686b8805f))) (q (q (w 0x2ae4548837d0d91 0x4bc447403d800a 0x30400785970b3a 0x32413a82ff0fb2) (w 0x440028b77007a 0x10bc50684f9001a 0xf600c865f0002 0x283401e80390d95)) (q (w 0x441ae8001085e 0xefa01cc00d000a 0x614006843d1592 0x154c302403d8002) (w 0x9b40b185970702 0x2d642a284d113d2 0x1c5432f803d092e 0x40c280eb085e)))) (q (q (q (w 0xe601c803d8032 0x1c1bc81a31095 0xc01e822b01ae 0x1ce41118ab9141e) (w 0x111400081050072 0xa3400680050022 0x155c0ac802e8073 0xe400c84450002)) (q (w 0x17dc1f68934805f 0x1344266801507d6 0xd7c1ba81630c66 0x7ac55c8a910952) (w 0x17740028635001a 0x64000818501d6 0x24d417c40158e22 0x1c945b783ed0876))) (q (q (w 0x130c26884cd121e 0x2a441af837502c6 0x18d400681eb1572 0x40c280eb000a) (w 0xf600a842f0032 0x5401e818b0e4d 0x5601c802f0032 0x13c427833504b1)) (q (w 0x58c26884cd16de 0x6140068011020a 0xd7c12f80190002 0x2ae4548822b0192) (w 0x5439c800716ee 0x4082803903d6 0x340028011088a 0x24aa003c6ed051a)))))) (q (q (q (q (q (w 0x1f642e389e909c6 0x1aa200ac42f143a 0x1b3c3648a0f0092 0x1d74007837d05fe) (w 0x641d280c901ca 0xbe000800d000a 0x1c00680110029 0x287401780158002)) (q (w 0x135c0008007085e 0x3ac3da8074805f 0x1f642e3802f0073 0x4003842f143a) (w 0xbe00680110e2e 0x4401785570e2d 0x1f642e38039001a 0x4003842f143a))) (q (q (w 0x184028805c805f 0x1b3c1e5848b005a 0x66427c83eb0232 0x27a449580150972) (w 0x28743ec85c7000a 0x69c0008007085e 0x111400c83a5001a 0x13e443b4015805e)) (q (w 0x54064808d0eba 0xe942228001034e 0x56017800d0032 0x1b1c016c8af0af5) (w 0x24ac25087450eea 0x1c2e3801913d2 0x54017842f0002 0x1f1437383ea802b)))) (q (q (q (w 0x3c0cc882f007b 0x6400a80e5011a 0x4003842f143a 0x171c0164015805e) (w 0x10bc41780190332 0xf43e3402d8002 0x90c0cc882f005a 0x3400c8445002a)) (q (w 0xbc2178001000e 0x10bc50e87d90072 0x1e00385c70002 0x1bb200ac3d50a89) (w 0x1f6421e4007800e 0x248c02289e914f2 0x135c07885cb085e 0x6400680110002))) (q (q (w 0x20a016c70d000e 0x9f401d83eb00d6 0x7b407b896907aa 0x184007842710ba) (w 0x22bc43e811f0f4e 0xb84002802d0332 0x1c07885cb0032 0xa7c009402d8002)) (q (w 0x3c40c282e109fa 0x40168019070e 0x23c5b74007800e 0xcc17f800f0466) (w 0x24427585250002 0x34003888d101a 0x274c38a4007800a 0x6600680070027))))) (q (q (q (q (w 0x2ac016c0070e15 0x1b6c33c86b6805f 0x2724090800f0046 0x5d4043809d0f5a) (w 0xd9c1b087f30342 0xca420081310842 0x142d884f110ce 0x438685f5001a)) (q (w 0x7c401686fb051a 0x3400c80050b9a 0x1b0a011c6ed005e 0x1c34000803381da) (w 0xe6016875f005e 0x429881f70e2d 0x8c01c802f0e1a 0x65c43840238dda))) (q (q (w 0x2dba01cca830eaa 0x123c096403b890e 0x3446f802c807b 0xd7c34583aa8083) (w 0x16a43d8803705aa 0x1f3c007803d0b36 0x121c1e68b6f087a 0x2dc36d848f015e)) (q (w 0x6419480050046 0x1c3c35880010082 0x64002800d0842 0x1bec0c7842a806f) (w 0x1ac401b80010046 0xcac49f8934806f 0xa423d801b026e 0x34002824b1106)))) (q (q (q (w 0x2bac388401b866a 0x2c2c30d81f30aba 0x7242c885db054e 0xdb4130862d0cde) (w 0x23b40b3836306be 0x1c5c2e280850d86 0xc1404c86fb0036 0xdc00c83350082)) (q (w 0x400680050b62 0x1c4e940198046 0xcc37d401b801a 0x10c38b851710d6) (w 0x6400d8715111a 0x1c340168005001a 0x20340008007005e 0x8e002800d0032))) (q (q (w 0x26437d88c90059 0x6c38a80230dda 0x1c3444680430e2e 0x1400c8007005e) (w 0x4a40de4029801a 0x1ec4243803b0016 0x149405b86db091e 0x3a444685c909d6)) (q (w 0x1b0c0c380230dda 0x1400680190052 0x2e000802f0e1a 0x26e4007829f0625) (w 0x6c29281191122 0x22342e484eb0086 0x61c01186ed01d2 0x3400c80290d86))))))))) (q (q (q (q (q (q (q (q (w 0x1c017870d000a 0x12f45b740078002 0x2ec3ec823300f2 0x1b0c0c3800b000e) (w 0x149444684eb0052 0x64000802f0e1a 0x644068005001a 0x2802000c005001a)) (q (w 0x6d414082ed10aa 0x12844af40058002 0x1b0c2558ad0800f 0x72c49383d10a8a) (w 0x2d64376871106d6 0x22340008715112e 0x1bec00887170017 0x741568203000a))) (q (q (w 0x438a8897090a 0xa6c48a8346800b 0x10bc15681b505da 0x1c32006c001082a) (w 0x438a888b000a 0xf54229800e800b 0x141a00cc5c7143a 0x142e5801b81e2)) (q (w 0x1600082ad0022 0x1c4c011c001110d 0x1c4a002c013000a 0x14009c00105ea) (w 0x8740008488800b 0x2440ed82d716de 0x42e384eb0f32 0x16002869a8053)))) (q (q (q (w 0x1c5400282c907c5 0x1b92016c71513a6 0xb4389402f818a 0x2daa019c695005b) (w 0xcc38580051206 0x1c5a002c715005a 0x1194517402d9622 0x245405483eb001e)) (q (w 0x3444b8033882a 0xca01bc2ad05da 0xbb4006889700c6 0x40da869b055a) (w 0x40da8036801b 0x1c2a019c00100c6 0x66c02f400d801a 0x6ec10581ef0426))) (q (q (w 0xa4140827b04ce 0x41758033036a 0x2d4462835a8053 0x1bea019c0010502) (w 0x3401bc005140e 0x82401f811c8077 0xf34116800f00aa 0x2a440d829906b6)) (q (w 0xaf446b82b902a6 0x142fa82ad05da 0x1c3434d8001036a 0x745bc403b8076) (w 0xec00e86a30002 0x3a006c001001a 0xc6447d8aab0766 0x220c57984a10956))))) (q (q (q (q (w 0x10bc48982ad0e86 0x42ee85ad0fae 0x160449589708077 0x23ec1838aab0f8e) (w 0x1284255855d0a82 0x231c2fb8af30076 0x17742d687d70e86 0x10bc4898415055a)) (q (w 0xdac3898001000a 0xee37d800d0e16 0x257c3938229119d 0x17d43a188830942) (w 0x2dba01ec00106d6 0x2874007808f0032 0x420a8821085e 0xfc01e8712807f))) (q (q (w 0x4002889708e2 0x1bec01d800d0e16 0xa2c0d082ba8077 0x19dc0e287df03ea) (w 0x211c18c831d031a 0x177446384490ac6 0xf600085ad06d6 0x3c3b8859b1565)) (q (w 0x1494057848f15d2 0xfe000888d09d6 0x61c263843909bd 0xfc46888c90d86) (w 0x107c01e888d0ace 0x23341f584030bea 0x142d682ad126e 0x1c4c01b870d0002)))) (q (q (q (w 0x1a6c006803b0df6 0xde0008076801b 0xa64019400d801a 0x6d415e8855112a) (w 0x742fa82ad05da 0xa3a019c001000a 0x1a1201dc00d08b2 0x21401c86c30f9a)) (q (w 0x1c5c000801d0df6 0xcc006803b0e1a 0xf8c006c69b0e26 0x1ac44688a148067) (w 0x1c2c147822906d6 0xe600080050bea 0xe438580290df5 0x40174029857e))) (q (q (w 0xcc014800c805f 0xa6389800d08ba 0xdac4c284750d61 0x2b414787110452) (w 0xce000845f07c6 0x254449f820112d9 0x284414780398bba 0xce00280330a12)) (q (w 0xf8c05682290d61 0xcc0b8803b8002 0x1c34114870a8067 0xa201fc0010d62) (w 0x3422e800d0066 0x10647f87108067 0x12e4517808f001d 0x10404885c70b16)))))) (q (q (q (q (q (w 0xf8c023802f019a 0x34385828f085e 0x3422e80330052 0x232c50b400d8e26) (w 0x1a5c124820d0ee2 0x6a014c0010bea 0x6e00085cb055a 0x782017c00d0dd9)) (q (w 0x6e418c84710f26 0x1f3c13182db004e 0xa5c00288e30cce 0xce017869b0002) (w 0xee01981350075 0x234449288e50d85 0x37c385828f00ae 0xf8c00080050bea))) (q (q (w 0xcc017803b08be 0x1c4c019845d001a 0x1762006c695000b 0x400282f104fe) (w 0x36006870a805f 0xce00082f50d35 0xee38880d112d5 0xbc2dd800d0066)) (q (w 0x14016800506d6 0x156c002400d8dda 0x14dc408400d801a 0x160008005001a) (w 0x1e1b580070e85 0xb02006c36b0a05 0xb62c88aeb0c1e 0xae2017c0010569)))) (q (q (q (w 0x415b40418002 0x11600083448087 0xaf2024c0010575 0x4061404b8002) (w 0x14600080b0809f 0x312029c0010561 0x414b40558002 0x166000829880af)) (q (w 0xd5202dc0010681 0x43fd405d8002 0x18600087f680bf 0x2082032c001102d) (w 0x440c40698002 0x1be00087ee80d7 0x238203ac0011061 0x40e340778002))) (q (q (w 0x1ee000852080f3 0x21a203ec00106f5 0x43a940838002 0x2260008896810f) (w 0x229a046c0011139 0x4114408f8002 0x24e00088aa8123 0xb4a04ac0010f15)) (q (w 0x43c640978002 0x8600080208137 0x8f204ec00111c5 0x4063409f8002) (w 0x296000810c8147 0x2332053c0011115 0x416d40a98002 0x2be00082ac8157))))) (q (q (q (q (w 0x372058c0010afd 0x419f40b38002 0x2de000816c816b 0xbb200ec0010039) (w 0x417540bb8002 0x30e00081b2817f 0x9a062c0010469 0x416c40278002)) (q (w 0x33e00081ae818f 0x98a068c0010671 0x405c40d38002 0x35600083508173) (w 0x120a06bc00101f9 0x421f40db8002 0x2f600080bc81bb 0x92206fc00108cd))) (q (q (w 0x403140e38002 0x6000833080c7 0x231c18e832d0329 0x2ca072c5630e86) (w 0x252436940b3817e 0x72c0168615058e 0x4e009869a805b 0x20205fc2e90e29)) (q (w 0x108c05b40818852 0x13942ce819f0092 0xac0048a350182 0x2d644b1801f00d2) (w 0x14057842f0112 0x30620d830a8013 0x1e2073c25b075d 0x168c02c80e716a2)))) (q (q (q (w 0x23ac06080b70092 0x142451a84710c1a 0x343664059800a 0x258c01580590d7e) (w 0x22403480bb16b2 0x14217808b015e 0x15bc2118288801b 0x1bc02d8601033e)) (q (w 0x258c01080b90242 0x2245ac80af085e 0x108c0cf402b800a 0x27c01080b70242) (w 0x240778963146a 0x2bc0448b590056 0x1bb2004c005085e 0x159c29181c315a2))) (q (q (w 0xf542d585c70942 0x2392015c08916b2 0xac2d380490632 0x114c50e8941015e) (w 0xf5421785c700d2 0x1834475808916b2 0x183447589468057 0x1afc00386cc80b3)) (q (w 0xdf4016400780b2 0x38c38286c11496 0x1e003802d800a 0x1c379874d0d95) (w 0x220c03686f4800f 0x1d14360405984ae 0x50c18c805901c6 0x102c05a86690266))))))) (q (q (q (q (q (q (w 0x9408784a1082e 0x27a4229823f1282 0x171c50e801907aa 0x121c24c8715000e) (w 0x1a4057842f0936 0x9604484710176 0x2ec284800d0059 0x1c4401586c2801b)) (q (w 0x3600686fb0116 0x1afa015c8d111c9 0x1401586c9041e 0x142449580c90df6) (w 0x1c544a7800708ca 0x2ec012808b001a 0x3621780af0112 0x34012c1e50d45))) (q (q (w 0xb60a08120801b 0x10bc4b180210172 0x1660028089015e 0x1b3435485af0a8d) (w 0x224238802b0d92 0xb2015c08b000a 0x287400c809f0042 0x10bc24c8059000e)) (q (w 0x1bea003c089015e 0x1e38a80070056 0x102c2c288a9033d 0x16ac02d86010242) (w 0x159c1ea809f0042 0x2d640048a1d0032 0x2bc0448007141a 0x1c2c0068025085e)))) (q (q (q (w 0x12ac3c040078e1a 0xf8c37a86cd019a 0x1bac0a286c08013 0x1e38680070012) (w 0x1392004c0bb03c9 0xf3c579801f11f6 0xbf4034806301d6 0x23bc2ee87d70012)) (q (w 0x141b5814d0e2a 0x2d6400a800a8013 0x1a6c2fa80890176 0x294c4b140098012) (w 0x10bc057806901d6 0x2434d800b800a 0x14a436940098dda 0x24ac227873507a2))) (q (q (w 0x3ac005890f0176 0x1cbc351836b00c6 0x1c2c00280090dea 0xf4445987028013) (w 0x243c22780bb1256 0x1a6403180eb0016 0x1c0407187050dfa 0x1c3a004c0050012)) (q (w 0xf8c389400d800a 0x1e38680070012 0x26306801b03c9 0x56306801b0d35) (w 0x6602a80c30081 0x217c0078051012d 0x7e06380bd0032 0x2400d86a300fa))))) (q (q (q (q (w 0x183400380570b96 0x7a003c70b000a 0x1c32004c5cb00ae 0x30c0254007800e) (w 0xda00dc00f00aa 0x6a003c00707c6 0x1c389401b812a 0x7e38581c1000f)) (q (w 0x18416881dd0135 0x8602b801901e6 0x1c03e80230d35 0x1c2c3868005003e) (w 0x774037801a800f 0x1a00dc0c703ae 0x2dac003401f93de 0x8e03581be800f))) (q (q (w 0x1bb200fc033003d 0x1c00f40258126 0x2a140298904800f 0x2bc05483e6803f) (w 0x38408d402b885e 0x241427a8266805b 0x16bc084404b8e16 0xb7c03f40518a4e)) (q (w 0x135c47684af043e 0x1aa2029c743000e 0x10a02ac6c50122 0x244027869d0176) (w 0x1a3c05d800a8087 0x165414580430d66 0x15423084630632 0x14402984750cc2)))) (q (q (q (w 0x51c46387430abe 0x1c26b84e90a4e 0x10e2ee836b0b5e 0x24434e80bb02a5) (w 0x1ae401586b280ab 0x10c34d88f900b3 0x1a3a02ac00700aa 0xac365405980b2)) (q (w 0x1c05d870b0016 0x1c5402180550d36 0x1c006836b0096 0x1f7c02980308017) (w 0x101c0e5814700a2 0x16cc1b58743118e 0x342ee85af0a5a 0x13c14580488057))) (q (q (w 0x7d402c87df0342 0xe9c18c832f038a 0xac01c856301ca 0x1774005852d0b66) (w 0x1c1b5804b0e2a 0x217c03a400b801a 0x2b5400f86970b96 0x1234047870b014e)) (q (w 0x10bc014401f8e2a 0xa637780910dde 0x2ac013813d142d 0xa402b80150d3a) (w 0x2e003800b003e 0x39400ac0510c75 0x1d0c48e8407095e 0x24fc1b887e9118e)))))) (q (q (q (q (q (w 0x7e00685dd0b66 0x83c161805111ed 0x17742d9801f02a2 0xa6006896d06d6) (w 0x1bea005c00b0025 0x2e005802b803a 0xc60228b7f01a9 0x14217807b12ed)) (q (w 0x2e005869a8073 0x1c52021c09901c5 0x1161b580070096 0x1260fc84c30d85) (w 0xa426b8475007d 0x233a014c00706d6 0xa42b1820f0296 0x1c3a184a10122))) (q (q (w 0x1142fa836b001a 0x1afc26181f88053 0xc644828714807f 0x116005800713ce) (w 0x241c01f89250d85 0xa4003804509ae 0x7e0b5801e807f 0x2c00f816f000d)) (q (w 0x2fa00fc03f0052 0x7c003802989ae 0x52400a8676807f 0x12bc12385930526) (w 0x1d143138961096a 0x11c2ee800d0926 0xfc005801f000e 0x1b0c1be88c6802b)))) (q (q (q (w 0xc4315855d0052 0x1bec12a80b304f6 0x149415f80070c1a 0x3400a852d000a) (w 0x2840034015803e 0x563858015003e 0xbf404381bf005d 0xd5c04684950b46)) (q (w 0x1412a82bf00ba 0x1c413b8080803f 0x26c0ce876b03c6 0xd64037899107fe) (w 0x2b4c542848d04ce 0x197c217890515aa 0x7c12a814d000a 0x1c082871503ce))) (q (q (w 0x5438a800b0092 0x94389401f800e 0x7e3858015003e 0x156a00ac0150e25) (w 0x41401c84a112da 0x16f415f801f0016 0x2364358400b802a 0x19f40b281810ab6)) (q (w 0x1c00a800b0986 0x1c2c00a8025003e 0x5605d869a8017 0x7e00a8153000d) (w 0xeb40b281730881 0x1aa436780af065e 0x2c1b580d900e6 0x1afc4648066804b))))) (q (q (q (q (w 0x11c40804029888a 0x1cc01380d30e2a 0x9600580250052 0xa60c380af0059) (w 0x5400f8025000e 0x1f3c051401f8d36 0x38c02b80df01b6 0xa42ee86c110d6)) (q (w 0x742bc8715015e 0x10a016c445000e 0x1a64059869110d6 0x16bc00f802d076a) (w 0x540058007001a 0x7e4648714802b 0x26ac3ad80b11321 0x1405780bb091a))) (q (q (w 0x1c01486cd003e 0x1a8c00e87050176 0x2a00ac00b002a 0x1c4c00a801f88ba) (w 0xb628e800a802b 0x14b44b684b10079 0x2bc376800b001a 0x1a6a006c3a505fa)) (q (w 0x54016800d0156 0x1a440a98024801b 0x2940bf4015800e 0x61c09089c90236) (w 0x5434d8005015e 0xb44648007001a 0x1a6a003c01f0016 0x1e00f80070056)))) (q (q (q (w 0x3600280230081 0xbcc003c0070e25 0x7e0198006802b 0x1bb41b585bb0075) (w 0x7c00a80070016 0x2c2ad80068017 0xa3c003c0070126 0x1c2c0ad873a8017)) (q (w 0x1c54095800b000e 0x2e0058712802b 0x1a6c05d815311bd 0xa4361401f8016) (w 0x234435880bb0e7e 0x116438685f50d36 0x1bb40058015003e 0x56389800b08ba))) (q (q (w 0x26c00780771079 0x1f3c1818096801f 0x15c00c869b015e 0xe9400fc007018e) (w 0x1ea41664023802a 0x1c8c06b801b0b8a 0x1c06380570446 0xe94004802308ba)) (q (w 0xe640f4401b802a 0x962e280c700ae 0xd7c16681dd001d 0x94041800311da) (w 0x1c8c2e280210456 0xe94004850909da 0x1c02b80c70032 0x1c38b4003800a)))))))) (q (q (q (q (w 0x3e2e2800e8013 0x5400d845d0005 0x57c02f40038046 0xb3401a87a9019e) (w 0x20c00781dd05a2 0x171406380570032 0xc39d800f804a 0xe9428484ed002a)) (q (w 0x1ce2001c005000e 0x1400384ed001e 0x8142888064801f 0x172406380570186) (w 0x1174391401983be 0x4143801910be 0x15c0ef8af7000e 0xc00f800f018e))) (q (q (w 0x3e0038015074a 0x3c39d80010e69 0xbcc0038003002a 0x17c401b40018df6) (w 0x1c4c00480110002 0x2a000c001009a 0x34434d400393de 0x5a001c0090006)) (q (w 0x1b0a005c0a90322 0x1bb43588085088e 0x2c00e86fb13a6 0x3e00480110006) (w 0x21643d484b301b9 0x9c006806b03f6 0x3c02b80ab013a 0x135c00580af0022)))) (q (q (q (w 0x4c00080030012 0x2dac03e40038d36 0x1400080030e1a 0x3622e80028017) (w 0x3fa007c0110159 0x19cc13385130cca 0x1403d898f085e 0x443080ca8023)) (q (w 0x433186ec8027 0x540c48012802b 0x72c008870b0976 0x3c38982710a52) (w 0x243878003020a 0x1400086ed0016 0x156c00787128003 0x600480030002))) (w 0x314389800d051d 0x380090002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h44 h56 h59 h64 h100 h108 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u106 := (R (R (R Z4103 u36 36) u42 42) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u120 := (R (R (R Z4110 u36 36) u56 56) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728312 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1027,(R u101 Z1939 101),Z3204⟩,⟨Z402,(R u120 Z1224 120),Z2358,Z3897⟩,⟨Z560,Z1442,(R Z2589 u122 122),Z4071⟩,⟨Z807,Z1582,(R (R u120 Z2906 120) u128 128),Z807⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1078 21),Z2046,(R Z3262 u128 128)⟩,⟨Z473,(R u121 Z1280 121),Z2382,Z3932⟩,⟨(R Z617 u108 108),Z1507,Z2645,Z4131⟩,⟨Z883,Z1603,(R u121 Z2940 121),Z883⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1133 21),(R (R u106 Z2168 106) u122 122),Z3491⟩,⟨(R u106 Z503 106),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2414,Z3966⟩,⟨Z713,Z1533,Z2753,Z713⟩,⟨(R Z934 u81 81),(R Z1657 u128 128),(R u121 Z3036 121),(R Z934 u81 81)⟩⟩,⟨⟨(R Z190 u100 100),Z1193,(R u37 Z2278 37),Z3663⟩,⟨Z539,Z1426,(R (R Z2484 u108 108) u128 128),Z4035⟩,⟨Z774,Z1554,Z2824,Z774⟩,⟨Z972,(R (R Z1815 u97 97) u100 100),(R u57 Z3112 57),Z972⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1036,(R u101 Z1985 101),(R Z3209 u122 122)⟩,⟨(R u1 Z408 1),Z1229,Z2365,Z3909⟩,⟨(R (R Z586 u28 28) u140 140),(R Z1470 u157 157),Z2594,Z4078⟩,⟨Z812,Z1586,(R (R u120 Z2911 120) u128 128),Z812⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1085 21),(R u120 Z2053 120),Z3321⟩,⟨Z488,(R (R Z1311 u28 28) u154 154),Z2390,Z3940⟩,⟨Z647,Z1513,Z2651,Z4139⟩,⟨Z901,(R (R Z1627 u28 28) u160 160),(R u121 Z2944 121),Z901⟩⟩,⟨⟨Z147,(R u21 Z1143 21),Z2188,Z3505⟩,⟨Z512,Z1384,Z2418,Z3973⟩,⟨Z721,Z1539,(R (R Z2777 u53 53) u56 56),Z721⟩,⟨Z944,(R u106 Z1755 106),(R u121 Z3040 121),Z944⟩⟩,⟨⟨Z288,(R Z1205 u56 56),(R u101 Z2311 101),Z3752⟩,⟨Z544,Z1430,(R u57 Z2490 57),Z4042⟩,⟨Z781,Z1559,(R u120 Z2839 120),Z781⟩,⟨Z982,(R u101 Z1895 101),(R u121 Z3137 121),Z982⟩⟩⟩,⟨⟨⟨Z35,Z1040,(R u101 Z1996 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z446 65),(R u57 Z1245 57),Z2369,Z3919⟩,⟨Z599,(R u85 Z1487 85),(R (R Z2619 u59 59) u179 179),(R (R Z4107 u36 36) u100 100)⟩,⟨Z816,Z1591,(R u57 Z2925 57),Z816⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1107 85),(R u121 (R u106 Z2096 106) 121),Z3326⟩,⟨(R u106 Z495 106),Z1326,Z2399,(R (R Z3949 u36 36) u100 100)⟩,⟨(R Z669 u69 69),Z1517,Z2677,Z4146⟩,⟨Z922,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2950 57),Z922⟩⟩,⟨⟨Z172,(R u85 Z1166 85),(R Z2219 u108 108),Z3524⟩,⟨Z522,Z1391,Z2426,Z3980⟩,⟨Z731,Z1543,(R u120 Z2793 120),Z731⟩,⟨Z956,Z1765,(R (R (R Z3099 u108 108) u122 122) u128 128),Z956⟩⟩,⟨⟨Z332,(R u120 Z1215 120),Z2329,Z3817⟩,⟨Z548,Z1434,(R Z2563 u178 178),Z4056⟩,⟨Z789,Z1563,Z2849,Z789⟩,⟨Z989,(R u37 Z1911 37),(R u121 Z3150 121),Z989⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1062 85),Z2009,(R Z3258 u128 128)⟩,⟨Z460,(R u121 Z1268 121),(R u106 Z2373 106),Z3925⟩,⟨(R Z613 u108 108),Z1500,Z2641,Z4124⟩,⟨Z822,Z1597,(R u121 Z2936 121),Z822⟩⟩,⟨⟨(R u65 Z118 65),Z1129,(R u121 Z2109 121),Z3427⟩,⟨Z499,(R Z1338 u122 122),Z2409,Z3954⟩,⟨Z687,Z1527,(R u120 Z2686 120),Z4153⟩,⟨Z927,Z1646,(R u121 Z3026 121),Z927⟩⟩,⟨⟨Z179,(R u85 Z1170 85),(R u44 Z2229 44),Z3639⟩,⟨Z531,Z1422,(R (R Z2459 u64 64) u176 176),Z4025⟩,⟨Z764,Z1547,Z2797,Z764⟩,⟨Z968,Z1810,(R (R (R Z3104 u108 108) u122 122) u128 128),Z968⟩⟩,⟨⟨Z344,Z1219,Z2345,Z3854⟩,⟨Z555,Z1438,Z2580,Z4064⟩,⟨Z796,Z1570,(R u120 Z2889 120),Z796⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1934 101),(R (R Z3180 u64 64) u190 190),(R (R Z1014 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1031,Z1958,(R (R Z3205 u122 122) u128 128)⟩,⟨Z403,(R u120 Z1226 120),Z2359,Z3901⟩,⟨Z564,Z1445,(R Z2591 u122 122),Z4072⟩,⟨Z808,Z1583,(R (R u120 Z2907 120) u128 128),Z808⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1080 21),(R u120 Z2047 120),Z3263⟩,⟨Z476,Z1288,Z2385,Z3937⟩,⟨Z621,Z1510,Z2646,Z4132⟩,⟨Z894,Z1605,(R u121 Z2941 121),Z894⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1140 21),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3495⟩,⟨(R u106 Z504 106),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2415,(R (R Z3969 u36 36) u100 100)⟩,⟨Z718,Z1536,Z2770,Z718⟩,⟨Z936,(R Z1658 u128 128),(R u121 Z3037 121),Z936⟩⟩,⟨⟨Z284,Z1194,(R u37 Z2287 37),Z3668⟩,⟨Z541,Z1427,(R Z2485 u128 128),(R (R Z4038 u36 36) u100 100)⟩,⟨Z775,Z1556,(R (R Z2829 u53 53) u56 56),Z775⟩,⟨Z979,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3117 57),Z979⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1037,(R u101 Z1986 101),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u65 Z434 65),Z1235,(R u106 Z2366 106),Z3910⟩,⟨Z592,(R u85 Z1475 85),(R (R Z2615 u59 59) u179 179),(R (R Z4104 u36 36) u100 100)⟩,⟨Z813,Z1587,(R u57 Z2915 57),Z813⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),(R u120 Z2057 120),Z3322⟩,⟨(R u106 Z489 106),(R (R Z1312 u28 28) u154 154),Z2392,Z3944⟩,⟨(R Z665 u69 69),Z1514,Z2656,Z4140⟩,⟨Z903,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R u121 Z2945 121) u122 122),Z903⟩⟩,⟨⟨Z152,(R Z1154 u151 151),Z2214,Z3517⟩,⟨Z515,Z1388,Z2420,Z3974⟩,⟨Z723,Z1540,(R u120 Z2790 120),Z723⟩,⟨Z945,(R u106 Z1756 106),(R u121 Z3041 121),Z945⟩⟩,⟨⟨Z289,(R Z1206 u56 56),(R u101 Z2316 101),Z3753⟩,⟨Z545,Z1431,(R u121 Z2516 121),Z4050⟩,⟨Z783,Z1560,(R u120 Z2840 120),Z783⟩,⟨(R Z983 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3138 121),(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1041,(R u101 Z1997 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z447 65),(R u57 Z1248 57),Z2370,Z3922⟩,⟨Z602,(R u85 Z1490 85),Z2626,(R (R Z4111 u36 36) u100 100)⟩,⟨Z819,Z1592,(R u57 Z2927 57),Z819⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1109 85),(R u121 (R u106 Z2100 106) 121),Z3328⟩,⟨Z496,Z1331,Z2401,Z3951⟩,⟨(R Z670 u69 69),Z1518,(R u120 Z2678 120),Z4147⟩,⟨Z923,Z1635,(R u57 Z2951 57),Z923⟩⟩,⟨⟨Z173,(R u85 Z1167 85),(R Z2220 u108 108),Z3525⟩,⟨Z524,Z1392,Z2427,Z4019⟩,⟨(R Z748 u143 143),Z1544,(R u120 Z2794 120),(R Z748 u143 143)⟩,⟨(R Z957 u17 17),(R (R Z1787 u33 33) u36 36),(R (R Z3100 u122 122) u128 128),(R Z957 u17 17)⟩⟩,⟨⟨Z333,Z1216,Z2332,Z3820⟩,⟨Z550,Z1435,(R Z2565 u178 178),Z4058⟩,⟨Z791,Z1565,Z2850,Z791⟩,⟨Z990,(R u37 Z1913 37),(R Z3155 u117 117),Z990⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1066 85),Z2011,(R Z3259 u128 128)⟩,⟨Z462,(R u121 Z1271 121),(R u106 Z2374 106),(R (R Z3928 u36 36) u100 100)⟩,⟨(R Z614 u108 108),Z1501,Z2642,Z4125⟩,⟨Z823,Z1598,(R u121 Z2937 121),Z823⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1130 21),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3428⟩,⟨(R u106 Z500 106),(R Z1339 u122 122),Z2411,Z3959⟩,⟨Z698,Z1529,Z2688,Z4166⟩,⟨Z929,(R Z1654 u128 128),(R u121 Z3027 121),Z929⟩⟩,⟨⟨Z181,Z1182,(R u44 Z2230 44),Z3645⟩,⟨Z532,Z1423,Z2476,Z4026⟩,⟨Z769,Z1550,(R Z2804 u117 117),Z769⟩,⟨Z969,Z1811,Z3105,Z969⟩⟩,⟨⟨(R Z347 u69 69),(R u120 Z1221 120),Z2349,Z3866⟩,⟨Z557,Z1439,Z2583,(R (R Z4067 u36 36) u100 100)⟩,⟨Z797,Z1571,(R u120 Z2898 120),Z797⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1936 101),(R (R Z3181 u64 64) u190 190),(R (R Z1015 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1034,(R u37 Z1969 37),(R (R Z3206 u122 122) u128 128)⟩,⟨Z404,(R u120 Z1227 120),(R u106 Z2361 106),(R (R Z3906 u36 36) u100 100)⟩,⟨Z565,(R u21 Z1449 21),(R Z2592 u122 122),Z4076⟩,⟨Z809,Z1584,(R (R u120 Z2909 120) u128 128),Z809⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1081 21),(R u120 Z2051 120),Z3317⟩,⟨(R Z481 u42 42),(R (R Z1309 u28 28) u154 154),Z2388,Z3938⟩,⟨(R Z643 u5 5),Z1511,Z2647,Z4133⟩,⟨Z897,Z1606,(R u121 Z2942 121),Z897⟩⟩,⟨⟨Z139,(R u21 Z1141 21),Z2170,Z3500⟩,⟨(R u106 Z505 106),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2416,Z3971⟩,⟨Z719,Z1537,Z2771,Z719⟩,⟨Z941,Z1712,(R u121 Z3038 121),Z941⟩⟩,⟨⟨Z285,Z1196,(R u101 Z2304 101),Z3670⟩,⟨Z542,Z1428,(R (R Z2486 u108 108) u128 128),Z4040⟩,⟨Z777,Z1557,(R u120 Z2837 120),Z777⟩,⟨Z980,(R u101 Z1889 101),(R u57 Z3118 57),Z980⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1038,(R u101 Z1987 101),Z3211⟩,⟨(R u65 Z437 65),(R u57 Z1239 57),(R u106 Z2367 106),Z3917⟩,⟨Z596,(R u85 Z1478 85),(R (R Z2616 u59 59) u179 179),(R (R Z4105 u36 36) u100 100)⟩,⟨Z814,Z1588,(R u57 Z2918 57),Z814⟩⟩,⟨⟨Z88,(R u85 Z1104 85),(R Z2059 u100 100),Z3323⟩,⟨Z491,(R (R Z1314 u28 28) u154 154),Z2394,Z3945⟩,⟨(R Z666 u69 69),Z1515,Z2662,Z4141⟩,⟨(R Z906 u17 17),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2947 57),(R Z906 u17 17)⟩⟩,⟨⟨Z153,(R u85 Z1156 85),(R Z2217 u108 108),Z3519⟩,⟨Z518,Z1389,Z2421,Z3978⟩,⟨Z724,Z1541,(R u120 Z2791 120),Z724⟩,⟨Z946,(R u106 Z1758 106),Z3052,Z946⟩⟩,⟨⟨(R Z298 u69 69),Z1213,(R u101 Z2322 101),Z3756⟩,⟨Z546,Z1432,(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z4053 u36 36) u100 100)⟩,⟨Z785,Z1561,(R u120 Z2841 120),Z785⟩,⟨(R Z985 u81 81),Z1905,(R u121 Z3143 121),(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1998 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z455,(R u57 Z1251 57),Z2371,Z3923⟩,⟨Z603,(R u85 Z1493 85),Z2627,(R (R Z4112 u36 36) u100 100)⟩,⟨Z820,Z1595,(R (R (R u57 Z2929 57) u59 59) u185 185),Z820⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1110 85),(R u121 Z2102 121),Z3412⟩,⟨Z497,(R Z1336 u122 122),Z2402,Z3952⟩,⟨Z671,Z1519,(R u120 Z2680 120),Z4151⟩,⟨Z924,Z1640,(R u57 Z2953 57),Z924⟩⟩,⟨⟨Z175,(R u85 Z1168 85),(R Z2221 u108 108),Z3545⟩,⟨Z528,Z1393,Z2432,(R (R Z4022 u36 36) u100 100)⟩,⟨Z756,Z1545,(R u120 Z2795 120),Z756⟩,⟨(R Z959 u17 17),Z1808,(R (R (R Z3101 u108 108) u122 122) u128 128),(R Z959 u17 17)⟩⟩,⟨⟨Z334,(R u120 Z1217 120),Z2339,Z3823⟩,⟨Z551,Z1436,(R Z2567 u178 178),Z4062⟩,⟨Z793,Z1566,Z2851,Z793⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1932 101),Z3158,(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2026,(R Z3260 u128 128)⟩,⟨Z465,(R u121 Z1274 121),Z2375,Z3930⟩,⟨(R Z615 u108 108),Z1504,Z2643,Z4126⟩,⟨Z824,Z1599,(R u121 Z2938 121),Z824⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1131 21),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3445⟩,⟨(R u106 Z501 106),(R Z1340 u122 122),Z2412,Z3960⟩,⟨Z705,Z1530,(R u120 Z2691 120),Z4167⟩,⟨(R Z930 u81 81),(R Z1655 u128 128),(R u121 Z3028 121),(R Z930 u81 81)⟩⟩,⟨⟨Z184,Z1187,(R u44 Z2233 44),Z3649⟩,⟨Z534,Z1424,(R (R Z2482 u108 108) u128 128),Z4027⟩,⟨Z772,Z1551,Z2806,Z772⟩,⟨Z970,(R (R Z1813 u97 97) u100 100),(R u57 Z3106 57),Z970⟩⟩,⟨⟨(R Z352 u69 69),Z1222,(R Z2351 u42 42),Z3868⟩,⟨Z558,Z1440,Z2586,Z4069⟩,⟨Z804,Z1572,(R u120 Z2901 120),Z804⟩,⟨Z1018,(R u101 Z1937 101),(R (R Z3182 u64 64) u190 190),Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1035,(R u37 Z1972 37),(R (R Z3207 u122 122) u128 128)⟩,⟨Z406,(R u120 Z1228 120),(R u106 Z2362 106),Z3908⟩,⟨Z566,(R u21 Z1452 21),(R Z2593 u122 122),Z4077⟩,⟨Z810,Z1585,(R (R u120 Z2910 120) u128 128),Z810⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1083 21),Z2052,Z3318⟩,⟨Z486,(R (R Z1310 u28 28) u154 154),Z2389,Z3939⟩,⟨Z645,Z1512,Z2649,Z4134⟩,⟨Z898,Z1620,(R u121 Z2943 121),Z898⟩⟩,⟨⟨Z146,(R u21 Z1142 21),(R u44 Z2177 44),Z3501⟩,⟨Z506,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2417,Z3972⟩,⟨Z720,Z1538,(R (R Z2776 u53 53) u56 56),Z720⟩,⟨Z943,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u121 Z3039 121),Z943⟩⟩,⟨⟨Z287,Z1199,(R u101 Z2310 101),Z3742⟩,⟨Z543,Z1429,(R (R Z2487 u108 108) u128 128),Z4041⟩,⟨Z780,Z1558,(R u120 Z2838 120),Z780⟩,⟨Z981,(R u101 Z1891 101),(R u121 Z3132 121),Z981⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1039,(R u101 Z1995 101),Z3226⟩,⟨(R u65 Z440 65),(R u57 Z1242 57),(R u106 Z2368 106),Z3918⟩,⟨Z597,(R u85 Z1481 85),(R (R Z2618 u59 59) u179 179),(R (R Z4106 u36 36) u100 100)⟩,⟨Z815,Z1589,(R u57 Z2923 57),Z815⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1106 85),(R u121 (R u106 Z2093 106) 121),Z3325⟩,⟨(R u106 Z492 106),Z1325,Z2398,Z3946⟩,⟨(R Z668 u69 69),Z1516,(R u120 Z2674 120),Z4145⟩,⟨Z920,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2948 57),Z920⟩⟩,⟨⟨Z158,(R u85 Z1157 85),(R Z2218 u108 108),Z3521⟩,⟨Z520,Z1390,Z2425,Z3979⟩,⟨Z728,Z1542,(R u120 Z2792 120),Z728⟩,⟨Z954,(R (R Z1761 u97 97) u100 100),Z3087,Z954⟩⟩,⟨⟨Z331,Z1214,Z2325,Z3810⟩,⟨Z547,Z1433,(R Z2562 u178 178),Z4055⟩,⟨Z787,Z1562,(R u120 Z2842 120),Z787⟩,⟨(R Z988 u81 81),(R u37 Z1910 37),(R u121 Z3144 121),(R Z988 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1060 85),(R u101 Z1999 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z459,(R u121 Z1265 121),(R u106 Z2372 106),Z3924⟩,⟨Z612,Z1496,Z2630,(R (R Z4113 u36 36) u100 100)⟩,⟨Z821,Z1596,(R u121 Z2935 121),Z821⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1111 85),(R u121 Z2106 121),Z3425⟩,⟨(R u106 Z498 106),(R Z1337 u122 122),Z2404,Z3953⟩,⟨Z684,Z1520,(R u120 Z2684 120),Z4152⟩,⟨Z925,Z1644,(R u57 Z2955 57),Z925⟩⟩,⟨⟨Z178,(R u85 Z1169 85),Z2222,Z3546⟩,⟨Z529,Z1421,Z2435,Z4024⟩,⟨Z760,Z1546,Z2796,Z760⟩,⟨Z967,Z1809,(R (R Z3102 u108 108) u122 122),Z967⟩⟩,⟨⟨Z335,(R u120 Z1218 120),Z2343,Z3825⟩,⟨Z554,Z1437,Z2579,Z4063⟩,⟨Z794,Z1569,(R Z2858 u117 117),Z794⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1933 101),(R (R Z3179 u64 64) u190 190),(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1077 21),(R u120 Z2045 120),(R Z3261 u128 128)⟩,⟨Z471,(R u121 Z1277 121),Z2379,Z3931⟩,⟨(R Z616 u108 108),Z1506,Z2644,Z4130⟩,⟨Z827,Z1600,(R u121 Z2939 121),Z827⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1132 21),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3488⟩,⟨Z502,Z1341,Z2413,Z3965⟩,⟨Z709,Z1532,(R Z2697 u100 100),Z709⟩,⟨(R Z932 u81 81),(R Z1656 u128 128),(R u121 Z3029 121),(R Z932 u81 81)⟩⟩,⟨⟨(R Z189 u100 100),Z1190,(R u44 Z2242 44),Z3661⟩,⟨Z538,Z1425,(R Z2483 u108 108),Z4033⟩,⟨Z773,Z1553,Z2823,Z773⟩,⟨Z971,(R (R Z1814 u97 97) u100 100),(R u57 Z3111 57),Z971⟩⟩,⟨⟨Z401,(R u120 Z1223 120),(R u106 Z2356 106),Z3896⟩,⟨Z559,Z1441,(R Z2588 u122 122),Z4070⟩,⟨Z805,Z1580,(R u120 Z2904 120),Z805⟩,⟨Z1019,(R u101 Z1938 101),(R (R Z3184 u64 64) u190 190),Z1019⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
