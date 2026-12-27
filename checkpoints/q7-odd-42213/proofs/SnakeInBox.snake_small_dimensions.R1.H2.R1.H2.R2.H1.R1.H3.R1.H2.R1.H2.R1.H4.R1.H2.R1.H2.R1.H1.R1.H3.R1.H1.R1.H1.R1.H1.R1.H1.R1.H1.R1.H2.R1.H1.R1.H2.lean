import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2728004 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3506485) (lf 141838207991812) (lf 141838207991812)) (lf 53328528777233) (lf 106115557187765) (lf 140202833862871)) (node (node (lf 15944059559941) (lf 3359091) (lf 15944059559941) (lf 15944059559941)) (lf 127004935774343) (lf 106115557171361) (lf 66527500754985)) (node (node (lf 12147925139) (lf 92369580261406) (lf 12147925139) (lf 12147925139)) (lf 7449600047) (lf 14027432133) (lf 16577781943)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 118211661586583) (lf 141304358772929))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (lf 123705863938201) (lf 9298023808194401632412) (lf 6510338081)) (node (node (lf 9961593105863934074886) (lf 3441021) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10920940888539839889416) (lf 15369609413) (lf 1941613)) (node (node (lf 30238247673863) (lf 125355600674856) (lf 30238247673863) (lf 30238247673863)) (lf 35737416605737) (lf 7449862223) (lf 8523833403)) (node (lf 33537051025429) (lf 136901614297257) (lf 16846135515) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3178841) (lf 11208302727) (lf 11208302727)) (lf 55528894275589) (lf 69823216672815) (lf 15504023779)) (node (node (lf 114910844690577) (lf 125353990062096) (lf 114910844690577) (lf 114910844690577)) (lf 385069) (lf 127007486173319) (lf 1648386740299874350)) (node (node (lf 118207768879239) (lf 126456051843126) (lf 118207768879239) (lf 118207768879239)) (lf 3557187603) (lf 15101206735) (lf 1711436585126035516)) (node (lf 8117414157133615939724) (lf 9150449853405299277976) (lf 139103322218715) (lf 3162395))) (node (node (node (lf 92918464454791) (lf 3359079) (lf 92918464454791) (lf 92918464454791)) (lf 1026919682631049348) (lf 7084410014100092207262) (lf 61029942616103)) (node (node (lf 12013723795) (lf 136349643374616) (lf 12013723795) (lf 12013723795)) (lf 15906250925) (lf 745551) (lf 2023603)) (node (node (lf 1677910037) (lf 1753174) (lf 1677910037) (lf 1677910037)) (lf 103916265447589) (lf 14832787653) (lf 141304358985967)) (node (lf 8191210140627843072142) (lf 35738222026805) (lf 69825498701915) (lf 3424553)))) (node (node (node (node (lf 9798992004) (lf 3424567) (lf 9798992004) (lf 9798992004)) (lf 53330676293657) (lf 139100906021021) (lf 140202833862815)) (node (node (lf 9887797121270329483268) (lf 3375481) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875298439) (lf 141300197695649) (lf 1621361843598295080)) (node (node (lf 99516071190661) (lf 117658348077086) (lf 99516071190661) (lf 99516071190661)) (lf 12819243183) (lf 14832738501) (lf 141303956299961)) (node (node (lf 87421711769747) (lf 2064508) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925142) (lf 999917328870719638) (lf 141303956119745))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (lf 123705863905425) (lf 35738356244511) (lf 141302345490641)) (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (lf 92919941079177) (lf 1630279) (lf 1639378441399271468)) (node (node (lf 30238650327047) (lf 139649252048936) (lf 30238650327047) (lf 30238650327047)) (lf 11215908654132681342992) (lf 16040730831) (lf 16980598971)) (node (lf 51131384602653) (lf 136902151184565) (lf 14967070875) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3178845) (lf 13355835527) (lf 13355835527)) (lf 95119098552453) (lf 140200686117051) (lf 13134568226422340206660)) (node (node (lf 7674638256168252850316) (lf 139647641436176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1532079) (lf 15637995717) (lf 140203773255855)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (lf 12550840499) (lf 14027432081) (lf 141304224522429)) (node (lf 52231030431771) (lf 8254906427) (lf 15101305037) (lf 3490077))) (node (node (node (lf 11342520455) (lf 3539303) (lf 11342520455) (lf 11342520455)) (lf 30239321546759) (lf 9371810785588483047582) (lf 13208337187768711561254)) (node (node (lf 1220629) (lf 92369446043676) (lf 1220629) (lf 1220629)) (lf 15906349229) (lf 1794255) (lf 1859795)) (node (node (lf 101715094462613) (lf 125359358771296) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571348) (lf 14765670596) (lf 140204578824383)) (node (lf 18144022470673) (lf 68723570860085) (lf 69825498701903) (lf 3195179)))) (node (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (lf 123705863954589) (lf 139101174472877) (lf 140202699579599)) (node (node (lf 112710479126669) (lf 3473785) (lf 112710479126669) (lf 112710479126669)) (lf 1035927981531652230) (lf 1613893) (lf 16712016103)) (node (node (lf 10537312389) (lf 1294366) (lf 10537312389) (lf 10537312389)) (lf 11745419407) (lf 14832738445) (lf 140754200477880)) (node (node (lf 120407194820755) (lf 139654889193596) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719541) (lf 8120967255) (lf 1157563659344150720))) (node (node (node (lf 1543577607) (lf 3244363) (lf 1543577607) (lf 1543577607)) (lf 8265006124671624773776) (lf 69823350956087) (lf 141302345375905)) (node (node (lf 113811198828687) (lf 3539327) (lf 113811198828687) (lf 113811198828687)) (lf 97318121808009) (lf 1468229558850871302) (lf 139104127393965)) (node (node (lf 84023517438318590189256710) (lf 123157382692916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318390276241) (lf 13893165199) (lf 1144052860663316666)) (node (lf 85837127663781805736230924) (lf 106115288604825) (lf 68725987057755) (lf 3490067))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905424130181) (lf 140200686117023) (lf 130307766132933)) (node (node (lf 1812111379) (lf 98966247473176) (lf 1812111379) (lf 1812111379)) (lf 7315267629) (lf 15637979273) (lf 1007715)) (node (node (lf 118209782145159) (lf 126456722931776) (lf 118209782145159) (lf 118209782145159)) (lf 12550824083) (lf 5839151123) (lf 1153060609606779068)) (node (lf 122606352326807) (lf 16845873339) (lf 123709890863261) (lf 3522847))) (node (node (node (lf 10268778629) (lf 3309933) (lf 10268778629) (lf 10268778629)) (lf 56628540137479) (lf 1441187619047702576) (lf 9076870068535266394278)) (node (node (lf 29138736029701) (lf 117658213859356) (lf 29138736029701) (lf 29138736029701)) (lf 3288719399) (lf 6241787981) (lf 17114800375)) (node (node (lf 101715631349909) (lf 138553498501216) (lf 101715631349909) (lf 101715631349909)) (lf 1499191) (lf 14765555860) (lf 9445881521099197104318)) (node (lf 35736342749209) (lf 68723839311925) (lf 69825364451359) (lf 3326251)))) (node (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (lf 123705863954577) (lf 139100905971869) (lf 9371954918371161129118)) (node (node (lf 918828892453732493) (lf 3219847) (lf 918828892453732493) (lf 918828892453732493)) (lf 26940786663433) (lf 13758931077) (lf 136904835899561)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (lf 8781505959783715618958) (lf 5436465223) (lf 8523849851)) (node (lf 981886983952621714) (lf 106115288719529) (lf 189124053745688) (lf 3252619))) (node (node (node (lf 2617434119) (lf 3178833) (lf 2617434119) (lf 2617434119)) (lf 29139809902597) (lf 34638576148511) (lf 9445746397716005126304)) (node (node (lf 26939175837705) (lf 100065222246416) (lf 26939175837705) (lf 26939175837705)) (lf 8560081976655523119240) (lf 15503909063) (lf 1957999)) (node (node (lf 87421443301511) (lf 105565330604086) (lf 87421443301511) (lf 87421443301511)) (lf 864788446778294416) (lf 1712209) (lf 1711436586065690716)) (node (lf 121508719763613) (lf 7084382990303170461848) (lf 68725987057693) (lf 3408153))) (node (node (node (lf 22541666164741) (lf 3391845) (lf 22541666164741) (lf 22541666164741)) (lf 125906229436549) (lf 105015642808479) (lf 1044961022799544484)) (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (lf 7315234829) (lf 127556637982856) (lf 1666398938913718322)) (node (node (lf 7896026202252887867526) (lf 139650862661696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1387141674136125460) (lf 1728659) (lf 1720444884832075870)) (node (lf 122606218076303) (lf 12550824091) (lf 16980353181) (lf 3227943))) (node (node (node (lf 11342585993) (lf 3244399) (lf 11342585993) (lf 11342585993)) (lf 96218610196615) (lf 106115691421857) (lf 9076870067985174806694)) (node (node (lf 99516071190675) (lf 1277980) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 7315497029) (lf 17114783975)) (node (node (lf 828750302635278484) (lf 136354743648356) (lf 828750302635278484) (lf 828750302635278484)) (lf 1396146124410372118) (lf 5839052823) (lf 141304359002337)) (node (lf 53330676293663) (lf 33538661785629) (lf 123710025195735) (lf 3375413))))) (node (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (lf 53330676293661) (lf 139101174472891) (lf 123710025162911)) (node (node (lf 24740957921293) (lf 3391859) (lf 24740957921293) (lf 24740957921293)) (lf 100617059360903) (lf 141300197728441) (lf 66527500738601)) (node (node (lf 86321931657349) (lf 98966650126366) (lf 86321931657349) (lf 86321931657349)) (lf 7449468943) (lf 14832771277) (lf 16577650871)) (node (node (lf 32437673631771) (lf 138553901154406) (lf 32437673631771) (lf 32437673631771)) (lf 105015642742935) (lf 122609976533143) (lf 141304224751841))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (lf 123705863938193) (lf 9298023808193998979228) (lf 12986944728738600452128)) (node (node (lf 87420906365063) (lf 3506557) (lf 87420906365063) (lf 87420906365063)) (lf 10920940892388331929608) (lf 13758931077) (lf 68726792429645)) (node (node (lf 47832447000599) (lf 1376296) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605713) (lf 7449731087) (lf 8255135803)) (node (lf 51129237069845) (lf 136901614297241) (lf 14832853147) (lf 3416479))) (node (node (node (lf 13355786375) (lf 3211609) (lf 13355786375) (lf 13355786375)) (lf 10773132750418941878276) (lf 69823216672799) (lf 15436906723)) (node (node (lf 6493974569610265067656) (lf 1179664) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 163831125229612) (lf 127008023044231) (lf 140203773452495)) (node (node (lf 118209782161559) (lf 1490998) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 14027448465) (lf 141304224768237)) (node (lf 8117414157133615890572) (lf 4228358203) (lf 123709890977949) (lf 3244315))) (node (node (node (lf 9731907719) (lf 3408231) (lf 9731907719) (lf 9731907719)) (lf 1368103) (lf 9371810785588751548590) (lf 61029808365607)) (node (node (lf 14161207443) (lf 138548666662936) (lf 14161207443) (lf 14161207443)) (lf 12684992677) (lf 181425459019852) (lf 2056419)) (node (node (lf 2214797333) (lf 136353804124246) (lf 2214797333) (lf 2214797333)) (lf 103916265447573) (lf 14832787605) (lf 141304358953199)) (node (lf 8191210140077751713934) (lf 35738222026781) (lf 53332690001999) (lf 3457321)))) (node (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (lf 53330676293649) (lf 106115557138605) (lf 140202699612375)) (node (node (lf 86321394720901) (lf 3408249) (lf 86321394720901) (lf 86321394720901)) (lf 819750800968704134) (lf 7121298999747529801888) (lf 136904835916005)) (node (node (lf 10268876933) (lf 123155906297886) (lf 10268876933) (lf 10268876933)) (lf 11879702671) (lf 15906480325) (lf 141303956185273)) (node (node (lf 102815008792731) (lf 2080894) (lf 102815008792731) (lf 102815008792731)) (lf 9076626847213796245654) (lf 1108007568553951382) (lf 1157564759124410560))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454617) (lf 69823350956091) (lf 141302345490593)) (node (node (lf 113811198713999) (lf 3408255) (lf 113811198713999) (lf 113811198713999)) (lf 128104447402149) (lf 56630687948871) (lf 139104127590605)) (node (node (lf 47830836371463) (lf 100067638165556) (lf 47830836371463) (lf 47830836371463)) (lf 106114751783081) (lf 14027448463) (lf 17114816731)) (node (lf 51131384569877) (lf 101716973658265) (lf 16846119067) (lf 3178761))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (lf 125905692598437) (lf 106115691372719) (lf 13134568226422340206628)) (node (node (lf 7674638256168252850312) (lf 85772107743256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12483674284) (lf 13356277897) (lf 139654017630382)) (node (node (lf 100615985488007) (lf 117660629778496) (lf 100615985488007) (lf 100615985488007)) (lf 12148170899) (lf 123709085556881) (lf 139104127525053)) (node (lf 86441664369572614550798358) (lf 94905178124558541550665754) (lf 16980386013) (lf 3522845))) (node (node (node (lf 84122371432581) (lf 3178857) (lf 84122371432581) (lf 84122371432581)) (lf 56628540153895) (lf 1581121) (lf 128108608413863)) (node (node (lf 29138736029715) (lf 98966515908636) (lf 29138736029715) (lf 29138736029715)) (lf 15906218125) (lf 14631420108) (lf 1859763)) (node (node (lf 88520954929289) (lf 126458870415456) (lf 88520954929289) (lf 88520954929289)) (lf 828761849185206420) (lf 14765670548) (lf 9445881521099734106334)) (node (lf 35736342749213) (lf 68723570860061) (lf 53332689936415) (lf 3244331)))) (node (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (lf 88521357598865) (lf 139101174472861) (lf 122609976598687)) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (lf 1384489) (lf 178125984538628) (lf 136904835915945)) (node (node (lf 12147990677) (lf 136350046027806) (lf 12147990677) (lf 12147990677)) (lf 16040452263) (lf 15906480269) (lf 136905708339384)) (node (lf 837756402579759250) (lf 101717107974313) (lf 6510272537) (lf 3162371))) (node (node (node (lf 4764803079) (lf 3293515) (lf 4764803079) (lf 4764803079)) (lf 1351717) (lf 35738356146207) (lf 1153045214564942032)) (node (node (lf 927837190414786694) (lf 83572547584016) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716168319113) (lf 14430101703) (lf 138554371768524)) (node (node (lf 87421443301523) (lf 1474612) (lf 87421443301523) (lf 87421443301523)) (lf 864788446912544936) (lf 16040845519) (lf 2072701)) (node (lf 121506572230797) (lf 136902151184553) (lf 68725718605853) (lf 3178773))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 105015911309471) (lf 130307766132901)) (node (node (lf 5570207763) (lf 100065759117336) (lf 5570207763) (lf 5570207763)) (lf 4094009381) (lf 127557309087940) (lf 1007699)) (node (node (lf 6715326495144419672198) (lf 1572928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 837769598330101906) (lf 6107586579) (lf 1139548160517701820)) (node (lf 122608365609119) (lf 12819325107) (lf 139103322218653) (lf 3178789))) (node (node (node (lf 11342520453) (lf 3342701) (lf 11342520453) (lf 11342520453)) (lf 10846928735012546469894) (lf 1441187619047702560) (lf 8781695141208057757862)) (node (node (lf 29139004465157) (lf 123155772080156) (lf 29139004465157) (lf 29139004465157)) (lf 4228259887) (lf 7315529805) (lf 16712130791)) (node (node (lf 101715094446217) (lf 139653010145376) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579116744491030) (lf 1761367) (lf 9445881518900173848766)) (node (lf 53328528793625) (lf 35738221912093) (lf 69825364418639) (lf 3457327)))) (node (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (lf 123708011454623) (lf 139100905906333) (lf 9371950412022486253726)) (node (node (lf 918828892453707908) (lf 3375485) (lf 918828892453707908) (lf 918828892453707908)) (lf 57727649128487) (lf 1876165) (lf 15638241449)) (node (node (lf 30238247673875) (lf 100066832859176) (lf 30238247673875) (lf 30238247673875)) (lf 1450033) (lf 7449747535) (lf 8389615707)) (node (lf 1286173) (lf 106115288719513) (lf 6376104027) (lf 3260675))) (node (node (node (lf 4764917767) (lf 3293521) (lf 4764917767) (lf 4764917767)) (lf 55528894308389) (lf 69823216705591) (lf 1153045214564843680)) (node (node (lf 114908697059469) (lf 105562780467216) (lf 114908697059469) (lf 114908697059469)) (lf 8560118005452542083208) (lf 14430036103) (lf 69826438291535)) (node (node (lf 100615985504407) (lf 117659958689846) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 53331750412305) (lf 1711436586065690684)) (node (lf 6936696433977169445004) (lf 9150449853405433594024) (lf 68725718491165) (lf 3473689))) (node (node (node (lf 22541666230281) (lf 3424613) (lf 22541666230281) (lf 22541666230281)) (lf 810742502202318980) (lf 140200551833775) (lf 1062975421309026468)) (node (node (lf 12013707411) (lf 125354526933016) (lf 12013707411) (lf 12013707411)) (lf 11879686309) (lf 127557309087880) (lf 2056439)) (node (node (lf 7896026205551489900678) (lf 123159664394326) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1387137825643986964) (lf 14698602707) (lf 1720444884832075838)) (node (lf 8191075032088930599054) (lf 16845856923) (lf 139103053652125) (lf 3309863))) (node (node (node (lf 11342651529) (lf 3285391) (lf 11342651529) (lf 11342651529)) (lf 127005338443943) (lf 106115691389089) (lf 1908841)) (node (node (lf 10268876947) (lf 136349911810076) (lf 10268876947) (lf 10268876947)) (lf 3154436111) (lf 7315628109) (lf 17114783959)) (node (node (lf 828746454143238280) (lf 138553766936676) (lf 828746454143238280) (lf 828746454143238280)) (lf 1396149973036613654) (lf 47834326425623) (lf 141304359002305)) (node (lf 35736342732825) (lf 68723570810925) (lf 140202833862875) (lf 3391797))))) (node (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (lf 35736342700049) (lf 103916399665309) (lf 140202833862863)) (node (node (lf 42333143965709) (lf 3539315) (lf 42333143965709) (lf 42333143965709)) (lf 127005875364007) (lf 106115557105825) (lf 1621361843598311524)) (node (node (lf 99516339658901) (lf 100066161770526) (lf 99516339658901) (lf 99516339658901)) (lf 91277957943850287122137102) (lf 15906513101) (lf 2039929)) (node (node (lf 50029859676187) (lf 139653412798566) (lf 50029859676187) (lf 50029859676187)) (lf 7010591510958326464662) (lf 135804653068439) (lf 141304224751809))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (lf 123708011454621) (lf 1564735) (lf 141302345490653)) (node (node (lf 113809185431687) (lf 3539325) (lf 113809185431687) (lf 113809185431687)) (lf 10920940892388331913224) (lf 125907840311429) (lf 68726792429613)) (node (node (lf 30238650327059) (lf 136350717116456) (lf 30238650327059) (lf 30238650327059)) (lf 35737416572945) (lf 14027448519) (lf 17114833147)) (node (lf 51131384569883) (lf 106115288703145) (lf 14967070931) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3227993) (lf 10134610055) (lf 10134610055)) (lf 10773348923201055662084) (lf 69823216607263) (lf 1876069)) (node (node (lf 7674566190327676371080) (lf 136349106503696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1433773) (lf 1035945575865442438) (lf 140203773452463)) (node (node (lf 100615985488019) (lf 136351656640566) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 123709085573265) (lf 141304224768221)) (node (lf 1302559) (lf 4094124083) (lf 16980353243) (lf 3277083))) (node (node (node (lf 92919001325703) (lf 3424615) (lf 92919001325703) (lf 92919001325703)) (lf 30239724216359) (lf 9371810785588751548574) (lf 13208364209916567371846)) (node (node (lf 12013756563) (lf 139648178307096) (lf 12013756563) (lf 12013756563)) (lf 11611185293) (lf 1695949) (lf 2056403)) (node (node (lf 10330320810210796666888) (lf 138552827412566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101716973625493) (lf 14161584277) (lf 141304358887647)) (node (lf 1318945) (lf 68723839311931) (lf 69825498701911) (lf 3522857)))) (node (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (lf 88521357631641) (lf 106115557138589) (lf 122610245099679)) (node (node (lf 112709673787525) (lf 3424633) (lf 112709673787525) (lf 112709673787525)) (lf 1035927981531660455) (lf 9445602264933595545776) (lf 15638257893)) (node (node (lf 12147957909) (lf 125354929586206) (lf 12147957909) (lf 12147957909)) (lf 16040468655) (lf 13758931085) (lf 140754200477928)) (node (node (lf 120407194837147) (lf 138555109113976) (lf 120407194837147) (lf 120407194837147)) (lf 9076653869361651826838) (lf 1108003719927611542) (lf 1157564759124213952))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (lf 123708011454609) (lf 35738356211759) (lf 141302345474257)) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (lf 101716705222823) (lf 56630687883271) (lf 139104127590573)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (lf 97318524493969) (lf 14966972615) (lf 17114816699)) (node (lf 85835946946058649289785356) (lf 136901614280873) (lf 9224371956933029675162) (lf 3178765))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (lf 99517145063557) (lf 140200686117047) (lf 13134550210374361710628)) (node (node (lf 7674638256168252833928) (lf 86871619387416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288703013) (lf 15638077639) (lf 131407076245678)) (node (node (lf 118208171532423) (lf 123158187999296) (lf 118208171532423) (lf 118208171532423)) (lf 12550856883) (lf 15101206673) (lf 1153060609606910172)) (node (lf 86441664369572614550798350) (lf 12819341499) (lf 15101304989) (lf 3359007))) (node (node (node (lf 9731907717) (lf 3260777) (lf 9731907717) (lf 9731907717)) (lf 56627600613383) (lf 35738356162593) (lf 131407143297191)) (node (node (lf 29139004465171) (lf 100066027552796) (lf 29139004465171) (lf 29139004465171)) (lf 8707709976289488437388) (lf 1679437) (lf 1728691)) (node (node (lf 101715631349911) (lf 1835104) (lf 101715631349911) (lf 101715631349911)) (lf 846776247694688404) (lf 14094467220) (lf 9445881521099734106302)) (node (lf 53328528793629) (lf 35738221977645) (lf 69825498701855) (lf 3260715)))) (node (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (lf 106113677910169) (lf 103915996946589) (lf 140202699579551)) (node (node (lf 112710479093893) (lf 3539321) (lf 112710479093893) (lf 112710479093893)) (lf 26940786663461) (lf 1679557) (lf 15638257833)) (node (node (lf 12147925125) (lf 138549069316126) (lf 12147925125) (lf 12147925125)) (lf 16040583343) (lf 8707854109071898083468) (lf 140754200363192)) (node (lf 981886983952629915) (lf 101717107974297) (lf 8120885273) (lf 3187075))) (node (node (node (lf 1543626759) (lf 3342667) (lf 1543626759) (lf 1543626759)) (lf 29140078370853) (lf 69823350956079) (lf 1013431976714698912)) (node (node (lf 927837191354310790) (lf 85771570872336) (lf 927837191354310790) (lf 927837191354310790)) (lf 128104447385737) (lf 15503843527) (lf 130307430383788)) (node (node (lf 100615582834835) (lf 136351522422836) (lf 100615582834835) (lf 100615582834835)) (lf 864788446912544912) (lf 16040714383) (lf 68727732019261)) (node (lf 121508719730843) (lf 136902151184537) (lf 68725987057741) (lf 3277079))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 13745036271623) (lf 13745036271623)) (lf 125906229502117) (lf 140200551866551) (lf 1062977070778040516)) (node (node (lf 82814444134824463330082835) (lf 105563317338136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7315234853) (lf 114362498449544) (lf 1007667)) (node (node (lf 7895918115861830975622) (lf 136352327729216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 1761491) (lf 1153060608667254972)) (node (lf 87421577519247) (lf 12819325083) (lf 16980353229) (lf 3195173))) (node (node (node (lf 92919001391241) (lf 3162479) (lf 92919001391241) (lf 92919001391241)) (lf 10847144907794660253702) (lf 1441187619047604256) (lf 9076843046387410583718)) (node (node (lf 10182728842672787832836) (lf 125354795368476) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3288719375) (lf 5436448781) (lf 16712130775)) (node (node (lf 6789122479188201341064) (lf 126459138850916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149973036711974) (lf 6376054855) (lf 9408965512754617893054)) (node (lf 35736342749201) (lf 68723839311917) (lf 69825364418591) (lf 3178801)))) (node (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (lf 88521223381137) (lf 7084401006900703232156) (lf 1843297)) (node (node (lf 25840603766799) (lf 3391869) (lf 25840603766799) (lf 25840603766799)) (lf 26940786647049) (lf 1613957) (lf 16712016041)) (node (node (lf 30238650343447) (lf 105564391079976) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622121) (lf 5436465167) (lf 8389615675)) (node (lf 18143888236565) (lf 136902151184567) (lf 14967087323) (lf 3293443))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (lf 55528088969221) (lf 69823216705567) (lf 1153045214430625952)) (node (node (lf 114909770817677) (lf 117657408552976) (lf 114909770817677) (lf 114909770817677)) (lf 8560118009301034123400) (lf 15503777927) (lf 69826438291503)) (node (node (lf 118208171548823) (lf 123157516910646) (lf 118208171548823) (lf 118208171548823)) (lf 3691421747) (lf 53331750395921) (lf 1711436586065559612)) (node (lf 8117288054694580748428) (lf 9150449853405433594008) (lf 12839366271999406604316) (lf 3490073))) (node (node (node (lf 9739988966106397196292) (lf 3457381) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1026915284316102788) (lf 140200551833759) (lf 1062977070777794724)) (node (node (lf 14161191059) (lf 126454038577176) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 127557309071496) (lf 2023651)) (node (node (lf 7896026205551422750854) (lf 125358687682646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363464594523139899412) (lf 14430134419) (lf 1720444884831944766)) (node (lf 8191210140627843104918) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3375401))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100616656707719) (lf 106115691323553) (lf 66527500755045)) (node (node (lf 99516339626131) (lf 138548935098396) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 7315496973) (lf 17114783927)) (node (node (lf 828750302635278472) (lf 139653278580836) (lf 828750302635278472) (lf 828750302635278472)) (lf 101717107957911) (lf 52232641372183) (lf 141304358969569)) (node (lf 53328528777241) (lf 68723570810909) (lf 123710025195679) (lf 3424565))))) (node (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 139100906021045) (lf 123710025097375)) (node (node (lf 42333143932933) (lf 3252619) (lf 42333143932933) (lf 42333143932933)) (lf 127005338427527) (lf 141300197728417) (lf 1621361843598311464)) (node (node (lf 10537345173) (lf 105563719991326) (lf 10537345173) (lf 10537345173)) (lf 11879702695) (lf 14027432077) (lf 25233924200)) (node (node (lf 10404369013426366930962) (lf 2031736) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9076653869361651925158) (lf 1108007568553951430) (lf 141304224555201))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (lf 106113677861009) (lf 35738356244535) (lf 123710025212065)) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (lf 101716168335525) (lf 15369543813) (lf 1639370194458083372)) (node (node (lf 47832446984211) (lf 138549740404776) (lf 47832446984211) (lf 47832446984211)) (lf 11215841098488869093392) (lf 14966989007) (lf 16980599003)) (node (lf 51129505521685) (lf 106115288703129) (lf 16846151899) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3277145) (lf 11208351879) (lf 11208351879)) (lf 99517413531813) (lf 106115691405495) (lf 59930430971941)) (node (node (lf 7674638247921714299016) (lf 138548129792016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532077) (lf 14027382981) (lf 131407143362735)) (node (node (lf 118208171532435) (lf 138550679928886) (lf 118208171532435) (lf 118208171532435)) (lf 12282405043) (lf 15101206733) (lf 141304224653533)) (node (lf 34636696870935) (lf 4094124059) (lf 14832853149) (lf 3440925))) (node (node (node (lf 10268778631) (lf 3457383) (lf 10268778631) (lf 10268778631)) (lf 56628003282983) (lf 9371810785588751483038) (lf 13208364209916567371814)) (node (node (lf 7748434236364146507923) (lf 86871887822876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218149) (lf 1794253) (lf 2056371)) (node (node (lf 88520954929301) (lf 139652339056726) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571364) (lf 14832672917) (lf 141304358887615)) (node (lf 18144022470681) (lf 33539064504349) (lf 53332690001951) (lf 3162411)))) (node (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (lf 88521357631633) (lf 139101174472885) (lf 140202699612319)) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (lf 1035923583082487942) (lf 9445602263833815416992) (lf 128108608659625)) (node (node (lf 99516339626117) (lf 126454441230366) (lf 99516339626117) (lf 99516339626117)) (lf 12819226791) (lf 15906611405) (lf 1153058410315186360)) (node (node (lf 120407060603027) (lf 139654620758136) (lf 120407060603027) (lf 120407060603027)) (lf 9076653868811560468630) (lf 1108007568553853078) (lf 1157564758855778496))) (node (node (node (lf 1006706695) (lf 3195211) (lf 1006706695) (lf 1006706695)) (lf 7084274890716363292816) (lf 35738356211743) (lf 141302345474209)) (node (node (lf 113810124955783) (lf 3506559) (lf 113810124955783) (lf 113810124955783)) (lf 101716168335497) (lf 1468220762757849094) (lf 130307497500845)) (node (node (lf 47832446984199) (lf 117659824472116) (lf 47832446984199) (lf 47832446984199)) (lf 106114751766697) (lf 16040714439) (lf 16846119099)) (node (lf 85837127663781805736280084) (lf 136901614280857) (lf 1810525) (lf 3244303))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (lf 125906229469349) (lf 140200686117039) (lf 13134568226422339960868)) (node (node (lf 1543675923) (lf 92369177608216) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 15638077637) (lf 139654017433774)) (node (node (lf 118209782210711) (lf 125357211287616) (lf 118209782210711) (lf 118209782210711)) (lf 12282388627) (lf 1008921229322190992) (lf 1153060609606910140)) (node (lf 86441664369572614550765582) (lf 12685107355) (lf 139103322218701) (lf 3490079))) (node (node (node (lf 92919001325701) (lf 3178861) (lf 92919001325701) (lf 92919001325701)) (lf 56628540203047) (lf 11806208975238779502624) (lf 9076870068535266394310)) (node (node (lf 29139004497941) (lf 105563585773596) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 5436448837) (lf 1126035161941164210)) (node (node (lf 88520954912905) (lf 136354475212896) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163456660) (lf 120960373522580) (lf 9445881521099733975230)) (node (lf 18144022437905) (lf 35738221977629) (lf 69825364451415) (lf 3309867)))) (node (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (lf 123705863954585) (lf 139100905971885) (lf 140202699514015)) (node (node (lf 918820095555379332) (lf 3187075) (lf 918820095555379332) (lf 918820095555379332)) (lf 57727112241189) (lf 15369609413) (lf 16712016101)) (node (node (lf 6641530511650192507012) (lf 139648580960286) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452239) (lf 1695823) (lf 2056315)) (node (lf 981886983818403986) (lf 136901614297269) (lf 8120967193) (lf 3227907))) (node (node (node (lf 4764852231) (lf 3391821) (lf 4764852231) (lf 4764852231)) (lf 55528357437477) (lf 69823350956063) (lf 1153045214564941984)) (node (node (lf 1187857) (lf 86871082516496) (lf 1187857) (lf 1187857)) (lf 6789194545579406164104) (lf 13893165191) (lf 138554371571884)) (node (node (lf 118207768879251) (lf 139650057355316) (lf 118207768879251) (lf 118207768879251)) (lf 864788446912512144) (lf 8781650092566125265038) (lf 68726792364093)) (node (lf 103914654638229) (lf 136901614182553) (lf 53332555702301) (lf 3375385))) (node (node (node (lf 22541129293831) (lf 3375461) (lf 22541129293831) (lf 22541129293831)) (lf 125905692565637) (lf 140200551866527) (lf 1062977070778040484)) (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 1044949476048404616) (lf 811059)) (node (node (lf 7896026205551489900690) (lf 138551351017536) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1387141674136125476) (lf 1794259) (lf 2089087)) (node (lf 122606218076311) (lf 16845889723) (lf 14832738461) (lf 3211559))) (node (node (node (lf 10268844169) (lf 3211631) (lf 10268844169) (lf 10268844169)) (lf 100617059377319) (lf 1441187618913386528) (lf 9076870068535266164902)) (node (node (lf 86321931657363) (lf 126454307012636) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 6241755205) (lf 16712130743)) (node (node (lf 720660063086346376) (lf 1867876) (lf 720660063086346376) (lf 720660063086346376)) (lf 1396149973036711958) (lf 6376054807) (lf 141304359002361)) (node (lf 53328528793617) (lf 68723839311901) (lf 69825364353055) (lf 3211569)))) (node (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (lf 106113677893785) (lf 9298023808194401697948) (lf 53332690051105)) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (lf 10920940892388331929636) (lf 15369543813) (lf 1117020816129425576)) (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622097) (lf 7449731143) (lf 8523833435)) (node (lf 51129505521691) (lf 101717107875993) (lf 14832853203) (lf 3326211))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (lf 55528894341157) (lf 34638307647519) (lf 6913040483)) (node (node (lf 114910844559501) (lf 123154966773776) (lf 114910844559501) (lf 114910844559501)) (lf 8560118009301034107016) (lf 127008023109831) (lf 1648378493358686254)) (node (node (lf 100615582834823) (lf 125356540198966) (lf 100615582834823) (lf 100615582834823)) (lf 3959857203) (lf 1513254010252525584) (lf 14020088513050138345532)) (node (lf 8117414157133615939732) (lf 9150449853405433495704) (lf 15101305051) (lf 3522841))) (node (node (node (lf 84122371432583) (lf 3539301) (lf 84122371432583) (lf 84122371432583)) (lf 1026919682362613892) (lf 140200551768223) (lf 1892455)) (node (node (lf 10403111059) (lf 1245208) (lf 10403111059) (lf 10403111059)) (lf 11879686285) (lf 745549) (lf 2023635)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 1387141674136010772) (lf 14698569875) (lf 1720444884026638398)) (node (lf 8191210140627843104910) (lf 1548349) (lf 1826911) (lf 3408169))) (node (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (lf 127005875314855) (lf 141300197744801) (lf 57731273498665)) (node (node (lf 10537312403) (lf 139648446742556) (lf 10537312403) (lf 10537312403)) (lf 4228243471) (lf 100344827939109294114897932) (lf 16577781975)) (node (node (lf 828750302635262088) (lf 1884262) (lf 828750302635262088) (lf 828750302635262088)) (lf 105015777091735) (lf 12617996332616565440534) (lf 141304358969537)) (node (lf 35736342732817) (lf 68723570745373) (lf 123710025162959) (lf 3473717))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x264e0f5842f08e5 0x265649d85911279 0xe161c286e10719 0x43c129841506dd) (w 0x265e1a38388871b 0x2666087824d06dd 0x110c4cdc7190eb9 0xb8c17281ba933b)) (q (w 0x112422782ca933f 0x1b4e369875c8893 0x268603380710011 0x21624d1c7810c79) (w 0xe9c1b44859913e 0x1bec3088586934b 0x20f6454883c934f 0x26a633486d706f1))) (q (q (w 0x26724d5c8a91009 0x227c44e49ad8bda 0xdd24d8c84f135f 0x914161844104ca) (w 0x1e543cc87d30fd6 0x26ce00087930f2e 0x31a059c3170165 0x26d6275809b014a)) (q (w 0x26de36f86e50ed5 0x6f40e183cf0331 0x26e636a83768333 0x17f427549bb8eba) (w 0x3fc00449bd8c0e 0x2706372856a937f 0xcf41bb49c38e9a 0x1d324e3c12d138b)))) (q (q (q (w 0x1bec2c549c98e4a 0x229a4e6c13d1397 0x274644d89cf9152 0x1c642fa873d0eba) (w 0x62407e81ba93a7 0x4cc09c800893ab 0x162436f858e93af 0x27662ff84b30b13)) (q (w 0x4544edc49d0ad9 0x277e077835893bb 0x5f24f0c7771391 0x8540be49e3842e) (w 0x22a444449e58762 0x1dec3a849e7914e 0x4342b549e98e4a 0x244c10d895493d7))) (q (q (w 0x223c3e349ed92de 0x227c40b47c78ffa 0x1c44378898a93df 0x20be44c882e93e3) (w 0x27a24f9c7250ea1 0x22a442649f5881e 0x220436c49f7914e 0x1bcc38948818f52)) (q (w 0x1e0431b49f98d22 0x27f63bb870c93f7 0x1fe23fec88f0ff9 0x11741c249ff9356) (w 0x280e34e87149403 0x281637e845d0711 0xd72503c69b0ca9 0x1fe23e3c1b10f8e))))) (q (q (q (q (w 0x214c4284a098f52 0x282e4f787fa90a3 0x1632506c84f0c45 0x12542b44a0f8972) (w 0x284e392874e9423 0x1bec30a84bb0b1d 0x285625d85888b1f 0x280a50bc4310eb9)) (q (w 0x22a440a4a19875a 0x28763bc89f29437 0x205250fc21f11cd 0x4344754a219356) (w 0x289637083689447 0xdd2197c32f0595 0x15c217dc2ff05f6 0x20141ba42ff892a))) (q (q (w 0x289e19e835a900b 0x11d2514c6e70e9d 0x1e943e44a2b9442 0x1f2608689328f4b) (w 0x138c3f7884b1065 0x1bd43884a2d8586 0x28c637b8710945f 0x404519c34b06d1)) (q (w 0x28de0808008946b 0x2251cc69d0e25 0x91c1b74a3b8976 0x28fe2128388947b) (w 0x1fc2520c40f0ea1 0x222a3f8c2c30f42 0x15aa521c7fb113e 0x1bf41c44a458aaa)))) (q (q (q (w 0x292613e8384948f 0x2732525c6d70c99 0x27dc4ce49cd8c2a 0x41c51149f78c46) (w 0x29362ec856a9447 0x171c527c5d709d5 0x24641cf892a94a3 0xeac1ca891a94a7)) (q (w 0x140426d4a5394a6 0xb6c1654a5589b2 0x296644f87fa94af 0x163252dc8531001) (w 0x3fc2b84a5d8976 0x2252fc4950bae 0x9dc1c24a61869e 0x115622a82ca94c7))) (q (q (w 0x11da50dca1b114d 0x1ddc3874a659416 0x1a843aa4a678de2 0x29ae447888c94d3) (w 0x29be3838a6d9032 0x1d72538c8a910c1 0x1bb41c54a738e3e 0x1bf41c54a758dbe)) (q (w 0x1fbe3f782c294ef 0x287253cc6f10e21 0x182431d4a7b8b96 0xa0415e4a7d842e) (w 0x63c2d64a7f8d2a 0x4dc004418f8abe 0x4140bf4a818282 0x16e40d84a83843e)))))) (q (q (q (q (q (w 0x2a1e381838a950b 0x4fc544c1350011 0x2a3651084729517 0xd64547c7fd1141) (w 0x3bc2dc83fd0e7a 0x2a4e44788a09523 0xd7c54aca8f0e79 0x2a6608a8a36952f)) (q (w 0x1bba54dc5b90e79 0x12e44b04a9d8b42 0x2a862eb82fe953f 0x125426e85030ae1) (w 0x155c2ac84eb1342 0x16843ba878c9547 0x1254275859d0b8a 0x2a8e551856d0ad6))) (q (q (w 0x42c552c0fb0011 0x5da551caa3154f 0x1dc0be4aa980ee 0x27464e8873a9557) (w 0x10bc4c98a2106e5 0xdd44d5889a86e7 0x2ab638c84310e7a 0x2346468839711a5)) (q (w 0x23441d183af1255 0x24ae218837491a3 0xdd2557c0f70011 0x2272558c431151a) (w 0x2ace23989ef93de 0x206255ac10302fd 0x15aa55bc7e1111e 0x2a8a3a2c6ef0e8a)))) (q (q (q (w 0x19b4335804f096a 0xe8c1db828b061e 0x1c4c027861d076a 0x237c33586f30e1a) (w 0x196254fca9f0b26 0x155c2754aa38936 0x2aee39786ee9573 0xd5a55ec1110011)) (q (w 0xff42dc8a95952a 0x2b060fc88cc957f 0x20be271882f10ed 0x1c943b54ac38d7e) (w 0x20264478808958b 0x1d741ba8ac7915a 0x1fac44387969593 0xb9c35b4acb8002))) (q (q (w 0xafa566c6550cb2 0x2b3e35b82e105ce 0x1f82568c4170595 0x101c56847e1911e) (w 0x1e8c44e873c880f 0x2b4e2538acc95a3 0x192a56ac33d06ad 0xd1c1b54ad78da2)) (q (w 0x2b6e355865495b3 0xb2a56ec33d06e9 0x1932204c4090836 0xf54231441b8476) (w 0x1e7a231c1e103b6 0xd2c073479f8f42 0x114c17182ca8f43 0xd1c4cb836b06d2))))) (q (q (q (q (w 0x20fe429883e95bf 0xa7a519c0fd1465 0xd341654ae18476 0x2b962188adc95c7) (w 0x1cf2573c7270ddd 0x110c5644ae98e32 0x1cf2575c7190bda 0x282c2394aed9566)) (q (w 0xb2a578c35915df 0x27bc39d4af38e5a 0x2bde379870c95eb 0x1e9c3df466b8cd6) (w 0x1e643cb80008f7f 0x1e663d488048f2f 0x1ce23d4c18b03b9 0x2b8c1c4480589f2))) (q (q (w 0xd1c1b34af9850a 0x1f963d387e495f7 0xb2a407c7a7101d 0x1e9c4014afd84f6) (w 0x200e56582c28f4f 0x2b62565c25515f5 0x1fac1614ad9872e 0x20c641884e28fd7)) (q (w 0xb2a57fc4010595 0x25f2202c415080a 0x2622580c97b0eee 0x2c164c58b038eee) (w 0x1cac307818d0b59 0x2c2642c87de960f 0x24aa585c2e306d1 0xd4a515c4311456)))) (q (q (q (w 0x1b5450b40e581ca 0x2c3e1cb8afa961b 0x195a588c397132d 0x4741bd4b138d5a) (w 0x8240fe88ee962b 0x2c6636a875c962f 0x1e4e3ca87930001 0x1f8a3cac4431629)) (q (w 0x10bc1bd47e390fe 0x2c76392876c9637 0xde258fc5e51315 0x129c32c4b21867a) (w 0x2c961cb87129647 0x2c9e38c843115d9 0x2b72594c45d0ee9 0x6240df4b2b951a))) (q (q (w 0x2cbe36a873c965b 0x1fec44e8b3186b2 0x225c3e047a38f46 0x1fee1f88b2a8f83) (w 0x22763de8a5b06b1 0x296e2ac834f0ddd 0x3fc595c18901cd 0x228c4008b309667)) (q (w 0x2cd61d187129663 0x1f7259bc3ef11f1 0x6340df4b399152 0x2cf606c81da9677) (w 0xd5a59fc42f15b9 0x20ec29f4aef95de 0xedc3894b419096 0x2d162aa858a9687))))))) (q (q (q (q (q (q (w 0xf6e1ed83d90ddd 0xedc5a3c07b02fd 0x2d2e19284769693 0x1c4a5a6c3fd11dd) (w 0xebc4994b4f875e 0x2bfe2058afe96a3 0x108a5a9c2e30841 0xd6220fc41f058e)) (q (w 0x28841bd442393fe 0xe5c3874b5588ea 0x2d66285865696af 0x11da5adc4910ae1) (w 0x7426e4b5d87e2 0x2d862aa856c96bf 0x2d8e1fb81fb08ed 0x25b25b2c8a910ad))) (q (q (w 0x2a7c335898b0efa 0x17d421b875c8cd7 0xe8c09d838896cf 0xd6c36b864a96d3) (w 0x1d3c329836696d7 0x1c5438886db0dc2 0x2dbe05881de96db 0x60e0c181851459)) (q (w 0x22b20c2cb65114d 0x190433a4b65911e 0x5525b8c6f30d16 0x70a002c0050006) (w 0x1b141654b73811e 0x2dde3c48a2e96eb 0x161a5bcca9310b5 0x17e42c34b7b8bfe)))) (q (q (q (w 0x15742c64b7d8ab6 0x225bfc7030292 0x18043b74b818292 0x1dba5c1c703089a) (w 0x13c1c54b858c12 0x14bc3674b87809a 0x1aec35e8a2c9713 0x2e3632086709717)) (q (w 0x5f25c7c30f051d 0x2e1c5c74b918082 0x50c2c6838b0712 0x5fc00e836a971f) (w 0x17d44ce4b938212 0x2e5e2a3863c972b 0x223c42d4b998b9e 0x1cfc5bc864a90b7))) (q (q (w 0x229a11bc6a5046e 0x1a843a7473f9412 0x28265b28864914f 0x18ea433c87f10cd) (w 0xffc11b4b658c06 0x218659c8860846f 0x60a55ac0711569 0x21fc42e409d813a)) (q (w 0x5f400d817890bb 0x1bcc34587129673 0xda41e68b529737 0x29c18c4b5386d6) (w 0x2e7e1428386973b 0x1cf4446ca931119 0x2e860c583dc9527 0x2e8e37e844d070d))))) (q (q (q (q (w 0x2e0a5d2c4910c99 0x12c1454b838f02 0x295a5d3c30f0706 0x10c33a4a578612) (w 0x2eae086856c9753 0x141431e4bad8aaa 0x1e7e3cf8000975f 0x6bc0d880830305)) (q (w 0x17e42c4408383d2 0x2ece34189769763 0x24425dac2890715 0x7825dbc943025a) (w 0xf342334bb9814e 0x2eee21b89d288cf 0x108222ac45b08a9 0x9641b54bbd8592))) (q (q (w 0x2f0633d84dc977f 0x116c3b68313070d 0xe2a5e1c6fd0e4a 0x2f161a38997061e) (w 0x2e7a5e3c63f0ccd 0x1c044cb4b9f8e02 0x265c5e284669793 0x2f2e25e84da88cf)) (q (w 0x230a585cb0b06d5 0x207c40e4bcd864a 0x2f3e22a8996903b 0xcca5e8c63f0cd1) (w 0x2b7c2334bd385b6 0x119e1a38369178a 0x14da5e7c6fd179d 0x2f0c2034bd58152)))) (q (q (q (w 0x126c12e4bc3868e 0x2f661b5856d17af 0x30a5edc7891461 0x55a5eec041008e) (w 0xe1a0abc15b000e 0x223c432415b8096 0x223e2e5856a90cb 0x100e20884030595)) (q (w 0x15b25efc6e70ed9 0x207c3e84be1803e 0x27464e8899a8fa3 0x1d6a5f1c6510e99) (w 0x1c645b34be58e32 0x251c1fb88ec97cf 0xd1c09d8a0497d3 0xb2c22b876e97d7))) (q (q (w 0x1b6c3b94bed95e6 0xd2c0ae47718ee2 0x17d44cd415d868e 0x84172825c8ee7) (w 0x2ce29a80b297df 0x1c32588c6f71621 0xf640724bf18dea 0xf6637b8b5681cb)) (q (w 0x2faa5abc6f50e25 0x5342c74beb872a 0x2a0e1d38a828b1f 0x2da253fc06914fd) (w 0xea45ed4b698dee 0x2be63808af897b7 0x256fcbc515bd 0x1e6c000479d8f3a)))))) (q (q (q (q (q (w 0x3563d880d48003 0xb0a3cdc7e70585 0x1fb416147b18fd2 0xc163f983048587) (w 0xf2a3f3c8110795 0x20b427143cb9026 0x1fb641984e28fd3 0x13fa271c83509c5)) (q (w 0x220c36c44ff906e 0x1b6644286d88fe7 0x1f9a3e6c8a90f99 0x227c27f47e79152) (w 0x1fce44f87f289ff 0x1ef2182c87f0609 0x214c3e747bd90a6 0x35642980d48f9f))) (q (q (w 0xf2a3e5c81f0f95 0x225c43a43cb903e 0x1e6e44b879a9023 0x1f523f4c8970fd1) (w 0x22643d847d59132 0x1f6644387d88f63 0x20a2409c8871045 0x221c422481f910e)) (q (w 0x20a643d886c9047 0xb0a000c87b0001 0x212c41242c390f6 0x20ae425882a904b) (w 0x1e72416c84b1075 0x212c3f6479d9096 0x20ce57c83848fdb 0x26d241ac703171d)))) (q (q (q (w 0x8ec5b548378006 0x211653784769077 0xd5a327c23b0c9d 0x22425c23b1496) (w 0x15c4429c559093a 0x23f2436c5cb0ad6 0x200a43ac3ef07e2 0xd6411c8341067e)) (q (w 0x7412e487b86be 0x212a43fc36b1616 0x192a425ca5910b2 0x4b41bb488390b2) (w 0x1c0433a4885885e 0xdda44bc27f110f 0x110c5ca88b1101e 0x13aa44cc12d067a))) (q (q (w 0x22a62fd889f8c0a 0x1ad44dac2e90ea1 0x15c428586e51497 0x2be62e589c30ad6) (w 0xda25b5c443138d 0x1b9c3968b0b0842 0x1c1c52183588843 0xd2c1b54a43867a)) (q (w 0x2fce22a8a46971f 0x11ca5fac4910ad9 0xfbc4224a6d94da 0x29b6536870697ef) (w 0x13e45164bf9886e 0x2fee325864d05a2 0x250c5fec33d1109 0x29be537899297ff))))) (q (q (q (q (w 0xdaa600c13f0011 0x30161a38c03849a 0x23aa603c67d12fd 0x22475c3f107ee) (w 0x1d32604ca7504fa 0x15640044a4b9496 0x292a606c9eb1817 0x1c94607c5690a16)) (q (w 0x73a608c5cb1392 0x73c04f81cb013a 0xcf421189c6813b 0x304e1f78992813f) (w 0xd9a532ca6506ad 0x1b4439c4c15804a 0x305e42c89af0c96 0x143c60cc2e70d69))) (q (q (w 0x1d3c3a883671837 0x1dba3a7c6db0dc2 0x46c3cb4c1d8e4a 0x29ce2f08a72983f) (w 0x2f1a610c6e50b19 0xd245d04c2384d6 0x309638b87509743 0xd2c2ae814701cd)) (q (w 0x1ed2613c0fd0312 0xd141bb4c298002 0x182c275411b8236 0x30b616d825c9857) (w 0x1764617c1130ad5 0x30ce30a85869863 0x19a261ac1150011 0x30e631f8c3784d6)))) (q (q (q (w 0x30ee22185ed0ebd 0x1d4261ec4b709a9 0x12cc4d34c3f8a1e 0x31062ea8a10934f) (w 0x13aa621c1150ad5 0x311e3098c458c1a 0xde2624c6d506e9 0x23c0614c4b84d2)) (q (w 0xe441c44c4d8146 0x10f621e875c989f 0xdda090c121183d 0x53450a4c1f823a) (w 0x30ec2918182942b 0x1f3c45681cf0396 0x17b4221880d1012 0x1d744e787b68307))) (q (q (w 0xddc14c86d502ca 0x15ac07481830f2a 0x110c08e85af0b6e 0x273c4dd41838bda) (w 0x202642a884d101e 0x16220a6c14d14b9 0x1c7439e48558c26 0x2e021f5c3eb14bb)) (q (w 0xbdc3ad4b8182a2 0xbdc3af4c5185e6 0x1dec5094c5385e6 0xdb41a383be98ab) (w 0x31246284c5786de 0x1fd2624c2f305e2 0xca619487f58f36 0x314637f84b90b0d)))))))) (q (q (q (q (q (q (q (w 0x13aa354c2d10d51 0x1e7c4134c598966 0x316e00a88278926 0x31761a3839106d1) (w 0x2e7262fcc3111fd 0x1c0c5a24b9d88b2 0x1c0c0a78b4498c3 0x319636b866898c7)) (q (w 0x1d02633c2f306e9 0xf9452e4c69859e 0x2d065a087ee94bb 0x19a2635c6ff1689) (w 0xbc45e3403b8076 0x21744484bc785ee 0xee01c803a98db 0x124a637c6151229))) (q (q (w 0x13cc3544c7189de 0x31be637899098e7 0x73263ac63f0c91 0x137c29f4c77830e) (w 0x13d404444df89c2 0x13d63f8887289c3 0x1c843ae46a98d52 0x12e43374c798856)) (q (w 0x3a42d78a4498f7 0x31fe215847298fb 0x313a640c555185d 0x13c2c44c4f868e) (w 0x321601480089907 0x321e1f2842908e5 0xa8217ac2f518ed 0xb446344c778026)))) (q (q (q (w 0x322630a8c6298d3 0x1eee3dd87e30545 0x16345a2852d09d5 0x323650a80089917) (w 0x13aa647c11d06f1 0x14242ee4c91934e 0x51c0044c938ada 0x325e03184d4992b)) (q (w 0x31fa64cc87d0d7d 0xc843f74c7f87ca 0x2adc1514c9b863a 0x2c2c5ec4ab788ea) (w 0x2f664ee834b0202 0x1c0c25d81510b19 0x327e63c8a2c993b 0x1d7a650c81908e5))) (q (q (w 0x1d4a651c4751436 0xc840c14ca58e52 0x2c341bb4183863a 0x2054586c9ab139e) (w 0x21841514ca788ea 0x32a61358c2310c3 0x9ac3268b090541 0x273c3ae4b098c7e)) (q (w 0x1ce45bc86489957 0xdda5bcc6a309de 0x147c3344cad8876 0x9ac31f867f1846) (w 0x32be24a856c8a3f 0x1622628c55518a1 0x26b2658c1190952 0x261a659c795158e))))) (q (q (q (q (w 0x2acc5744cb58b2e 0x11d414c87949567 0x21a214cc81d101e 0xfdc5764cb7901e) (w 0x2bd42394aed8b72 0x17a42f087ec95eb 0x32ee3cc87dc9973 0x1d7a65ec8b10ebd)) (q (w 0x21843344cbf8d72 0x218633f863f04d6 0x2034660c7bd02c9 0x284e3bb8a129987) (w 0x33161b68bef0375 0x1a8c352851d1681 0x73c39c86230686 0x1f444d7885106ee))) (q (q (w 0x22c445588af101e 0x1c64659899d04ca 0x1476221811d0bda 0x291424a85c709d5) (w 0x23e42aa81130ada 0x1e3239cc555134e 0x155430e873918be 0x1e3461888f88e73)) (q (w 0x18742aa87390eae 0x20544d583768e73 0x2bb423986d5115f 0x16e428e4b4187ee) (w 0x72c0d081648a3b 0x110c08e87d10532 0x327c27786488343 0x30ec50b851b0da2)))) (q (q (q (w 0x31cc0d0885f1162 0x1fc4416887309be 0x14742f683e31936 0x1afc33f8321063a) (w 0x2d0458142998a36 0x31443b2867689bf 0x10bc26f451d8972 0x254c416c11d09bf)) (q (w 0x30ea439c3971286 0x22c4311887d0532 0x68418e81830fe2 0x264c23a83e307e6) (w 0x2c3440a87b7109a 0x4744bb898b0bda 0x17b45864183885e 0x15540c141a1885e))) (q (q (w 0xe5c439894312a6 0xa6665a87391222 0x3254426c55513b9 0x21ce30a858f168a) (w 0x161a4f7c9ef08ed 0x316262fc4b30c26 0x2d142c685a9092a 0x4040a380e70ada)) (q (w 0x22639c5550696 0x2134639cc73029a 0x18c26d4c9b8aaa 0x326e37a8c9a993f) (w 0x2214cc299196a 0x10c45864cc7909a 0x19bc189828a961b 0xfc03e4cc98cea)))))) (q (q (q (q (q (w 0x33361cb89429997 0x29542a74ccf996a 0x21844874cd189b6 0x16c192882d121a) (w 0x20b64a984b90952 0x20b42c68ccb19a1 0x18740af89a70e72 0x155405b86f50526)) (q (w 0x149c26d482d909a 0x1d12665c58719a2 0x241a581010c86 0x213403e8ccb0972) (w 0xfc66547458aaa 0x1e343a284bb0b1a 0x18740af8555105a 0x2dc38586f50526))) (q (q (w 0x136c00f84d28e8b 0x332e1358cb2905b 0xa6465a8745199d 0x1d162188ca68533) (w 0xa62653c32512a5 0x2214cccb51936 0x28dc2b64ccf96fe 0x32746678a378992)) (q (w 0x1c4c4a1884d0aaa 0x334e65a86f50532 0x327466acbd90011 0xa4c4a1884d0aaa) (w 0x33560a68cd499af 0x2d5226fc4df1221 0x325c0044cd984d6 0x2f642a48495192f)))) (q (q (q (w 0x46426f88bb09d6 0xa4c2c3858d0c16 0x15544d3884d0dea 0x28de25d8a3699b7) (w 0x1bd4389873919b6 0x336e64d884d0aaa 0x254c0c1c1831221 0x4042b64cdd8aaa)) (q (w 0x336c66e873899bf 0x137c4a94cdb9936 0x28dc37a858d0232 0x326c42685550e72) (w 0x1ce61358ab689bf 0x1d1448b8985085e 0x16342ef811912a6 0x329c26f8a370b0e))) (q (q (w 0x334c64d8cdb00b6 0x1a4433d8555109a 0x32d437a82990e26 0x137e60a83688533) (w 0x21dc0e583c70f61 0xc842c386c10bbe 0x11d423984a9063a 0x205428f8c230cd2)) (q (w 0x20344d588670f9e 0x9ac31f837b1016 0x24444bf811d085e 0x1a4433d86f512ee) (w 0x28da1e3c5550eae 0x254a43bc84d0aaa 0x250c37a8873078e 0x1bd43868711072e))))) (q (q (q (q (w 0x21ce18a86cc878f 0x135251bcc3f1425 0xa641e34ab7807e 0x332c48843c7996a) (w 0x30564c5897f1312 0xf1c34889431936 0xa643868711072e 0x229a61fccb50dea)) (q (w 0x333438848a787be 0x332e65a86f50532 0x1d141928c730305 0x161c2c685df0232) (w 0x15544c588f910ee 0x254c2aa8c31109a 0x1c341e38c3f1996 0x60e65a86f50532))) (q (q (w 0x2214cc5a10e61 0xea466b43c78aba 0x3052398ccb50306 0x21342aa829319aa) (w 0x305638c875890ef 0x1c443bf878510ed 0x1bd41d487130d22 0x60e65a81830e62)) (q (w 0x60c0f98c9b1221 0x2440e14183996a 0x44c202836883e7 0x17b421b8ca28e63) (w 0x30fe08e890890ef 0x1c4c08986df0ad5 0x328e29486ce98e7 0x11d20c1c18312c1)))) (q (q (q (w 0x9bc1ba4ccb978e 0x9c41bc4ccd885a 0x1fac3ce812119a7 0x146433241218fde) (w 0x6406445198a36 0x9dc1c340198196 0x335630585868193 0x2c6a121c2d50485)) (q (w 0x19ac3384b1b823a 0x19ae37887570cde 0x13aa66bc3f10e75 0x33762e48cdb8b7e) (w 0x188a670c12f04e9 0x150431d4ce38a7a 0x1c42673c60719cb 0xb242344ce98f06))) (q (q (w 0x1df453c446588ca 0x33ae29684c488d3 0x5fa676c0670011 0x1d72677c0710212) (w 0x1bdc6744cf18bbe 0x33d62e5857099e7 0x2ed267bc6511495 0x1045d44bb58e02)) (q (w 0x29e63bf8a789753 0x5ea4d8c9b10c45 0x192267cc38b0082 0x50c2c54cfb8d42) (w 0xa0e141838499fb 0x266c38c8ad11155 0x2c72568c5b907fa 0x1ac0bf477b8ef6))))))) (q (q (q (q (q (q (w 0x34063c2871099ff 0x5f2681c6970e25 0x17c1098d058272 0x14c08c817a9a0f) (w 0x5e401f817e9a13 0x2f5e24e8bd69a17 0xdac686cb0b04b9 0x1c3e379870e9a1f)) (q (w 0x2a7e3378a9f0ce1 0x19525b4c45916d1 0x30a688c68b0c82 0x22689c0a7060e) (w 0x163268ac1450296 0x2f5c2b84d178aaa 0x34661448b7097af 0xd1c37b815b1621))) (q (q (w 0x346e025828e82b7 0x1bcc3458641153d 0x347e25c84d29a3b 0x1dba690c5550ad1) (w 0x126c2b44d238efe 0x349e183828e9a4b 0x72a694c5cb0ea9 0x105456541a5834a)) (q (w 0x34ae0878bbe9597 0xe2a696c1511a2d 0x6f2697c2630296 0x22220e8c1d103ae) (w 0x190437741d79356 0x34ce24e85689a63 0xdbc1b4834b1909 0x168c2d486369a6b)))) (q (q (q (w 0x34e624e85709a6f 0x31b43244d3b8222 0x12d43374c6d8e0e 0x273269ec6f90d86) (w 0x150431a4d3f8aaa 0x1bfc63d4d418bfe 0x5e403d83ba98f7 0x18143b84d4382ee)) (q (w 0x34d43768baa9a8b 0x1bfc2c64d4786d2 0x352e44587069a93 0x352a6a6c49b0ad9) (w 0xb9c12d4d4f90b2 0xec403d817a9aa3 0x283e37f8a0e9aa7 0x1932209c4130ea1))) (q (q (w 0x18243b84d4f9a9e 0x355e25c84d89aab 0x2a8a6acc5d90ea5 0x172c6994d5b8c82) (w 0xedc51c4d5d8aaa 0x35863d3885e9abf 0x16326b1c4d10ad9 0x1bd42c54d658966)) (q (w 0x35a61098aa89acf 0x307a6b5c3a906d1 0x1a4457b4c1f867a 0x324e649856a9adb) (w 0x11d2457c8af08e5 0x1c6450b4d6f864a 0x35c63458af6942f 0x18ea6b9c443183d))))) (q (q (q (q (w 0x1342c54d758432 0x142c35a4d778b0e 0x10bc0fc84749af3 0x1bd42aa8d769af7) (w 0x149c2ad84ea9afb 0x136c52a858d0b12 0x19d4020804b0dea 0x3606025858c9aff)) (q (w 0x1c326c1c2110c6d 0x270c67a86df0ca2 0x1dac439876e9b0b 0x361e2f28a1690e7) (w 0xd626c4c33d06b1 0xa340284d8b81d2 0x363e1f783589b1b 0x15546204d91867a))) (q (q (w 0x36560838a4c9b27 0x12240bd4d978aaa 0x12ec52a4d9982ee 0x367637287509b37) (w 0x13626cfc6131429 0x2ebc3aa4da1897a 0x1e1c1158636975f 0x36960fd84729b47)) (q (w 0x18d26d3c6031429 0x7c42394da98a8e 0x34926d6c42f1b57 0x126c2b84daf8aaa) (w 0x1c1a6d9c10d1b63 0x39a6daca711112 0x4dc07c834b0aba 0x36e62ac856a9b6f)))) (q (q (q (w 0x5fa6ddc555141d 0x36f603d810d0756 0x35326dfc2eb0d6d 0x181c31a4dc18ab2) (w 0x371621884709b87 0x371e2fd872b0b59 0x1ec26d4dc98aae 0x3736280863c9b97)) (q (w 0x15a46e7c6e50e99 0x186a6e8c5010a0a 0x2440e04dd3842e 0xcf421883768383) (w 0x35d63048d749bab 0x32f26ebc6930e25 0x15745074cbd901e 0x1bd46bf8cc89bb3))) (q (q (w 0x19046bfc6910972 0x377603d887e9bb7 0x134a6efc0910199 0x12d426d4de18936) (w 0x379610184729bc7 0x1624033852709a9 0x19c0bb4de78282 0x37ae2aa89a69bd3)) (q (w 0xe3a6f6c10d1489 0x156c2c54def884a 0x19646a886549be3 0x3ec6e04d518dd2) (w 0x37d6033817c9be7 0x4fc67c4df7827e 0x37e6381838e99f3 0x2fe26fdc7770e21)))))) (q (q (q (q (q (w 0x172c2b44dfd87de 0x172c3bc89c89bff 0x380e13f838a9c03 0x2cd2702c10d06d5) (w 0x1a5c59a4e078dee 0x1ec0be4b358dee 0x37766ee817a9c13 0x2ca2705c2e504b5)) (q (w 0x11741c74b298dfa 0xfc42394e0d8dfa 0x384603684d49c1f 0xf1a22bc4571741) (w 0x1bfc2c4858b0986 0x174404881bc878f 0x2ab430f8ac89743 0x187e21887191562))) (q (q (w 0xd9a709c30d0d9d 0xcba70ac24f0692 0x1c041c3432b8656 0x385e014825a865f) (w 0x199433482fd04e5 0x2f562a18bd49c33 0x386e10581f9116d 0x3292560c2091581)) (q (w 0x1e82204c2cb0812 0x2cf2652c5590202 0xf540cb4b3d81ae 0xf562a384ea832f) (w 0xf341654e1d8a82 0x387e3a8874d05d2 0x388607785d911f1 0x335637d855b19a9)))) (q (q (q (w 0x2a6a0cbc19703b5 0x1cf254dc71907fa 0x17245084e2387f6 0x1d02712c6e91423) (w 0x14d43664e2785aa 0x389c1ab4e29862e 0x389e4d78a5907f6 0x300a064c44b0191)) (q (w 0x7ac5364c03822a 0x7ac2394e2b87ee 0x2e361428b8c9c5b 0x3532717c6011689) (w 0x1bb41b54e318aaa 0x38d612a8b129c67 0x1d4a71bc6e91545 0x28ba71cc6a107be))) (q (q (w 0x2b1c3ad4e3b875e 0x38fe372858a9c7b 0x390638986e11c09 0x390e115810d168d) (w 0x38525ecc55917b1 0x2d1a70ac3a50802 0x12f433a4b478762 0x141426e4e458502)) (q (w 0x392628286549c8f 0x392e37b83a10e25 0x1ad2534c3df14d1 0x33ca726c51305d6) (w 0x1b942b74cf38746 0x2d6e0748b5a9c9f 0x5da728ca591a95 0x149c31e4e5380f6))))) (q (q (q (q (w 0x2e363808b8c9cab 0x5fa5fac0e917e9 0x376272bc3b100de 0x15544ed4dd9826e) (w 0x2ebe2e78bae9cb3 0x56a6dfc5131b7d 0x15546b3415b872e 0x37ee3788dfa9acf)) (q (w 0x2f42602c3931809 0x1bcc54f4bd18cfa 0x37462818dd0953f 0x34c2691c6f11a45) (w 0x1c0c6964d318de6 0x2e861118ba09a5b 0x1082720c3af1c81 0x1c9451b44218e4a))) (q (q (w 0x30463bc8c10946f 0x2de2576c20315d9 0x7e443b44f189e2 0x147637f851c90ef) (w 0xce2584c67f1611 0x19da19bc337058a 0x308a19cc6730dba 0x1ddc51b46738cfe)) (q (w 0x249403c88c48cef 0x1c0c604858c946f 0x18fc20d4b7996fe 0x302672681c28837) (w 0xf0c067803b1005 0xa7c1ad835705e6 0x1f943d38add06f2 0x308e135833d101e)))) (q (q (q (w 0x308c14f82cf06ad 0x9ac19e87e50f4e 0xc0465d829e9847 0x19cc135867f178e) (w 0xec067879c9977 0xd6c3268379002a 0x1f7452c88591356 0x8ec31f833d0fbe)) (q (w 0xd6a726c26b0cfe 0xcf43d38c23001a 0x3c27c84929847 0x308c42f864d0c96) (w 0x1fbc4128e4d0542 0x32ec31f826b0cfe 0x1b6265dc23b067a 0x124a2a9c7230aa6))) (q (q (w 0x13e436cc8311026 0x1c8c2a988268e47 0x192c27c82d11976 0x147c611885f0c9a) (w 0x19a41508033053e 0xce31f826b0cfe 0x2b122a9c24106b5 0x142c3aa47238ef2)) (q (w 0x209e1cb8a308eab 0x1c52518c54d0c79 0x35843264e4d875e 0xf141ba4e5b86b6) (w 0x9f415d43c38786 0x2a642b543c580ca 0x49c1a283789cbb 0x33fe0848cfe9cbf))))))))) (q (q (q (q (q (q (q (q (w 0x398609b80f902f1 0x34360868d0d1c09 0x2772731c22b02fd 0xe9c732cc030dda) (w 0x26628880989ccf 0x39a62f685e712cd 0x39a448485e5122d 0x1d8c3b086ee9cd3)) (q (w 0x39ae36287748ec7 0x22736c279056d 0x121c50c4e6f8266 0x1b846af89869ce3) (w 0x357e1d3810d06d2 0xad40bf8e71130d 0x39c66af83a7021a 0xac624282b102fd))) (q (q (w 0xe9c158807b0579 0x131466842b1821a 0x4dc13d8c9309d2 0x9ee00482cb0ab2) (w 0x5fc0bd82270096 0x43473882b10552 0x1004207840b074e 0x39c67338d5f081a)) (q (w 0x1941958e6d0595 0xdac736c34b0012 0x357c20584011ce2 0x357e73383a7021a) (w 0xdac20584011cd9 0x399c1d3810d06de 0x103c200827a8817 0x2a0c15582471cce)))) (q (q (q (w 0x5ec025817f044e 0xe9c086840b0552 0x34d45d6815c84f7 0x854025827b06d2) (w 0x434154817f02f6 0x25820aec40b074e 0xaa64b6827b8b22 0x1940bd82ab8282)) (q (w 0xe9c1b4834b0012 0x10066af810d1cce 0xad40bd82ab1abd 0x102c0ae84010562) (w 0x9ea155c3a7021a 0x5ec1558009026e 0x57420082b1056a 0x399c4b68d5f0816))) (q (q (w 0x239a0aec3a7021a 0x22d2155c8b70402 0xaae15581ed03ee 0xac637c8b750cf1) (w 0xad619e83f10c3d 0x2e8a200ce550c6d 0x2dba205c39904fe 0xe4098461f88be)) (q (w 0x320a541c37706ea 0x10c2c44b6f8096 0x279c3834b75807e 0x2df25d1c99d13cf) (w 0xdea641c6ff0972 0x38426afc443025a 0x17bc3ac4e11893a 0x17cc516471f8e3e))))) (q (q (q (q (w 0x15142754e558bde 0x10dc6d54e678a96 0x39b624d8dfe9b57 0x392a738cb1906b1) (w 0x261c4bb8e738d32 0x9f415e4e759286 0x365c47b4e7780ca 0x39ee24e84d89cf3)) (q (w 0x17b458c81f915e1 0x1f6c13a4e7d886e 0x4a417e86610f3a 0x17b45868ae5019e) (w 0x29144ca4e7f9356 0xe7c52288d69d03 0x316426d4e839d02 0x235c2aa8c410b8a))) (q (q (w 0x24fc33e89409d0b 0x3a141cf89429d0f 0x3a0c2d786230a72 0x251a741c67b0c3a) (w 0x237a742c8e3073e 0x3a147418e8980f6 0x237425f8b7e9d07 0x171433e800909d6)) (q (w 0x15b42b588db093a 0x15546208c9d1a9a 0x2a2a742c8d311ae 0x1ec0bd84dd093a) (w 0x3a2e33d85391286 0x1ec0bd8d391515 0x3a2c31185af1d02 0x5ea69cc61d1d0a)))) (q (q (q (w 0x251c4b2807b0286 0x39fc7418d3911c6 0x1d7c4c387070b22 0xa4c07485ed1336) (w 0x206453588150026 0x39f4239881b10a2 0x258a69cc1f9086e 0x23ec2c98a4d0aaa)) (q (w 0x3a060778597131a 0x10dc2f6899b1a72 0xd5a69cce7d01d2 0x17b458c8d390ffa) (w 0x10dc0fc8ca1086e 0x32862ce86188ffb 0x15ac69cc58d0a5a 0x3a0e3818555168a))) (q (q (w 0x39fc48f891b0286 0x249446787070b22 0x3a430e81c50eae 0x25746ad895e924b) (w 0x257c0a18e8312bf 0x38c449f4d5b8c3a 0x356c7424e7f932a 0x356e30e8e7f0cf6)) (q (w 0x15546ad8d4d12f5 0x1a0414b8add12be 0x8cc38385910cf6 0x1d5c49289870476) (w 0x17b44cd875f038a 0x20544d580e9086e 0x3a04009881914d6 0x11cc40b8a5906ae)))))) (q (q (q (q (q (w 0x266c58c81f90ffa 0x39f407484370bda 0x15c424d895c852f 0x39cc47a47fd948a) (w 0x17643fe492591da 0x257e34e8e4a8ffb 0x2d5a3fec7fd1249 0x251c4b283a10d3a)) (q (w 0x8fc11a89230ffa 0x61c18187c50586 0x58460f81cb039e 0x10dc07580ef0b26) (w 0xb0e07481f90bda 0x16643448829108d 0x246c59a88ce8f8b 0x1ff63828e751242))) (q (q (w 0x34606780d10395 0x3d40c387c10f65 0x8fc11a87fc830f 0xc0c3ae87210f36) (w 0x10dc3af81f9039e 0x1c142cc47c18bda 0x20c429e80a08ffb 0x15fc01b87970f5e)) (q (w 0x188c3e088410ffa 0xc0c29181870346 0x1b4c0d081cb039e 0x7e4068883d0026) (w 0x29cc3e689ab0586 0x266c3ae87210ebe 0x386201bc4370bda 0x1afc11f82350d12)))) (q (q (q (w 0xa8a050c8790fd6 0x1f4c0d0c2450d0a 0x1a1c32441cb90d6 0xbf40e582458476) (w 0x28416086bd05ee 0x20c4279853d00ba 0x20843d5851b18e2 0x148c0e6405d90d6)) (q (w 0x188c2db81a31062 0x1e5c3ce87db00ba 0x2c6444285790256 0x1c843688a730ebe) (w 0x3443d980f50eba 0x4c21b85ed03f2 0xb0c38288410b32 0x266c539875d0e42))) (q (q (w 0x17621b85ed0ebe 0x1af417b82450341 0x1f1401d40a18582 0x1fac35f823f046a) (w 0x208c3ea88290142 0x13bc2cc8843108e 0x188c28d87e909e6 0xd40e681870346)) (q (w 0x1e4c09580390062 0x1b4401b805d1022 0x34453880130e0a 0x1f344d582c303f2) (w 0x1d74390875f14e6 0x214421b85ed1336 0x206440d88590fc2 0x7e42398815102e))))) (q (q (q (q (w 0x2bbc14b8e7d086e 0x10dc2f681f91632 0xd63498e4a8063 0x36ec25c83810671) (w 0x11ca01bc69113f2 0xc402ec8b1103a 0xbd2018c1f9086e 0x1e743cb87ef0f86)) (q (w 0x1fac3ec82728143 0x110471e8adc81a3 0x162a095c26f0d7a 0x61e2ae87030292) (w 0xd6a0d0c5090ea9 0x140c26a41cb8476 0x12546578d330036 0x9160398008839b))) (q (q (w 0x19c2139c6e70e99 0xa5e37586e10d2a 0x3182161c3951789 0x21242de42f58286) (w 0xb2420e43038fd2 0x130c33a44ef858a 0x1afa284c6ff0502 0x11543ba451b85ee)) (q (w 0x16de51089928b33 0x380a2dec42f06ee 0x42c2b846858e02 0x6c26a4687893a) (w 0x300a344c49d0ae2 0x48c1bb47558726 0x342c6a347ab867a 0x35c0bf47af821a)))) (q (q (q (w 0x9ac56e47c182fa 0x1f161358b148f87 0x1c1a3e6c5f11715 0x340a3eac7191526) (w 0x1a5c38a47db8dea 0x1fa613582a28fc3 0xd5c21d82d71975 0x26ac52c833d0f86)) (q (w 0x216432587dd14e2 0x19fc31f823b0fbe 0xe1c68d83888ffb 0x20660858e629023) (w 0x1ff414f482180e2 0x20a6085817e9047 0x19520aece4302b9 0x1dea41ec6571c2e))) (q (q (w 0x3ec0bc477b8df2 0x210e0258b909083 0x211e09b80fb02f5 0x179409681f90e89) (w 0x9c06c80088e8b 0xd1c1ca8d0c81b3 0x273c58c83749093 0x21ae44a8889101e)) (q (w 0x21e603d813b13c5 0x233e1cf813b0709 0xdea490c347070d 0xb5c325457d8afa) (w 0x1734640492585a6 0x2a4e50584709443 0x19fc135823b1045 0x9ac632892a9047))))))) (q (q (q (q (q (q (w 0x22245388895101e 0x1bf422e8b84962b 0x2e4601484d4970b 0x2c54435880f0af9) (w 0x15f61358431112a 0xa3c146804f1a59 0x307e0278d809807 0x1eaa630cdb517a1)) (q (w 0x1c6439d4a8d951a 0x31c619e8aee98cb 0x1fbc2128cb91591 0x122e1ef83e90916) (w 0x1ce2564c23b06ad 0x9412d47398862 0x193412186489a1b 0x192619f83568487))) (q (q (w 0x17a62f486bb0eb1 0x15641a781451665 0x9b42568bd09667 0x351e2a686349a37) (w 0x356e3f582690f2d 0x265a6c0c26b06f5 0x279c4cd4db58726 0x385e1048e0e9c07)) (q (w 0x9d613a87b10fad 0x38f621a842b0fdd 0x199a721c26306f5 0x4bc3cb4e638da2) (w 0xbe418086669ceb 0x39fe085817a9cfb 0x11c456e829506ad 0xa5640e880f0f4e)))) (q (q (q (w 0xa82541cc291505 0x308e11d863f1846 0x35ba614c34f1655 0x98415c4e818416) (w 0x11c188828e9d07 0x844706845d03c2 0x23fc70688e69d0b 0x18247424e8b91da)) (q (w 0x3a36352873a9d0b 0x2612152c05b0549 0x3a3e1c587010dfa 0x3a4611d83ef06bd) (w 0x242a746c3f51d19 0xa240044e9397d6 0x32fe65f83389d2b 0x29da749ce931279))) (q (q (w 0xa2433a4a77872a 0x111c22582ca9d2f 0x31da74dc3891d33 0xd1c53b4c77801a) (w 0x8d41f6835e9d3b 0x10f6390843c9d3f 0x8ec19e82351365 0x3a8605180509367)) (q (w 0x5e2751c6fd071d 0xfa43244ea58736 0x10a421987ea8c93 0xdd41e488809d4f) (w 0x3aa6023828e9103 0x382a755c72709d5 0x352705c65b0042 0x3a4c46c40d5824e))))) (q (q (q (q (w 0x1be436287229d27 0x3ab6356825a8e47 0x6ae0d581a708e5 0x25ca440c3431101) (w 0xe12749c9311d26 0x2fac47f4eaf8296 0x1fba758c8ed11ce 0x15042754eb3885a)) (q (w 0x1dae371876a9d6b 0x287a75bc78112d9 0x18fc3254a1f842a 0x2bc0cb81e09d73) (w 0xfc43a041978272 0x3af636a83569d77 0x3afe1f083ed0fdd 0x22d275ecebd0e79))) (q (q (w 0x18fc3264ec1840a 0x3b1671481e09d87 0x1d4c04780910d69 0x117c7354ec78386) (w 0x101451e4e6b8df2 0x22ca51ec45b08aa 0x9f453b4ec983ea 0x292609f8a4894ef)) (q (w 0x287e50f820d120d 0x3b2e22c84530595 0x2b613c80ad00a1 0x2213cc4070ea1) (w 0x232c766c0fd021e 0x29de1a38a769d9f 0x3b461f6823f06ad 0x225a769c34f0d09)))) (q (q (q (w 0x225e34a86850dd6 0xafa757c27d1d5d 0x93c70a869b0656 0x233e76588ce9c2b) (w 0x13aa76ac45914c5 0x146c2384ed78c0e 0x1ea4165451b8eb6 0x85c0bc47a99d96)) (q (w 0x2e243384ed98276 0xe1418a8b889db7 0x9fc44b8685052e 0x151c24c84d4852f) (w 0x2c2c74d8466912f 0x38a40ef4edd868e 0x27ce3bb89f29c53 0x2c4a387c6930e1d))) (q (q (w 0x2bcc22b4b138496 0x18462644578596 0x19409c89e280c3 0x24099890c93c7) (w 0x414202836e989b 0x18f46e98632820b 0x1d3427284e70a0a 0x1bcc6eb4dd39496)) (q (w 0x18619880609baf 0x13aa76fc7831405 0x348a770c5c30ba2 0x1b243ba445188a2) (w 0x1bc43be870c9dc7 0x25b4234898a9dcb 0x137429284c49dcf 0x88447c4ee989b2)))))) (q (q (q (q (q (w 0x94424f865c9dd7 0x2e1c0044eed8d36 0xaec18382909ddf 0x13d435342bf857e) (w 0x3bc622c838e89eb 0x360a779c5fb09d5 0xedc5014d838c12 0x3bde13888029deb)) (q (w 0x3be6198832d0595 0x692759c4271d65 0x29c401941a58352 0x26ce11c89b29df7) (w 0x217c42b87e51df5 0xcf431f823b0c96 0x22064d588809df7 0x1c943b685331839))) (q (q (w 0xd7c534883a9dfb 0x3bfe34b870c94d3 0x3ab632a8ead0cb1 0x3c0624f82590cb1) (w 0x248a781c04b0ce9 0xd341974f059766 0x3c2619582bc9e0f 0x20a3bdc6c50ef5)) (q (w 0xce2041c1b1010a 0x11243bd4085896a 0x2b6a0d8c4030822 0x19fc75c4449892e) (w 0x2b6e50d8b188ef7 0x3ae62188ab108e6 0x96a785c1fb11e5 0xb6c32b4f0d8006)))) (q (q (q (w 0x10ac5c542db907a 0x2872787c75d0eb2 0xe8c3884f118ba6 0x3c4e46f89430dee) (w 0x18ca58ec6cd1639 0xcca78ac5410c0e 0x3c5e06680c50616 0x3c661d1813b02f9)) (q (w 0x176e35585db0e99 0x244221ac43510f5 0x26cc1ab4f1b842e 0x18dc5cc89bc9367) (w 0x3c7e2828a4a9e3b 0x2c72790c2230195 0xf3420e4b1d9dfa 0x3bf678f874c883b))) (q (q (w 0x2e32778c2851de1 0x3b145944f1f8d8a 0x18da594c45d0276 0x8d41ab4ec59de6) (w 0x2b6e56d8af09e47 0x39c2778c7011de1 0x205440b89cf14b2 0x2a4c1ac4e7188e2)) (q (w 0x1d52792c33d0862 0xe7c5244755868e 0x287e0cd8a1e9493 0x106a1e2c39f0789) (w 0x185c30f441b8cfe 0x5761d3815c8c3f 0x351a73bc39f1ced 0xe7c43c4f278452))))) (q (q (q (q (w 0x3ca61db8e0890f3 0x1fa2354c2d10d51 0x1bf42cc47e98d02 0x3561a280d48b33) (w 0x115a1a2c3a51c29 0x1c0cb43a5880a 0x115e1c98a3c832f 0xca51ec67f1df5)) (q (w 0x7a404e40338476 0x142c67b8714813b 0x172c3a686df0ad2 0x38563c187110db6) (w 0x18206ac55101a9 0x13a40cb4061841e 0x15463c18d6c832f 0x1c8e60e87231c3d))) (q (q (w 0x19ba60ec21719cd 0x17046e94efb8a4a 0x27fc3e14dd38e4e 0x29c43f1803293ff) (w 0x1bdc1ce8ce89e57 0xdec2bc866899d3 0x1b3a796c80710c6 0x2b426d83390a56)) (q (w 0x2b625e828100a2 0x14ae7658bb90f51 0x2ee630b86c317a9 0x3b125eac18d03b9) (w 0x2b6c2394ec58802 0x80c10488ca95b7 0x185c22f8ee29e5f 0x1a2c361866a88bf)))) (q (q (q (w 0x84431c4ee38c82 0x3cce2a286389e63 0x13bc58e83cd08c1 0x1af465e8ccc88c3) (w 0x1bc44fe4cbd8862 0x3cd6340892293fb 0x226e1c5411b85 0x19f44c24f37897a)) (q (w 0x301c4bb4f3992fa 0x12c641584b09e77 0x8ec52c885914d1 0xfbc78888fa94d3) (w 0x1e0c3864f1187be 0x3cfe4c3896d1e7b 0x3cfa7a0c7271495 0x261c7a1c6910b26))) (q (q (w 0x1bcc7a14f458e02 0x3d0e46f8f45128a 0xb9c3a3802517ad 0x2a8c38686551d5a) (w 0x9467a4f458936 0x1a3424d8aa31d5a 0x151431a4ead8c82 0x17142ea84ea9e8f)) (q (w 0x3fc2ac8a4c9e93 0x3d361ce8d009e97 0x15c20d8c1b113d1 0x129c59189e9804a) (w 0x27b478e89129e9f 0x27b64aa896f0f0e 0x26d639289b51391 0x20ee499883b12ed)))))))) (q (q (q (q (q (q (q (w 0x6340ea8e670189 0x3c7605481e083ab 0x19327a8c54b0c79 0x1a34551464d8926) (w 0x45c2b54f538c82 0x1c9c2ab8a5b1a66 0x237c2ca8f429eab 0xc2618482ca9e87)) (q (w 0x2b6a79fc6931e7d 0x2b6e0f885f5086e 0x393a741c2c51d05 0x30240e187530046) (w 0x30262e582110222 0x34cc26e85571c39 0x3cf27abc49d00e6 0x1c3a7acc6f30d26))) (q (q (w 0x2c8a387c3b30f0a 0x9ca128c64104a2 0x9ce37386ed181e 0x756045821103a9) (w 0x2c8e1f383f90fdd 0x1be43bc86090e45 0x70435a47238e4a 0xcb416584090316)) (q (w 0x3fc596418b8662 0xa04196c0090383 0x8cc604818b056e 0x23ec1ac835b07be) (w 0x1a3c1de88c51226 0x263a0c5c5cb0d26 0x172c7ac89130e46 0xd7c16684768663)))) (q (q (q (w 0x12544de440987da 0x62c2a6863509ba 0x15442e58913118a 0x203c458875c8317) (w 0x7ec51b818a8d6b 0x255414981e5040a 0x844196418b92de 0xfbc18d88fb14fe)) (q (w 0x62c546847507be 0xdc41de833d1226 0x25bc34a85cb1eae 0x201c52c84310b26) (w 0x25546ea89ab102a 0x62e7a181230b2a 0x148c2bf84b11d7d 0x1d7c3698c53005e))) (q (q (w 0x17d40e7816508ea 0x22c40c581f115b6 0x1ef43e7883f102a 0x10c440689ab101e) (w 0x3d0c091865f1baa 0x2a32017c59512aa 0x3c440c5c42f03e2 0x25bc017898f0662)) (q (w 0x164c2ca8f4312aa 0xbc3798f3e805f 0x1d72017c5930b2a 0x27c45883df184a) (w 0x17d422187ab101e 0x172c0d889ed131e 0x11ac387896f0f0e 0x16547a18593005e))))) (q (q (q (q (w 0x3cf42c98930805f 0xbc49a86f30d26 0x27e44c3402f8b2a 0x16547a183710772) (w 0x16544c3402f805e 0x6c63c28d6c813f 0xbe46f802f013e 0x2b920e7cb9909d5)) (q (w 0x2be2198cdd519c2 0x24021dec5cb1b62 0x12842754475979a 0x1e0c6b88af88963) (w 0x15ac25e88528a47 0x15fe34884db09ba 0x1ba42ac8ba90011 0x15fc2b58571003e))) (q (q (w 0x19d22bfc6f30d22 0x1ba4263849d1d2a 0x2934385857f0ae2 0x23cc6b685d91e96) (w 0x1bcc29189f9127a 0x3bc04f80e90b26 0xa0400446d3805e 0xee424e84c70cea)) (q (w 0x1e142b8857f0dd2 0x1c2c2ec8f4b149a 0x148c4fc88f31ada 0x1b4c1b885930de6) (w 0x27c01780e901de 0x1de41de402f9266 0x148e0c784ea877b 0x8e011801f0189)))) (q (q (q (w 0xcc63f587d90661 0x3d2369c02f11bd 0x2b7207ac7930f66 0x39c2387c44104ca) (w 0xa5a21ace9f086a 0x2f344914723873e 0x7941148bf70f67 0xe7c09a8ed28f9f)) (q (w 0x20fe6f4886c8fb3 0x130433c853500a1 0x24c63c3895290a7 0x2b249ac0a30189) (w 0x36444a149bd8d2a 0x14a427549ed91f2 0x4bc62545018a02 0x212c5ad835e946f))) (q (q (w 0x2b6e3f88c98949b 0x1e72419ce991065 0x2c8e59180ed01e6 0x2b22549ca931591) (w 0x3ec2b54b2d867a 0x154e079855296b7 0xd061af834118b5 0x30262e285570ad1)) (q (w 0x219c0e580f30065 0x201c4058a590fc6 0x1bb41c34c0f867a 0xfbc4764c258dbe) (w 0x1aac2754c4b9272 0x1e9c63b81ca98a7 0x28f43bd885f0fca 0x9ac19e867f0476)))))) (q (q (q (q (q (w 0x217c4538ac890bf 0x176420948a7867a 0x292c28585708827 0x193a4e4c7251392) (w 0x35841af4a3d8922 0x196c686856e98b7 0x269608689a49933 0x212467a80291c09)) (q (w 0x21260868347072a 0x268a227c44f1a89 0x165446f49a38456 0x1c9477e89a319c3) (w 0x4344e44d0d8b96 0x3bcc6d14d918b96 0x37a670086ab0b96 0x13aa738c5571a49))) (q (q (w 0x8ac31e8dd31ba2 0x3aac5254dd18b96 0x39c62e58e709ba7 0x103c37186e51931) (w 0x1aac694874d0822 0x172c73884eb0962 0x39c611584009933 0x113a74acf151221)) (q (w 0x130433c444f8d92 0x3382260c6c7050e 0x3bf274fc5cb1ce2 0x1c942e589a31bd2) (w 0xa0419a82b69347 0x5c4277826108c2 0x5bc36f80090452 0x18f4083810b01f6)))) (q (q (q (w 0x287453e89c91822 0x172c3928efd136a 0x59c0b8841d148e 0x9cc4e4863d020e) (w 0x3bf44da8a1d1b22 0x18ca0b7c5cb0e4a 0x1b343b842738a82 0x1b3606b811688c3)) (q (w 0x37462e58e711ba1 0x1eaa6f4c5470c65 0xe7438844238846 0x1b946ff47ab8dee) (w 0x3b4e36d8f3c9d7f 0x36162e58d85111d 0x2f8e3938be31811 0x34a43a886511d7d))) (q (q (w 0x373c6ff46518b96 0x314e2e584b118a6 0x172c3a886511da5 0x10742778b1c8ca3) (w 0x172c50e89b5036e 0x1f941358c22936b 0x229e4ff88a6943b 0x15ac0bb855919d9)) (q (w 0x27fe34389d70d0e 0xcca611c1070bb2 0x1dc26e4d2985ba 0x130626084ea9b9f) (w 0x25b275fcf3512fd 0xd044254ed38b22 0x308a1a0c23b1592 0x308e47c8911041a))))) (q (q (q (q (w 0xfce1f9832108ed 0x1a1c779cd510ad1 0x1d6418086be9e23 0x1afe34684dc8603) (w 0x21ea78ac1070ae1 0xfbc5fb8409063a 0x2449980e9005a 0x126c3438db30ae2)) (q (w 0x69c521487b9be6 0x11143af41a98352 0x303409c817a97ef 0x24cc3e486870756) (w 0x36ce488815f1d12 0x1a1c606813f02f5 0x250c74489330f92 0x294e1498a5302be))) (q (q (w 0x41c606ca8b02f5 0x3a2447c839f0d0e 0x137279fc15f1286 0x57c744849b0d36) (w 0x49e0938e749e87 0x91273ac6e90891 0x1a6c551424580d2 0x126c79b84d89547)) (q (w 0x3d5e128807b1be6 0x12f4004855916b5 0x19ec03d868709b6 0x13ac73a8c4096b7) (w 0x3d0c60484d90a4a 0x15aa73ac49b00f6 0x8c27acc5590202 0x111c78348cf919e)))) (q (q (q (w 0x93c3694f079e12 0x2402127cf531eae 0x246648c88e91826 0x3752609ce9f1931) (w 0x26d431e4c998246 0x27246c88efd0dbe 0x172c39287791822 0x1dec27c8340936b)) (q (w 0x216411d841b07de 0x13e62ab8b068683 0x237c3c38d0d1ba1 0x352a4e4c57312a6) (w 0x25dc46f87c914d2 0x172c79a8af901d2 0x23e2583c9231da6 0x106c1a084911e2a))) (q (q (w 0x250c68d88491266 0x15f43d3885914e2 0x1c1c44a888b1112 0x3cd44bb88df1316) (w 0x13721a0c9c90b96 0x27fc48b48499c3a 0x2c1c3bc83409a1b 0xd062ca8ed31246)) (q (w 0x2c1e26e804309a5 0x24c64988c1312a5 0x3c5420087cf11f1 0x3cd446f87c909d6) (w 0x24c424d8c091b62 0x3494372874d0d56 0x304e1a08ed30b96 0x304a68dce9509d5))))))) (q (q (q (q (q (q (w 0x11b458c4c138b2a 0x177c43d8359086a 0x18d440e87a7139e 0xfbc3e788951112) (w 0x23e4383802d1c3a 0x262c3438f150012 0x156424d88df0f92 0x3cd46d880e91a4a)) (q (w 0x24c42e5849b1812 0x11b60a5838e886b 0x304c3bc85950869 0x25fc4918ed30682) (w 0x39c44d18dd08683 0x254c21ac5cb0f0e 0x1f3e46f8ed30ae6 0x2e6443dc4011ba5))) (q (q (w 0x1f3e2ca87ce9263 0x334a4d1c3ef1c59 0x3acc3f5879d024e 0x3a44f64127884e) (w 0x3a2461181770336 0x271c6ea8f1b0232 0x1c1c44a880f0f4e 0x2c324e3c43106e2)) (q (w 0x36cc2fac5f5025a 0x262c4e387071112 0x1f3c2358341136a 0x26d646f8ed30b96) (w 0x292400480fb1819 0x1ec3438943073e 0x3cfa4e3c5cb084a 0x225440e8a531346)))) (q (q (q (w 0x24424f6c5cb0e0e 0x271c4f6894310f2 0x1f3c1a089b511be 0x1f3e2ca8f3b1da6) (w 0x39d243cc2051185 0x237c1a087cf0d36 0x1de40b743418b2a 0x1b4c0af89c882df)) (q (w 0x24623e7ced30682 0x29f407481071076 0x1de43508efd15f2 0x1b4c2e587251c02) (w 0x3a478d8d0c8ef3 0x8ec19e8a27110a 0x203c494897d126e 0x20ee38388950f4e))) (q (q (w 0x5e40be80fb19d9 0x24cc6ea8f1b0232 0x1de441d85f50d0e 0x172c38283710776) (w 0x207444483410da6 0x216444a87a7101e 0x11ac76987071116 0x38e432747798f9e)) (q (w 0x33d437284911096 0x193e42c85cb111e 0xa24033813f10a5 0x13ac004891b1077) (w 0x2441d893e90a7 0x1254429864f09d6 0x1b7c37485590aae 0x172c343888f19ea))))) (q (q (q (q (w 0x1e9c74888f88c9f 0x248c4bb8707112a 0x1de432780e9020e 0x3b4c383888b0f9e) (w 0x193e49983410da6 0x275c41f80ad1549 0x25645b58907042e 0x24b4343807b0d2a)) (q (w 0x2b61a086d30b96 0x2b2391ca8b0e45 0x1c8c49c870703ae 0x15cc21a816f0d0e) (w 0x3b4c1a086d30b96 0x5bc76940ad8c9e 0x290c1f683308ef3 0x31e43af80e905fa))) (q (q (w 0x3c6c08c857702ee 0x22544078dd515ca 0x22242fa8431139e 0x4e44de43318e0e) (w 0x85c4ff80fb0012 0x262c2fa83311206 0x222403d86870ef2 0x1b4c2e5865f0e0e)) (q (w 0x193c1498ed30682 0x3912198c0ad08d6 0x15de37486df0d2a 0x1a1c3bc87231285) (w 0x193c056846b0662 0x3b4c2e583410da6 0x1d4c60c836c815b 0x21b426084068663)))) (q (q (q (w 0x1ba42ab84950662 0x33d436f86e50dda 0x172c1a0810d13d6 0x11b2056ced3015a) (w 0x2b4670446d8512 0xe4c3808920815b 0x15dc43644c184fe 0xd9415c45f5911e)) (q (w 0x15046088e1314fe 0x1a42bb84db0672 0x45400484bd0502 0x193e34a85f50202) (w 0xfbc57881ff1185 0x250c218833d11f2 0x15344a9898b0e46 0x2d6c499843502de))) (q (q (w 0x3c142fa80e9020e 0xd042b986d30d0e 0x5be76980ad0b96 0x5bc056864f1e09) (w 0x3d2056c3411da6 0x129c32d40cf819e 0x3ab4769416f84b2 0x2b41a0868d049e)) (q (w 0x387425e84d2886b 0x2f5c60481010012 0x10d412c8ed30b96 0x1a3432a824f0d5a) (w 0x2b43208f530936 0x2c8c56440ad8682 0x80c577424f8396 0x1fd4193434187de)))))) (q (q (q (q (q (w 0x80c10588b4886b 0x11dc5058ac88beb 0x246a327c20307de 0xcc2356c9290862) (w 0x1b943768d590a16 0x44c20c8c310ae2 0x1ac73743318bb2 0x341c553817f02f2)) (q (w 0x10ec3ae47238426 0x50c507443b8e42 0x1b9430085868ef3 0x31423e7c7031706) (w 0x1c473f47f58c02 0x20fe44687069077 0x284c33b86531831 0xf661ec8bc3161e))) (q (q (w 0x19ba429c5550b0d 0x17ac311486d8d22 0x22161328d5a8bd7 0x3d2446c71d15ba) (w 0x3d63cb88310b66 0x22143c9812906f5 0x68c35387e710de 0x223466b873d09f6)) (q (w 0x20544d580ed01e6 0x2bbc11a823b1346 0xcf4578833d03d6 0x268c40b89af03d6) (w 0x1f9c11a88849063 0x69c40a8aef1562 0x3b419e81a30356 0xf2c4d941a381e6)))) (q (q (q (w 0x674134880f0f4e 0x2ba45938aad114a 0x1c6419e80ed0346 0x67c3f38a2c833b) (w 0x335c2cd852109f6 0x229450b875b15d2 0x1e9c18e8321139e 0x2bc41ac8f250ff2)) (q (w 0x1df44c58719033a 0x23e44c4896d067a 0xedc4918b5110ea 0x1c2c772896c833b) (w 0x17f42df8634833f 0x6ae3038f468347 0x674218819f1315 0x20c20cec3a31286))) (q (q (w 0x248c48888f9085e 0x250c5828875076e 0x1e343ab83a316a2 0x6761da819d0c3a) (w 0xa2a044c4fd0111 0x67e338866f009e 0x3bf211ac6dd1599 0x155c2e087271a4a)) (q (w 0x13f61c086708797 0x1c2e2e083cb0c65 0x22da3f3c39914c5 0x22ea418c20503e2) (w 0x21be418890703de 0x1c2a446c04f071d 0x240e3c3888f8bf2 0xaf415b865304c1))))) (q (q (q (q (w 0x984034815484c3 0x298c1c38005069e 0x11e4242840304ee 0x29043a8874d0822) (w 0x59419d889c84c3 0x20cc1428119070e 0x34943218f54890b 0x121438585a50ca7)) (q (w 0x235c48f80ef00b6 0x290449788f1117a 0x8ac130822d03ca 0x10441ef89030436) (w 0x1e1c3a8840308f2 0x194a130c7270b82 0x290413086d30aae 0x8ac3c387270b82))) (q (q (w 0x1e1c6928a4a84c3 0x170427382610dbe 0x12043a842618e4e 0x1e1c39385c104c2) (w 0x17041e5863c84c3 0x1c9c20982610f0e 0x33a44c342618f0e 0x12cc2c343cb815a)) (q (w 0x327462c8cce8807 0x9842aa8d5d1b26 0x9ca130c3cb12c2 0xb9441e43cb8bfe) (w 0x17fc20142e58cae 0x10462ff8ce48807 0x1bfc2c386e90cf1 0x104444781ce8827)))) (q (q (q (w 0xf2a0e7c7870456 0x1e1c44784eb0b96 0x120636d8c208797 0x18621e5cd930795) (w 0x12162c4858d0b4a 0x19ba27cc5c709f1 0x169637986410d16 0x162a2e0c3fb1e45)) (q (w 0x1b6c372871719e2 0xd3c0a480e68ca7 0x288c1b4474d8aba 0x20ce1aa83df07ee) (w 0xc244eccab1029 0x1a2c32c490387de 0x246e1f880309233 0x552124c249056d))) (q (q (w 0x8145a5415581ae 0x108e19e84229243 0xaec1e2806f0011 0x1f663ec839f04fe) (w 0x11f40608107119d 0x39dc6fb817b0496 0x13c0268a49078a 0x3d5c7a184d91dd2)) (q (w 0x1ec1cf869b0936 0x11f60c1891e878b 0x207e257881f0fd5 0x233e38c89e70eb5) (w 0x36a2494c8eb15d1 0x2a3c54d45d18ba2 0x24be2e48b96925b 0x24de3c086010c75)))))))))) (q (q (q (q (q (q (w 0xcf43fc8f2b0ffd 0x26ce1d98a029347 0x3ac40149b58f12 0x17342b8480381e2) (w 0x271e10d8b64937b 0x14aa4e4c5bf0c6d 0x1ddc5f8452b829e 0xcf41f888ae93cf)) (q (w 0x19bc18986ce93db 0x1dfc5174a038cea 0x284e3488cc89417 0x2b32520c08f0375) (w 0x17342b44a498d2e 0x284e3798a1294a7 0x2b32531c7890e21 0xf5c40846998d32))) (q (q (w 0x85c0cb4a7d8592 0x17fc6bb4a7f8c0e 0x2d6e2fc8d76955b 0x2b324fdc22b13f5) (w 0x135a5b2c4d31c92 0xb9c282825b003a 0x15b226bcacd0caa 0x4fc53b4b6b8216)) (q (w 0x2e5e086836894ef 0x18fc73e8bc708dd 0x22245388895103a 0x18fc73e8cca9733) (w 0x2f1e3be8d829787 0x1d025ebc0631269 0x2b22606c817135e 0x2cbe52c89af165e)))) (q (q (q (w 0x3af25a5c20b1695 0x2be2608ca59135e 0x33dc3864af99b0a 0x270c36f86e50a16) (w 0x97a4e1c56b0ae2 0x304e2b88db10052 0x97c34b849b1de5 0x2c82609cc13004a)) (q (w 0xa44f44b2184d6 0x353424d8d5093d3 0x30863068df09833 0x3aca63cc3f115dd) (w 0x942b64cab8646 0x3a6a014c5550052 0x14b42584ae395c6 0x15541e3858d0b3a))) (q (q (w 0x14cc2c34ccb8dfe 0x1622667c6ff0cde 0x3322674c52f0a66 0x12fc5bd4ced9e06) (w 0x33744f44b7b8dfe 0x33d631f8d4e99e3 0x6ea67bc63f1cb5 0xd7a0ddc0d701be)) (q (w 0x337a686c0ef07fa 0x7fc23b4cdf8ab2 0x8ec67b4d4f87ee 0x35462fc8df099ef) (w 0x12c248cc6411231 0x12745b54d598c1a 0x356e08388fe96d7 0x19626aec5c70ad5))))) (q (q (q (q (w 0x126c34b8d4d0dd2 0x26f608389bc9b07 0x2b3a6c8c5cd0c69 0x127c77684dd0a8e) (w 0x1c435f84c4959f 0x3bc57846bf8006 0x1d6a6d4c33d03f6 0x273c07a8a170a42)) (q (w 0x205400980ed0072 0x31e457888af0b76 0xcf45588b2708e6 0xfdc2188da90e32) (w 0x36ce70a898881eb 0x5fc2b5801f1815 0x8842e689bd1a16 0x35be0fa8d6e9817))) (q (q (w 0x374627284e90bb9 0x357a6e9c6971bc1 0x126c5244de1958e 0x380636f86dd1422) (w 0x2d2081c10302ed 0x30346a74317862e 0xfdc21b8ab29c27 0x19e63b586789c5b)) (q (w 0x322a3b5c8090c45 0x15546c98b450c1a 0xc08b4e45829e 0x39c607481649c93) (w 0x1bba73bc6910e29 0x36c2c585a78b4e 0x3843774e7f81ae 0x15ac2b685a11996)))) (q (q (q (w 0x190437f85551cfe 0xc5e29a83169997 0x3ba267ec70319f9 0x23ac5374e95893e) (w 0x27de2f689f69d37 0x1d6a714ce290ee9 0x1bd44294e9f8862 0x126c3748a489d5b)) (q (w 0x14947564a499a9a 0x36062178d809d7b 0x1d7a01dc03b19a5 0x134a669c5ed086e) (w 0x3bb66c9849b18b2 0x3a7a779c13d1ad1 0x15346ba49b99372 0xc06180875c9aeb))) (q (q (w 0x14aa02fc05f1269 0x288c0ba452b841e 0x19043478508926b 0x35262618d488a13) (w 0x1c0c1a781490715 0x2f860858be09dfb 0x35f46b380d70011 0x3c0e17e87ee9afb)) (q (w 0x3922784c26317a1 0x3642d64e49800e 0x1cac43940d98ad2 0x387c18a8ac49e37) (w 0x2912562c7250ede 0x35f62aa8d331afa 0x1b3a70fc4311d01 0x2e046dd4e81862a)))))) (q (q (q (q (q (w 0x1a3c5894f23893a 0xedc4714b138c82 0x132c48c4927924e 0x1a5c15782b30cea) (w 0x1fb2159c6f30c82 0x1cf42f98e3d09f6 0x1c7c60a875b0e76 0x1fe43d389cf114a)) (q (w 0x1b9c1c3471f8e32 0xc2271ec6fd0eea 0x2f5a16ec3cd05ba 0x382c28a43098a92) (w 0x124e0078492879b 0x1e6a28ac0ad1311 0x28c2705c4330852 0x3a5a518c2230b9a))) (q (q (w 0x2aea792c701097a 0xe043d04abb8abe 0xe3a3d0c34706d2 0x1c041428b8d062a) (w 0x195c28586b6862b 0x3b6c4434b8d8cb2 0xd1c2ac86ef15e6 0xb1c16487010c82)) (q (w 0x2f241b28b8c95e7 0xf5c57987a101ae 0x1bbc1ed872907a2 0x190438082c70ab2) (w 0x4041b643d1868e 0x95432b82e907af 0xd1c32082850596 0x1da4740428587a2)))) (q (q (q (w 0x35c06e838f0dde 0x19c4443852f068e 0xf6e3808641050a 0x95432b82e906d9) (w 0x1ca62248eaa85d3 0x1bbc39482991cb9 0xb2c78f831501c6 0x19c429783db05d2)) (q (w 0x1c1e88285110e 0xa161a386410e02 0xa241e8cf010011 0xa1432087010ce2) (w 0xba42b2865887b7 0x1da422a86ef04aa 0x13418a838f1712 0x19041e88289110e))) (q (q (w 0xf6c3808285068e 0x1c042618e96850b 0xba62ad8ae68513 0xa1218ac54b1e41) (w 0x105c1b642858d1a 0x2484461425584aa 0xac21edc92312a6 0x17543a942b18e5a)) (q (w 0x11b6380846c8acb 0x2ed2338c1f111cd 0x2fcc2334701827e 0x254a233c3471616) (w 0x7d44854729979a 0x141c1e64769917e 0x141e28885130a1a 0x166c17b84fb1585))))) (q (q (q (w 0x11c45748cd70a42 0x205c452875d0eb6 0x1fe452c87a7139e 0x2b0a286c3f10e32) (w 0x1d6c17b85210b36 0x225440e84710eba 0x335c27d8889139e 0x26bc1f88ae90e32)) (q (w 0x1a4470345119116 0xaf41a68a568a27 0xe7c03d8685070a 0x353a342c6950fb2) (w 0x1afc12d47a1864a 0x221e2878acc8fb3 0xdea342c27f0d09 0x75e221870703ae))) (q (q (w 0x1cec28d84fb105d 0x1cf42cd87190faa 0x26bc44a881d0e32 0x1c1c44489cf1116) (w 0x146e4678e030a42 0x322417c6fb1c5d 0x180423040c98732 0x324226840b0f02)) (w 0xc98e06 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(2,963857191877664901),(12,7674638256168252850309),(17,7674732831760427630725),(20,14429757573),(23,9335092931777203462169),(24,4685909879624235917343),(25,7261835529744121302002566739337220),(26,136904701305001),(27,1121527164602867895),(29,886458763716739102561779728391),(46,1724914395572043808),(47,62870046294220767264604295),(48,6383334645262242160775),(65,47189460025184831154822283122685673489),(66,1071984270166843558),(68,9887945740058032709636),(76,995390086119030925),(78,5801001902343641559859117187842065),(79,16643711001),(80,26125390024826175387184786943403835493996145197060),(86,16979533911),(89,131401304367238),(100,631417430045925062423130554537),(103,1033125767164584837124),(104,17531416839961858464342022),(106,15827698258648691277843),(108,75566055071195379098886278),(114,100067639189659),(122,38388006751547119590703133),(129,5903665252851260653701),(130,6789217066326187810969),(141,1396149973036507155),(144,51509674068472335329081600336944316420),(147,421967250557140012251861602034232080875524),(149,4686022490505305563183),(166,1108003719927292039),(170,7895918115861831000198),(171,963870386419859607),(173,1121500773102297223),(174,106115020169369),(183,1062975421308903557),(193,8412530502476195242009),(194,3137893),(195,122060220588179),(197,26296534923593984560586777),(199,9224371956933029240979),(203,67103020661321796974485639),(204,544759509646406076895413289100),(206,636377351706632984446465417281),(207,609138438975003871658447847592),(208,1153060606586691772),(209,1013430326641557663),(210,708130115659372115451963482134),(212,36573843384974869593858077),(213,8302025738897511932049),(216,139104932913345),(221,6936696433976968110220),(224,8117414157133750182035),(229,11363649242107862130708),(230,115462479855749),(231,1139534415212847257),(232,67405731727066671241920652),(234,557121078272726585324201902213),(235,38387859353234914375098390),(249,66498484090639526938181777),(282,9298271529816292950212),(283,2535603289261842429467073706270749),(289,7221260807318735326679160785797124),(290,11342594185),(292,55617081735402543207481477),(295,762601591532319595810621988870),(296,1044962122512277637),(298,9335083925129450070164),(304,139103321989303),(313,1153045214564942031),(314,30829748429675369062522886),(316,9445872513898734067886),(317,14362288225),(321,7010591510958125006983),(322,127008962437301),(324,8560329705974398378119),(330,1072075721353374567144484126761),(331,9371986422125726867606),(332,1144052860663341242),(338,89464347790445215033270289),(340,15034138745),(341,711654512695975969),(344,77078282306413384107917478),(345,9187519006127777194121),(346,38388006895667805359087654),(351,574473698252265855907775185030),(353,9076622342514455814294),(365,71335183677961894102442152),(366,12819341489),(370,71335183677961894102368397),(372,9335160511064878801074),(378,122060220588185),(381,1396146124410445839),(383,14765629588),(384,115465919361883271307444302),(385,3542193746400837730332),(386,128452426897000134244352014),(388,7563885733582201782407),(394,68009641311112967805321352),(395,131402243891334),(404,2361444477154332344336),(405,106115355779241),(406,66497856775239681491124356),(407,8523251547150365376678),(408,139103523217565),(411,105564995911824),(412,1071984270166769830),(416,29318849481636657039179805),(418,1031430429688012936),(441,160950341023760704156727484438),(450,855785096552431766),(454,828761848849604741),(466,9408654724793481027741),(478,140204712927380),(481,1396149423549374502),(482,8449617709735532109977),(483,1040453574142902404),(485,139103322169537),(486,4787215711312213236697871265726632),(488,8560320698772861632646),(490,123709689569486),(491,846776247694688403),(492,77380661434361466324443317),(493,11806780990671209070617),(501,1711436584052023325),(505,11806208965891655467037),(512,1153045214430617760),(513,1108009217821393103),(514,103915996954781),(515,139100905971886),(516,96725429056282854917668884),(520,1153045214095073440),(521,8781690632659889864870),(525,13134545706772720951337),(526,7084410015749225414812),(527,1135012671898681500),(528,77078282130749907755303060),(529,26296424243129542303227924),(538,2140043014223769698320),(541,1720444882952609847),(542,1720444882952609823),(548,1139538264443338957),(551,9445881507353221144751),(552,9408965514402811355295),(554,140200551833772),(555,77076068480927015890034836),(559,9408965512752537133215),(561,5152281742740121736583994464714894),(562,1144019871287656606),(563,74356022284786947610296468),(564,140204444491960),(566,8523251546600273862791),(570,6198817656676733558814),(574,68916667739741308687400985),(576,138003139313814),(578,628947897159989211547749826710),(581,9692973127868564369365324970046660424173229434237000203206694),(585,178125984538633),(600,125908712800453),(608,1040435979809628329),(619,5111741693517791356361587926827173),(623,846777897163571333),(624,9887819639268466335748),(625,224306412503116),(631,864795044384989340),(632,37783433336941040001228877),(634,4021840609816753848364),(636,140202430685341),(638,609138438975003871658649247895),(639,126034501605920164077404172),(640,131406270963909),(643,8449626711986783191181),(644,1040457422433755271),(646,93394205601230858849075253),(648,113945944534679554819080245),(649,136904701304985),(650,8322490455),(652,13208337187768711651407),(653,314474553374930043264500744252),(654,9482774999350541738150),(655,13208332683068297371689),(657,75566055071188231870718099),(661,67103315912816914783772817),(680,139104932913377),(681,11363649242107862032389),(690,1139548160517578940),(699,127007754363015),(702,933445176853336177676560818217),(703,1121523315573915796),(708,122060220711062),(711,140202162249863),(716,9408965508355497320620),(722,1121527164602982598),(723,9076816020391130185906),(731,11474167580812160262173),(734,19647258425752038611853334),(736,11363757328498919055401),(744,1013431975707672733),(749,9445872513899338244253),(756,14093884496543895789647),(757,106389051208812818512216095),(762,702640713217089569),(783,9408771818932743168154),(804,1387177408666705956),(806,881511234799957225466449133572),(807,250093206785087918140614320157),(808,9445872513349582594236),(809,14094442994028134785086),(821,9408961004756541432034),(824,5829873724570430832665),(825,13208364209366676987945),(827,1148557009912176828),(828,633902378211985201343145492646),(834,1040432130579177622),(835,14765203589),(836,120960239321221),(844,76171514145718918536790185),(852,4575283464424686755886),(854,9371765736939972976680),(858,1400689311288639550),(863,567041223198826934165619024005),(870,6641530511650326749316),(873,1139537711398584407),(876,405366852517666820),(896,8523224525002509590663),(901,1153060607929073883),(903,11437553313092724973609),(911,765085332285319236583472726060),(913,101165741318289),(916,105562780344361),(920,828761849185288349),(924,2576123542324171682469133957726216),(927,3137845),(930,38386973832963681350451231),(934,968374535534575763),(935,77380587620352029118365877),(938,100617462030469),(945,9482775003198496850098),(948,8264852992934283845665),(949,2576106208444534829790038247866390),(952,1153061708313116862),(953,14093884498192089202719),(956,1040449725516931225),(957,13134568225872583925796),(969,213856219611140),(970,11437553313091718209561),(971,218254266122244),(972,1860020734655873062),(973,213858904293420),(974,222652312633348),(975,224851335888900),(976,11806479192864413949969),(977,15385147558008749203476),(978,3514653),(979,3547445),(980,549700692219197856098387468438),(981,140754200043703),(983,846777897163423897),(984,216057927548972),(985,92368640942129),(989,10367538570177045381128),(990,3514649),(991,3547417),(992,828750302635253896),(993,11437445230550093045801),(994,93695551328666361425813529),(995,1866130252360779871084523250941964),(996,10268876852),(997,3547421),(998,314470321470438058718078009375),(999,9408852905718818807991),(1000,3547423),(1002,4686036011203080978492),(1004,311734209167718168039075802347846675767449),(1005,136904567349432),(1008,140754200338616),(1009,3481897),(1010,3547433),(1011,7121298996998146695318),(1012,89464975227449398050234376),(1013,217707194990636),(1014,222657145061452),(1015,222105241501740),(1016,224854020571180),(1017,1878068121400131634),(1018,140203236532439),(1021,37781330218940160975093792),(1022,89767428043307229095829545),(1025,17531379946473710038458374),(1026,14020088513049064480837),(1028,13023973324872827199510),(1031,3547447),(1032,609136019573626447386241253544),(1033,3252549),(1036,8301904129062719258757),(1038,3547457),(1039,25994783133577488414113798),(1040,1013416031379726469),(1041,38387195256937462955900969),(1042,3318085),(1043,140754199961781),(1044,828750302635163781),(1045,3318087),(1046,127557309087877),(1047,140202833797270),(1048,711647910324084761),(1049,55617266225352479594782781),(1050,569517405582540486678446145689),(1051,4422080338314117699579800034803847),(1053,101165338640517),(1054,71335183677961894102401192),(1055,25569468520),(1056,828750302635278483),(1057,828754151395762311),(1058,4464580475937112850464),(1059,968375085223272584),(1060,1044958823239417992),(1061,126034354072493372836585513),(1062,14429888645),(1064,3514721),(1065,135254830145734),(1066,968387732626989206),(1068,3416421),(1069,3449189),(1070,3481957),(1071,3984960646211910934569),(1072,31133566412661804285370376),(1074,3449191),(1075,3481959),(1077,13909417040410885677094),(1078,9187586565073077551302),(1079,864777999537676313),(1081,77380661420849021262217422),(1082,1134992872366907445),(1083,4685968444011913281567),(1084,79169199546393),(1085,77380587534781989078532256),(1087,68915560935102388437680265),(1088,15237452002731508555814),(1089,15385071003414905503780),(1090,17531453724441157293981700),(1091,76171071437373599133704388),(1094,74356280566225577106915463),(1095,1153060607929049303),(1099,1013422629388877957),(1100,4686035992508094652447),(1102,1445725307562344510),(1103,1148541615004664012),(1107,5192923331756370241040753789149225),(1108,140202833862860),(1111,19647332235249081641074710),(1127,4686036011203483729982),(1128,1121498015665127448),(1141,810733703222796349),(1153,4685909879623765975069),(1164,1121523316177797284),(1165,4686035998006323879967),(1168,11806208974137992618001),(1170,13134550210374361653293),(1171,9298280511169976664088),(1172,114854594393887676283191361),(1173,11437553318590417354790),(1174,11400659863431165681693),(1175,140752589529248),(1176,9445872501804442026144),(1178,55616491349509744580001820),(1179,9408852905719489896608),(1199,16711606441),(1225,11806208974138932191261),(1226,1008923976489967670),(1227,9076653869361651949718),(1228,6936804533563372576901),(1229,1720444885033271358),(1230,14093884498192558907423),(1231,6383316631413488566420),(1232,10268852361),(1233,93393320049403090404974596),(1234,869298094323679385),(1235,140202162667727),(1236,886458763716739087168616841238),(1237,3383607),(1238,14093884498192760234015),(1239,3416445),(1240,14056855885013754445856),(1241,140754200043689),(1242,136904298733737),(1243,1153061708313116883),(1244,945879886451019090203496603670),(1245,115463853326531619990200342),(1246,123708212748441),(1247,86321663099012),(1248,16846127252),(1249,1153060609539670164),(1250,1396149973036736534),(1251,9445746393866908999839),(1252,1153045214564933792),(1253,1148539965200285846),(1254,1148536116573626521),(1255,3383679),(1256,38388007008281438160666684),(1257,38388006873161902319960095),(1258,56826191963905616159858828),(1259,87421443301508),(1260,123709488226454),(1261,14094073989),(1262,14094344325),(1263,11363464594523139842073),(1264,1148557009912430812),(1265,8301863588420138508423),(1266,7121204408210355830920),(1267,1148557009912398039),(1268,14765301893),(1269,120960373399705),(1270,37781330218940160975044630),(1271,1715907196182986784),(1272,140754199969918),(1273,1148557009912299708),(1274,1148557007965921461),(1275,314474552489432272435614580767),(1276,16711999672),(1277,9408852909568585900185),(1278,140204713124072),(1279,990879889623294100),(1280,9408668240539762811030),(1281,76775866388575340004491462),(1282,9408668240540568117398),(1283,1062975421309026473),(1284,3137895),(1285,1148554808607121592),(1286,15348127970173423058976),(1287,127008023134358),(1288,15101214925),(1289,75264155684695099590377606),(1290,122060220391559),(1291,14093884498192558989367),(1292,140754199945385),(1293,3137857),(1294,1072164276719381520996012302377),(1295,725165861937610782),(1296,123709488013469),(1297,84122639171612),(1298,1112492474403037332),(1299,1387138925356941332),(1300,1153060608666992819),(1301,38385793097219529056239648),(1302,3320765255823988736044),(1303,140754200223928),(1304,140752589136017),(1305,846777897163399315),(1306,103366442524819),(1307,11437373169107428777991),(1308,136905707946153),(1309,118210855846020),(1310,107601666449312979251273769),(1311,9076626847213796114495),(1312,56825896815999337094086801),(1313,4464580473187998277652),(1314,14765711508),(1315,9408695262688423854230),(1316,1135044010664624276),(1317,9445872513899271258316),(1318,8458527442281703817503829112725540),(1319,121510666289309),(1320,14832746653),(1321,123709152592029),(1322,127557107761288),(1323,105015844151461),(1324,3416373),(1325,1126035161940942995),(1326,1711436584052072507),(1327,13758603411),(1328,100617327526020),(1329,1121531562246545592),(1330,19647258416744840498020384),(1331,1148557009912398008),(1332,8458398706495535807934369781587988),(1333,3449209),(1334,4464580475937247166496),(1335,36573843258876828940754973),(1336,3383655),(1337,1720444883154198590),(1338,950360688727212182),(1339,9408663735840825090183),(1340,140204444229816),(1341,140204712927420),(1342,621520257145511745897668952232),(1343,8301967165713808564359),(1344,118207768879236),(1345,51509329277412593564895366843241381892),(1346,703187724824897537175839735820),(1347,7932928714643804045462),(1348,824242854582861956),(1349,100615582834820),(1350,215421214167891416914290016281),(1351,3121461),(1352,37783433305389451108917273),(1353,250083535267882063511752671273),(1354,37783433282875301464260644),(1355,37783433282875301464145940),(1356,12147925126),(1357,14020097521897922011165),(1358,9076816019291618558130),(1359,9187550532977523703905),(1360,13758603412),(1361,125909249368228),(1362,84122639843460),(1363,10268876934),(1364,720660063086346385),(1365,828750302635278481),(1366,9076811512392852299911),(1367,707149264137011332),(1368,38385793119740276106379296),(1369,38388006873149807692054560),(1370,828750302903738501),(1371,936857587298787463),(1372,14161658060),(1373,9076816018189959184531),(1374,86321663197318),(1375,37783433305389451108974621),(1376,711652310518341665),(1377,4095636601008770613294),(1378,9445881522749001416924),(1379,3137847),(1380,11363649245956354228265),(1381,8449437548707872874653),(1382,9298203974172413624516),(1383,623991905946991503882836836485),(1384,38388006895683748747452445),(1385,9298203974172413624453),(1386,1387141674270367780),(1387,13134635782615975370788),(1388,1121496924677243028),(1389,4095636594410358423596),(1390,1396149973036736550),(1391,74355727132377067642077332),(1392,89464348029142593159110694),(1393,74356059178275094559817878),(1394,11437553318590417379366),(1396,1711437685778513980),(1397,38388006895662307465281567),(1398,4612235510912603635741),(1399,19647332235247982129479712),(1400,19647332235247982129446932),(1402,37783433354935644885319712),(1403,140754200363239),(1404,1153060609539711124),(1405,846777897297813668),(1406,1040433780048076967),(1407,106115557138606),(1408,9482747975546707083364),(1409,141304358969468),(1410,141303955308668),(1411,127557309071495),(1412,31133566403654604560826376),(1413,828761849185280148),(1414,15237582613718174720022),(1415,1121499673590669476),(1416,1121500773102297238),(1417,1139537714687090857),(1418,933445176853336168330711982121),(1419,864776896871931929),(1420,1720444882952634419),(1421,11437274089914821238809),(1422,77380661434359820144066734),(1423,139644487065687),(1424,11437445226701668032534),(1425,2250741493063529701382),(1426,1121531562716225717),(1427,38388006873149807557795872),(1428,631424986385772028161695146137),(1429,63475173286816934754680979),(1430,11363649245956488470569),(1431,126035128835757662777286697),(1432,15790975927630359339028),(1433,100615985537171),(1434,136904567087257),(1435,85766269542453),(1436,828750302635278469),(1437,66499000599473590939918484),(1438,8191075032088595030158),(1439,11437274089915827929119),(1440,309514328670826706480123846678),(1441,1121531562716111001),(1442,135254830145686),(1443,869287647553724564),(1444,1121489226686472340),(1445,11806353092076122742801),(1446,7084252354570109820981),(1447,1121531562716209305),(1448,136901614051380),(1449,623979815286658158755778363540),(1450,19647332212727234408218646),(1451,136904768676024),(1452,8560320698774472663204),(1453,9076811514592211124359),(1454,11806479192865219412000),(1455,1044949475913932933),(1456,14430011540),(1457,11806479192864883712025),(1458,9298203974172413575364),(1459,14093884496542821785631),(1460,9187302805307445731481),(1461,14094114949),(1462,77380587629359778128920757),(1463,122060220457095),(1464,1121523316177813670),(1465,66497856833787026402869393),(1466,122060220211335),(1467,1121520016703365304),(1468,64987068543702455215636612),(1469,1040455223410835663),(1470,1108009218089869510),(1471,118210789040275),(1472,118209782145156),(1473,9408965501208202059959),(1474,9445881521098324369567),(1475,9076694401758298259591),(1476,139654017376430),(1477,38387490413869084560539692),(1479,828761848245551251),(1480,936857585218289797),(1481,6789217068524942598277),(1482,14093884498192089145375),(1483,846777897163571353),(1484,933438225492970886117168898080),(1485,136904701681848),(1486,71937838568131166416920721),(1487,8523251547150365376687),(1488,8301958157414907936913),(1489,38388007003775639509983263),(1490,13134969046789176180772),(1491,105014636109975),(1492,9076843046387410083975),(1493,115461875736729),(1494,118210654806169),(1495,9445872500153832145056),(1496,1013430327111630998),(1497,125352446599209),(1499,100066162040855),(1500,9408879922918536241297),(1501,38388006873161902521286687),(1502,9298023808193663434908),(1503,8449437547608159715461),(1504,114362363740265),(1505,886461786031288140784654999584),(1506,9076626847213997645974),(1507,9408960997608909955229),(1509,1044962121102721159),(1510,79169199677481),(1511,9408668240540769550486),(1512,13208413748962578186278),(1513,864788446912512165),(1514,67103463518288104782012566),(1515,7674566198024459092103),(1516,101167217836179),(1517,1121520015226888373),(1518,6494006103054195196039),(1519,9445881518900173586611),(1520,115458989695109),(1521,9445872504553489531099),(1522,1720444885033402430),(1523,14093884498192089227295),(1524,9297978754048064987190),(1525,1148518522441425049),(1526,77380661402821424854696095),(1527,125355601207437),(1528,140754200363223),(1530,14093426709),(1531,14093884489946221633567),(1532,38387859353240413409640479),(1533,59152755433121046056936124568792580132),(1534,11437373174605322559519),(1535,11437801028665221750815),(1536,824242854582960260),(1537,1035946123473518759),(1538,824258248953725061),(1539,126451958227045),(1540,16980336836),(1541,1013411081765462164),(1542,1445724207111176252),(1543,93997782959210404992327709),(1544,15385147558008749203492),(1545,1121517265575280805),(1546,1720444885033402462),(1547,126035128867289459990429732),(1548,8560320673483221794948),(1549,130307430523045),(1550,1153045213557809305),(1551,1108003719927357575),(1552,1108005919286091926),(1553,139098488815644),(1554,950363987329343654),(1555,968373436358566035),(1556,63475357754257671850197139),(1557,1148540514956067020),(1558,1026918033095172228),(1559,120960373399709),(1560,139102315258013),(1561,9408947481311798935711),(1562,99515802730630),(1563,108202698242201285109932073),(1564,108202698242202934377373737),(1565,14093884489946423025695),(1566,936862535100989575),(1567,7895918079571503816727),(1568,16980263117),(1569,120960373399685),(1570,1004420928229703839),(1571,122609976574111),(1572,14094708658021262041135),(1573,7084369465202650300469),(1574,68914417101837637952241694),(1575,9076667383459068944534),(1576,15503966423),(1577,9445872502354197823694),(1578,1148557009039663292),(1579,614076294861681134167680811156),(1580,119861197504711),(1581,1607818055877165076),(1582,869298094457921684),(1583,1108003719927685279),(1584,4464580496830585421862),(1585,122060220588191),(1586,1711437685778645052),(1587,11437229051170506792998),(1588,1711436584051941421),(1589,127008492937366),(1590,4464598511778850947140),(1591,9298163434072474353694),(1592,19647332235249081842434080),(1593,9187523504779535229085),(1594,13134568226422474448964),(1595,10920940888539839766533),(1596,37781330218939061262123040),(1597,1071984270166999255),(1598,14429167637),(1599,11806488233050628382752),(1600,120960708944029),(1601,127008694296791),(1602,108312969494662),(1603,11806479192865621934111),(1604,140202162446495),(1605,9076779987195460681878),(1606,999917325447741572),(1607,11437229051169768464409),(1608,1148537766177030348),(1609,9298167939327006572692),(1610,968361341193601156),(1611,7674737355151331434628),(1612,93696436884977388666396697),(1613,136903627546783),(1614,118211594346631),(1615,1044949476047986823),(1616,9371954918371362455710),(1617,139654017458350),(1618,99516138307731),(1619,105556404936721),(1620,272378244514577813822673068040),(1621,14905261980171404451857),(1622,11437553315291882471446),(1623,14094540948),(1624,122060219670551),(1625,38388006895662306659917849),(1626,16643792921),(1627,2941239),(1628,1824027674583752780),(1629,886396201694690895436865437737),(1630,38387195225417763256680495),(1631,945856316234855744563084771390),(1632,15827450544176243048456),(1633,11474018942780788867080),(1634,4624854909797813294788254985568404),(1635,118209647886470),(1636,609136625549358428175966994566),(1637,8523427206779433541764),(1638,11437445232199360462895),(1639,70126220951342273326080198),(1640,8560298169780749336712),(1641,14093884489946423107615),(1642,140202431144134),(1643,14020088513050138124341),(1644,255035295425001063863829135382),(1645,123709890871500),(1646,15101305038),(1647,13154820243),(1648,10201538647),(1649,106389051217826614702506001),(1650,1153045214564835488),(1651,1153045213557817503),(1652,131406069620886),(1653,1035950524204638342),(1654,609136625549358428175966994583),(1655,828761847977156741),(1656,123708883902597),(1657,1139547610023387289),(1658,4464580496830585405476),(1659,257522661737762750684671057940),(1660,74355727132375417971966087),(1661,13135149190774271000644),(1662,999917328870596761),(1663,6789217058628868120709),(1664,1139547611432755384),(1665,136905708314808),(1666,6789122482486937452679),(1667,828749752879423623),(1668,828746454007996425),(1669,828750302635262087),(1670,11363757328497979400217),(1671,68915560935102388437680260),(1672,1121526065091354820),(1673,52896666541324006669254792),(1674,100615985488004),(1675,135254360244374),(1676,9187519006128649724039),(1677,9445746396616359247902),(1678,1121527164602982497),(1679,1044962121573073092),(1680,14765711556),(1681,9408965514402811355326),(1682,15369732306),(1683,1035925232349929606),(1684,864795044183654568),(1685,8449437547608159789189),(1686,118210789040263),(1687,74355727132375418374512679),(1688,9224493560170953719986),(1689,14765670533),(1690,7268863942938726662278),(1691,1153045214363123867),(1692,5152341173534926836467689682354326),(1693,14765236357),(1694,1148545463832297679),(1695,140202162249881),(1696,1013430876867518624),(1697,614076294640315697284754096276),(1698,9445881514501254799550),(1699,1013431976714305681),(1700,1040449725516660871),(1701,27918278760),(1702,15369650324),(1704,1108009218089869462),(1705,869287647083937940),(1706,9445881514501254660255),(1707,1044962121572974728),(1708,8449613206687204286623),(1709,1143998427991883804),(1710,120410617389204),(1711,11437553330685045162015),(1712,2924853),(1713,128107198709897),(1714,1108003719927685270),(1715,136904097587350),(1716,716156463458975889),(1717,9187347846801680384148),(1718,17181909223),(1719,11806208975237504294929),(1720,140754200355045),(1721,11437553313092724842521),(1722,1153061707440185489),(1723,1108007568553951367),(1724,130307430326444),(1725,11806353092075787255839),(1726,136904097628375),(1727,9187519004480523124904),(1728,93695551342177160307925014),(1729,136904566931604),(1730,9445872513349582594196),(1731,115457101809195093984813111),(1732,1387141674270367764),(1733,1387190602873348146),(1734,4665444488107986224187216522969223),(1735,11363487112521276694548),(1736,1013431975908999325),(1737,16980304077),(1738,139102315061401),(1739,139102650605721),(1740,9482495732737499103368),(1741,1044953324808372359),(1742,1153060607593439420),(1743,118211392823431),(1744,1044962120297414791),(1745,9335065933273747693721),(1746,11806208975238779346969),(1747,123709487833223),(1748,19647332235249081842376729),(1749,11806488200064943775769),(1750,11806208974138932191257),(1751,15369732311),(1752,15369732244),(1753,136904298659964),(1754,9076653868811761819798),(1755,968373436022988947),(1756,14765162643),(1757,15503909014),(1758,99517145022617),(1759,16913375373),(1760,15369142419),(1761,1013430876330262687),(1762,11806488200064943972400),(1763,9408852908469007302810),(1764,1148541614803345562),(1765,1044949476048183449),(1766,9445746396615486775456),(1767,1044949475913834641),(1768,1135030266232430748),(1769,136904567292102),(1770,11437553318590417379350),(1771,136904701313193),(1772,127008022667411),(1773,9187519006129790566568),(1774,68915560935102387431063700),(1775,62871706577752443885592712),(1776,14130777965446639697951),(1777,1044962121103302792),(1778,11806353092076257116189),(1779,7933032305682778628231),(1780,1153045214564942029),(1781,17114521807),(1782,120960708944025),(1783,9076622340864584368191),(1784,1108007568822427798),(1785,15369183379),(1786,828750302635278471),(1787,828762947488784519),(1788,7932955736241568268438),(1789,140204713124024),(1790,314473343821745462803484106781),(1791,139103322128580),(1792,1135044011872788705),(1793,4686036011203080994878),(1794,828761849185206425),(1795,136904768413849),(1796,828755250907390102),(1797,1751935993403244575),(1798,9408663734191356371094),(1799,11806479192865823432736),(1800,114362498031749),(1801,309517654212968340239404998673),(1802,139104932864184),(1803,96718677692073663508422681),(1804,7261830578286269596025549368918022),(1805,711647912471830561),(1806,15101280465),(1807,96718751479049957876768785),(1808,1139532205316579349),(1809,14020088513049064284205),(1810,15235555533),(1811,15385147558008279416877),(1812,5172633493308243056721180897829018),(1813,37783396443433098956496925),(1814,38388006873149805678551069),(1816,15369691284),(1817,950360688592978068),(1818,9335097462319832539309),(1819,127558718480548),(1820,1139548159443050557),(1821,1153058408234393753),(1822,77077802650515278864507046),(1823,1130538761300140182),(1824,1121523862712123545),(1825,1396207697866973206),(1826,1139545960084856991),(1827,1067480668794552456),(1828,810733705035423879),(1829,136904768413865),(1830,1153058409375244441),(1831,138003474841748),(1832,20737630312),(1833,761196308224721044),(1834,38386900045993434027507756),(1835,7121204408760111628421),(1836,14429618309),(1837,257522057164172478927826354196),(1839,1396163716931960851),(1840,7932928713543084351635),(1841,13208422760010325221414),(1842,101167217844357),(1843,123709689569425),(1844,1144031963700273247),(1845,9408965504507206557855),(1846,139103590686930),(1847,716156463525970052),(1848,10330847735215691055112),(1849,136904567087273),(1850,1139538264442871961),(1851,140754200355000),(1852,9335088447419096809500),(1853,127556637491333),(1854,13208337187768711503919),(1855,74357276821027540949966995),(1857,4706083583113257596556229586518148),(1858,5172583969358076896419974768468118),(1859,8486529194685113376822),(1860,11342520344),(1861,440756830163169145189180882972),(1862,14020088513049668362285),(1863,55617340012335922936791142),(1864,93091014645392451370721300),(1865,67704494910301063121977368),(1866,70126184071364370066620549),(1868,106115691372716),(1869,3651220003732954158389372244975645),(1870,9408663735840623763606),(1871,14093884496544365289527),(1872,59847953106111429574983815),(1873,9408695262138332397718),(1874,7121267459154894831764),(1875,1783461190794838047),(1876,1035923583082487951),(1878,136904097587398),(1879,7010591510957722427527),(1880,54709649410832983379918876),(1881,1819489987813892140),(1882,123709689569484),(1883,141304358510688),(1884,38386863053417298511839264),(1885,14020088505352482988085),(1886,1121518367436054735),(1887,126455112474729),(1888,5756032705080064180249),(1889,13134550211474074664996),(1890,9445881507354093650080),(1891,5132068668660404439587100711616657),(1892,5608458752490387791896),(1893,105015642783903),(1894,99516339626118),(1895,6678405983748827086872),(1896,11363649248705133297709),(1897,15033376855),(1898,6789226074075533926550),(1899,1013432526336262303),(1900,8301863596116719902868),(1902,76775866172376166591283348),(1903,1139547610023395497),(1904,123709890871453),(1905,1148554809681158351),(1906,140204444549345),(1907,136901546721376),(1908,8560325195776425787526),(1909,123705863905308),(1910,9335097462319295946960),(1911,74356280539203979342659716),(1912,8523220018653901873302),(1913,968361341327933585),(1914,140754199847065),(1915,255033179546521786635035754500),(1916,102266461036689),(1917,74357719601440902302277839),(1918,968375087236694163),(1919,140754200477925),(1921,1819515276245696551),(1922,125355600846953),(1923,574474000815771167788012716168),(1924,13208620924441176350790),(1925,8264843959344669401113),(1926,810742502202318983),(1927,7748194942240954539450896461865004),(1928,70126147137333933349601433),(1929,140754198904856),(1930,120959433679001),(1931,515041091128496350622567727240),(1932,9187302795410767290504),(1933,77380661402825826122817742),(1934,67103020796430335752716433),(1937,127008023027895),(1938,1044962122311065735),(1939,1013431976714248337),(1940,1121489226686472342),(1942,1029997548557217048855180664870),(1943,702645111263600673),(1944,77379554490089513994674333),(1945,77379554490089513927573649),(1946,92367097765991),(1947,127006948868228),(1948,9371981942711529709673),(1949,126459139006569),(1950,1139547611433074913),(1952,9445872501804106473676),(1953,125908041408665),(1954,626472924587516475052981125288),(1955,8302034753246746378385),(1956,16980353230),(1957,16979828883),(1958,1139547611432755383),(1959,1044961022799741061),(1960,9445746396615486472337),(1961,15504023716),(1964,14765432979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728004,get4 s2728004 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728004 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd423882d10e75 0x113610b8f188817 0x113a128c68f04a1 0x1bdc7a6444f8f02) (w 0x22616c808888c3 0x2dda16cc6f5169d 0x180c631468f8752 0x1f9e22587e68f03)) (q (w 0x3612573c5c91bd1 0x1e0c3284af38f06 0x24de11589368ca3 0x2d6a436c6f310d9) (w 0x1e0c57c455b8ab6 0x2d6e2e28be295f3 0x333a1ecc77707b1 0xd3453e4b8d897e))) (q (q (w 0x2ed62938ebc94fb 0xca158c6e30561 0x19fc67b4033867a 0x2f8e1fb8e129793) (w 0x2b3a50ec67f1439 0x7a40414acf80e6 0x31418580b48107 0x19f448640b5819a)) (q (w 0x17f479841e9921e 0xb5456a430b8b86 0x22543d383fb18ca 0x274a5f9c88b135e) (w 0xb145de49d38b72 0x1bd41d68a38977b 0x320c70e89c698c7 0x2f9c50d8daa938f)))) (q (q (q (w 0x133e267863c999f 0x1e2411285cd14a6 0x133e267856894a7 0x33de2e984190385) (w 0xe461c88e99070d 0x277a633cc67053d 0x50400449df87fa 0x190444385709a9f)) (q (w 0xc260488308910f 0x396a5e3c5cd178d 0xa844d1800f001a 0xcf413587fd15aa) (w 0x35da006c23b0c7e 0x3a7a007c6fb0c02 0x268e0fd843100ba 0x375a6c2c0ff1b71))) (q (q (w 0xebc3884dab875a 0x27226f4c9331b73 0x16fc75a49c98bfa 0x33044004e138a06) (w 0x18dc281863a9983 0x396e19e8af09c5f 0xca081c0710205 0x201c52c81cb01e2)) (q (w 0xce40588670fc6 0x1b9c50247e386f2 0x2e163be8b849cbb 0x2e426bac77d1ae9) (w 0xe5c1a38ad910fe 0x34ea5c8c82d0d2e 0x29c44d44e818b9a 0x26a644a8889101e))))) (q (q (q (q (w 0x34c08d83c90fe5 0x1f4c3cd87930686 0x31d400982d50486 0x34e42c863f1d86) (w 0x90e0c685c30b59 0xb562ab85bf1a49 0x38a2093cccd024d 0x1b021e4c72b031a)) (q (w 0x199c3cf8e7d10fa 0x26ac5388e5f06f6 0x1e322e1c63f04d6 0x1bb45c947938de2) (w 0x342c004479f97c2 0x2b545918a268fa7 0x3d4c24d84d68fe7 0x16fc4f544d78c82))) (q (q (w 0x43417f4be18aae 0x5046fa410d8b92 0x2a1e1a38a8698eb 0x31b24ddc4431375) (w 0x3c1a636c67d0c7e 0xcac1244ccd84fe 0x11da124c4471d32 0xc841fa86a5181a)) (q (w 0x3036083817e888f 0x2164352892518c9 0x89c5554925935e 0x327e25e8c9e9557) (w 0x2268fc6911a3d 0x5f455a87c1009a 0xf941a188ae9beb 0x128e25185709c53)))) (q (q (q (w 0x38da73ec07309b9 0x3a32609c5691826 0xfd61fa832113de 0x2d9417385050fb1) (w 0x1f6648c8d11159a 0x19724f7c4311bc9 0x1f5232ec24b0d5e 0x16bc4944b658b5e)) (q (w 0x322494cd910c6a 0x2e0c3e786e70966 0x1e6e216879a8193 0xdea26bc68d09ad) (w 0x9ac3408b151962 0x1f3e44a880f0862 0x2c5630482111b21 0x319a274c4e91e35))) (q (q (w 0x2e0e132880f0fca 0x27ea633c3fd1b11 0x13dc4024cb18bf6 0x156c55684ea89ef) (w 0x17246e685688ab7 0x1be4395876e900b 0x2ab61358c608edf 0x318636f839508cd)) (q (w 0x5dc0bc80750775 0x29640b18d889b9b 0x10c46ea88af100e 0x313271bc3f1067a) (w 0x2cea626c1c50272 0x1a147824b3b8b8e 0x282461b46859e76 0x30ae3088c2a9413)))))) (q (q (q (q (q (w 0x1e7a210c4211265 0xe54702479f82d6 0x2ae42b54e05868e 0x29e274bc1131542) (w 0x303c56e4e99876a 0x123410f842511f2 0x208c1ef831b091e 0x248c4bf826b001a)) (q (w 0x3bd433d869112ee 0x12361da87150fc2 0xc6c16886a30915 0x9ac42f800d0256) (w 0x1c6419e88230cfe 0xb444fc897e85a3 0x8ec55f88f9043e 0x1e244b6833d076a))) (q (q (w 0x12343c289890e32 0xed44fc448b9286 0x17b42218ad0891f 0x85410f891111f2) (w 0x1e144c4878912da 0x2afe74c898b091a 0x8cc4888139057d 0x1e9c4e7835d135a)) (q (w 0xff454d88a51136 0x23e215fc943067a 0x3ca407482bf020e 0x1a74744848f1692) (w 0xed40af848b1246 0x1e144c4878912da 0x2afc74c898b091a 0x41c5a442bf9286)))) (q (q (q (w 0x122e0338d0486bb 0x2407b81331655 0x9ac57589110916 0xcf455a835d1246) (w 0xcf46c5817881ef 0x240388e9486bb 0x2444245835d0266 0x2b4445284430f4e)) (q (w 0x3dc47c83fd1536 0x1b844bf89610bca 0x2e6c34b87db0dbe 0x2afc15f89771a06) (w 0x1e243c2896d1312 0x262c4a183b5091a 0x122c73740f79d32 0x1f843c4896c857f))) (q (q (w 0x2d244b08d0f13a6 0xed407c81370696 0x243e48d0a86bb 0xed44998cef06ba) (w 0xed43d7435d8886 0x10341ae88f8891b 0x250c246893307be 0x2db43a7435d9266)) (q (w 0x1236680840f0f0a 0x5f41aec35d1221 0x3a644c580670916 0x3dc499848d1312) (w 0xafc1ae448f876a 0x123c00480f902f2 0x262474c898b19de 0xed407b8933091a))))) (q (q (q (q (w 0x2741ff873c857f 0x14f422185ed0e32 0x22c43e885b913ee 0x2764d688ab135e) (w 0xfac11b881f186d 0x25dc339863f0d7a 0xb643ed89230cf6 0x2edc094896118c6)) (q (w 0x14ec4d78865013a 0x26b44fb88ab115a 0x230c48888f90b72 0x89c10a821f12da) (w 0x1c6415f81e50456 0x27e44bf848d1312 0xed44a180f71266 0x265a04ece991316))) (q (q (w 0x11fc2438d6b02ce 0x1bdc1da8827068e 0x13546e884c481ef 0x24289849d0d0e) (w 0x50c09f813502d6 0x228c42886230a72 0x25b42dc85ed1536 0x8de0f288f91312)) (q (w 0x3a47038d6302f5 0x11141c480830dda 0x8dc56886f7084a 0x1f2c42886230a76) (w 0xff454d88a51146 0x16e42f680f71266 0x25b4461891111f2 0x8ac1138215043e)))) (q (q (q (w 0x3a644c583b503ca 0x20e04e84611312 0xe2c22589f9051d 0x2ce4004834f0712) (w 0x20c6fb86f71e52 0x5fa07bc3b5013a 0x240388237954e 0x20c6fb80f7026a)) (q (w 0x2582041c3b5013a 0xe2c601809d8b26 0x2f6c4b68347178a 0x1bdc38986910d3a) (w 0x54404e40f78752 0x237c08081150012 0x188c2f086d8857f 0x12a43518b910a72))) (q (q (w 0x19a42f4877b1d86 0x29c44e7885b10a2 0x1cf444d88a11146 0x23e413181fd0b72) (w 0x2c1ef840d0722 0x343c62e8b0b0466 0x18fc07b82bf15b2 0x1c644bb897f1246)) (q (w 0x19ec34b86910d3a 0x262c4c488df12da 0x29e42308bdb0e26 0xd1c37b83a90106) (w 0x1f6c0c1892281ef 0x27415fc57318c6 0x79c66142d98752 0x135448880531abe))))))) (q (q (q (q (q (q (w 0x13ac31d852d19ce 0x159c2df80e91c3a 0x20142678d0f11f2 0x48c1358a5313ba) (w 0x248c38a86df0dc2 0x1e2438887e112c2 0xb644b6868f136a 0x27e453c897f1316)) (q (w 0xea407b88df1286 0x39b21aec0831266 0x277c77f89890dbe 0x201c0198a5912ee) (w 0x48c19e826b06f2 0xffe6b6897e8723 0xe4647c88df0722 0xe44206c7ab1285))) (q (q (w 0x248c3c4808306ba 0x1e243d54445936a 0xb5401989768897 0x9ac2a384eb06f2) (w 0x17344bf863d0802 0x250c19e81231ada 0x237c1ae84450896 0x26d449187890106)) (q (w 0x22a467284ea888b 0x1e242088cdc88ff 0x18f42fc83d4891b 0x12341eac4110c6e) (w 0x11163c4844512c2 0x1142246c60b09d1 0x244408c86151c7e 0x9ac0198c8f06f2)))) (q (q (q (w 0x1034228c6f5067a 0xe74517440d9246 0x1c3c02d8328891f 0xcc1e182d70542) (w 0x217c00687fd1046 0x250c19e826b05af 0x19fc206898b091e 0xffc491823b08d6)) (q (w 0x1bd477f89771366 0x2764b688df013a 0x5345288d330659 0x200a196c55518be) (w 0x25dc11d81cb0c92 0x9a4132897f1bb6 0x250c19e85c104d6 0xcb448843c39246))) (q (q (w 0x23e41e18cb3065b 0x258438c833d1522 0xcb21e1c9430b26 0xf0c3fc89ab1ae6) (w 0x2a4447c859312c2 0xe743848943067a 0x1dfc4c587190906 0x26fa196c7851312)) (q (w 0x32745b083c38222 0xb4420d89430922 0x1f6c2aa897f12ee 0x23e42c9896113f2) (w 0x1e9c42e88a51536 0x26243bf898b0ffe 0x27419689230f0a 0x20c46f844512da))))) (q (q (q (q (w 0x361400443ff86ba 0xa6653e82991a76 0x296c00481111cb1 0x23e414ccc9d0532) (w 0x8ec1688d0d1286 0x15544bf89770c86 0x25844fc86f50fb6 0x248c4c4898b0b26)) (q (w 0x190c2aa829885a3 0xa664fc86f71a06 0xb42206c11113b5 0x25b446f832d07fe) (w 0x111404e87850efe 0x258204ec35d0106 0x1a74168c59316ae 0x11144b6809d0766))) (q (q (w 0x274204ec08311be 0x9ac3f1432d8e32 0x8ec33f82d686bb 0x1f0a16bc26b067a) (w 0x5921ffc33d0066 0xb644b641ef83de 0xb6446f4445936a 0x1ef47388d0e85b3)) (q (w 0x16c3e2880d13ba 0x25fc36f86e10886 0x1c444f889111186 0x86c11687e11cee) (w 0x248c16c896d0f12 0x2740f28123088a 0xb661d4808311be 0x258434782bf12d9)))) (q (q (q (w 0xea404188df05b2 0xafc07b8942857f 0x20c2c988de81ef 0xafc531896c857f) (w 0x2dda15fc6f7073a 0x24b468642d9873a 0xa644c588f9088b 0x8ec16c896d1416)) (q (w 0x25dc23089891246 0x258451c839d0fb6 0x237c1ce86f7057e 0xa6607b89330106) (w 0xecc34e82d112d9 0x164c4b642bf936a 0xb6646f8e1505a3 0x1b7411a850f0ca9))) (q (q (w 0x1a5c681849b1826 0x25fc4c582d712ee 0x11ac16c89f914f2 0xa644a182bf1246) (w 0x20c46f80f71266 0x248c112839085b3 0x122416888df057e 0x24cc14c894305b2)) (q (w 0x27404188df01ee 0x1f6c2448efe85b3 0xcf41ae43918dea 0x1c4c2448d6c86bb) (w 0x262a241c6f50d22 0x120c4bf845105ae 0xb644b0839112ee 0xa644a182bf1246)))))) (q (q (q (q (q (w 0x27446f80f71266 0x25b204ec46b0106 0x369c00440f78b2e 0x3a042e689110382) (w 0x203c47c8d73044a 0x290c44a83df07fa 0x25b42ca89610e0e 0x32b409041c18b2e)) (q (w 0x58444a8bf3101e 0x70438380eb01e2 0x262438c812b067a 0x25842cb896d0796) (w 0x8d420140eb8b2a 0x126c16a8a1109d6 0xf2c075867b1e76 0x165c4b0896d0aaa))) (q (q (w 0x3ae4c5897f0b2a 0x90a078cdc309d5 0x2b44b041218bfa 0x58605689868257) (w 0x1af41378c490609 0x13aa0e0c44105f6 0x90e4478411175e 0x261a14cc3cb12c1)) (q (w 0x2912075c09d01d6 0x324215fc0e91c42 0x18042aa848d15ce 0x25844b68eb70df6) (w 0x28ea16bc5950b2e 0x63e395860b031e 0x2744c382d701d5 0xb5e04e8cb481d7)))) (q (q (q (w 0x1fd416cc59512c1 0x2744c382d712da 0xbc14c42d781d6 0xb6214cc15f06aa) (w 0x26ac6b98911138e 0x226448842fb8ff2 0x151c27589611392 0x173431e840107aa)) (q (w 0xbec4ef88f9044a 0x262c19e82991312 0x35cc563899c8533 0x244430182d885f7) (w 0x177c3c3898905f6 0xc1462882d8860b 0xb5c07b898b0532 0x3ae04e898701d6))) (q (q (w 0x248c75f800d12ed 0x36ec4bf8e531c62 0x19c4f28f34801b 0x340748aa71486) (w 0x85409e8dbb12fe 0x271408c800c8533 0x23e4407821f020e 0x17b44d68ad11162)) (q (w 0x258414c89110886 0xa664c488df0b22 0xb5e3838b2f1115 0x25dc4918f050b5e) (w 0x247188e570d0e 0xc1609b8141154e 0x3cec49185b905ad 0x38c472988f912ee))))) (q (q (q (q (w 0x12ec62c8aa71542 0x36ec4e5858d0c16 0x155437d8989060a 0xe466a9892285af) (w 0x3cec383888b165e 0x12ec5538e3112ee 0x11062aa8dbb0b1a 0xac15b82df0131)) (q (w 0x30441bc823304c6 0xcf444a888b101e 0x19ec6ab8f3a8133 0x264597892288a3) (w 0x1a1c22887071116 0x38c40048977093a 0x59c09b814102da 0x16e4220811902d6))) (q (q (w 0xb5c113821f11f2 0x262c13d86fb1312 0x261c07588df0532 0x28f42b84099813a) (w 0x13aa0b3c5af0e6e 0x24441808b3b0a2e 0x25820b5c9ad1972 0x9ea0b6c5911bd6)) (q (w 0x13ac0df85a918a2 0x5ac4c5816d14a2 0x59c60b87350d46 0x1fc450e887d12fe) (w 0x2e0c53889cf0fde 0x8ec38388951112 0x261c19e86451e0a 0xfec1f483df013a)))) (q (q (q (w 0x41c5a389231542 0x2641fe88f9043e 0x216407588df1312 0x5ae718827a82cf) (w 0x25dc78281671a95 0x261c0838b4702d6 0xff447c821f013a 0x3ac46f89890132)) (q (w 0xde417c8ef68133 0x220b3c33d138a 0x50409b8aa71cb2 0x216420d839082d7) (w 0x3cec24887071116 0x25fc7188b6112ee 0x290a0b6c16b1b76 0x25dc79d8c6d1c72))) (q (q (w 0x25fc248849b0ace 0x149c275422781d2 0x12041138c0909aa 0x2a9c03384bb0b12) (w 0x364c0b58dbb02da 0x5b646f80ad12c2 0x89e37d860b1be1 0x2744c3816d0131)) (q (w 0x1234275409981d6 0x24dc37d8eb70a8e 0x17241ea416d92da 0xa6625983d519b6) (w 0x4646cc8103155d 0x3afc13587071352 0x12a46fa83b11246 0x2a9c2b8410392fe)))))))) (q (q (q (q (q (q (q (w 0x17e42df8635098e 0x3216bc4bb0456 0x361fe8aa7060a 0x1ec4888ebf1745) (w 0x174408185df0c06 0xb5c62c800d11f2 0x26240b6898b0532 0x73c25c84b30976)) (q (w 0x13aa006c96d0456 0x370c26381038346 0x41c2e689bd1542 0x290c25e8f3a82db) (w 0x131c2b880e9154e 0xff42df82d50346 0x20fa0e7c16d11f2 0x25fc5a3873d1e6a))) (q (q (w 0x29fc25a8aa70b5e 0xa66115816d1b86 0x2a9c52180671781 0x172424a857101d2) (w 0x73c14c84eb0a8e 0x24440b688f907fa 0x8ac4c587191132 0x27ea0b6c0ad1312)) (q (w 0x24bc454847f0b7e 0x344b0816d1d6e 0x290a006c96d0456 0x23e44f283fd1e0a) (w 0x2a9c08380670272 0x2ec20b6c9ff01d2 0x244444c896102d6 0x8ac6d1898902da)))) (q (q (q (w 0x16fc658898b05aa 0x73e44c898882db 0x17e44888961015a 0x32c44c5816d0bfa) (w 0x11fa0b6c8df0b7e 0xa664b68eb7125e 0x258448885cb039d 0x73e2088c1d0802)) (q (w 0x1c1c4bb84d71d7d 0x248c3d38a6b1592 0x1cf45a388a51142 0x23e40cb83fd154e) (w 0x370c30385af0b9a 0x65e4c4822b06aa 0x22644b0816b13b1 0x262438c81971222))) (q (q (w 0x8ac19e81cf0f0e 0x15c40338aa6832f 0x151c2e4849509aa 0xa644c5819709d6) (w 0x25b4115800d02da 0x261c07588df0132 0x172417f400d813a 0x398463a80088133)) (q (w 0x2f643e9416d99de 0x8ac67787c902ba 0x33840cbc933074e 0x73e04e8987001a) (w 0x1d6c3ae83eb0f99 0x222422189af139e 0x244435286a31116 0x51c38c8c6d0e0e))))) (q (q (q (q (w 0x27644c5897f1e76 0x25dc275829916f6 0x23e42d785bf0922 0x337c6e08a111312) (w 0xf2c51081011eb2 0x90a16bc55d0c3a 0x331a121c40f0f0e 0x24cc0e7896105ae)) (q (w 0x73e04e8987001a 0x9bc135880f01a5 0x1c1c0eb88951116 0x2d844bb8f3b0922) (w 0x25fc08e80e91c62 0x13c404384fe81a7 0x1e742dd84f70d46 0x25dc49287ef1716))) (q (q (w 0x248c02985f1068a 0x9bc33086630686 0x1f140b2899d0eb6 0x273c3ca811b06ee) (w 0x222440787bf135e 0x79c08e88951116 0xd12043c7190886 0x1c1c75f8f3b048a)) (q (w 0x24cc4bf80d3010e 0x156a08dc02d000e 0x262c08d8a110dfe 0x288447c8555001e) (w 0x90c6d389891222 0x90e0cb88df1266 0xa6469b85bf1b91 0xb62122c61d1d6e)))) (q (q (q (w 0x65c46f81cf0486 0x73e04e8987001a 0xb62121c55505b1 0x28442df84eb134e) (w 0x2400782d884df 0x3e4ee826f1eb2 0x34c79d827103ad 0x15ac3138c5112fe)) (q (w 0x258408e80e91c62 0x3cec38340d38b2a 0x1ef4313889318a2 0x5940808f591b82) (w 0x79401680550012 0x3cec043870680ab 0x15ac3138c5112fe 0x15411288f91c62))) (q (q (w 0x16544b083cb1312 0x90c4ee800f1316 0x230c10d8911023a 0x1bfc08d4055845a) (w 0x15408080090ab6 0x25841e5898901a6 0x2844007898b0b2a 0x23e4499824313ba)) (q (w 0x237c10d8911044a 0x261c00681cf032e 0x261c154800f813a 0x8540b64055813a) (w 0x165c46f4087874e 0x34499808701a7 0x261c007896d00aa 0xe9c0b64087813a)))))) (q (q (q (q (q (w 0x5b669a8b608237 0x2744c3811b01a5 0x3c4b6800d1266 0x574069411b80aa) (w 0x2744c3893312da 0x38c20aec00f001a 0x25b465a88df0f92 0x27d460d836e832f)) (q (w 0x324a0e7c40f18aa 0xda4376816b044e 0x1b1428f897e83af 0x1c6c3f8876d09c6) (w 0xbbc35286a30e2e 0x2bfc23c87410e7a 0xfac0eb83df090e 0x25b40e789890b72))) (q (q (w 0x26bc10f88f9074e 0x1c1c4448a711116 0x1f2437d89771766 0x25fa0e7c9871266) (w 0xddc13581191b76 0x110c2f68b1906ea 0x203c4e781cf1316 0x2ecc38388951112)) (q (w 0x248c65a88df032e 0x21c488811b02ba 0x34007896d00aa 0x2692006c09d130e) (w 0x50c3818c4f08f2 0x261c13d8933068e 0x1560698986801f 0x34a043c7551265)))) (q (q (q (w 0x250c04e8987001e 0x152007c96d001a 0x110202ac96d013a 0x16444b081430e06) (w 0x46e4c483fd0b72 0x20ec41a8c9d14c1 0x25840a185551b76 0xe6c47c811b015a)) (q (w 0x2744c38055043e 0x3c4b6800d1286 0x15664e8008801f 0x50c2aa88471076) (w 0xe644c3807b0552 0x2744c3800f01a6 0x3e4b6800d1286 0x24069ca511a75))) (q (q (w 0x2dfc69689a70237 0x3dc4c3415d8aaa 0x20d20e7c09d032f 0x241a78dd90aba) (w 0x50c63a8e091672 0x261c1cd82a903af 0x250c04e81cf11be 0x3a92007c00f001a)) (q (w 0x39120e7cdf7154e 0x10426a42158e06 0x29c4784421f809e 0x36bc4448df912ee) (w 0x380c2e48707084a 0x31644c5897f1d7e 0x283c6a885df0952 0x5240c38b7f105e))))) (q (q (q (q (w 0x15543818989069e 0x8ec7288d0c844b 0x261c4c489771e0a 0x23e442689330526) (w 0x284427542279d02 0x894004822705aa 0x261c2aa8403193a 0x2584381829304c2)) (q (w 0x1972112c943013e 0x380c33d8f3b092e 0x61c1c485df084a 0x31645718009069e) (w 0x2de46a887e70976 0x1c0c5c0898b052e 0xe6413089890192 0x17346c240c985b2))) (q (q (w 0x3260648922844f 0xd341958cf1056d 0x2f441318249070e 0x1cc1cc84a90966) (w 0x8b64448a710e06 0x225c27585ff10a5 0x90e381807316fa 0x90a124c69b159d)) (q (w 0x25fc79d8707045a 0x9841cc824912ee 0xe6434a8ccc845b 0x90c11682d88487) (w 0x89449180c900e6 0x2a22064c943130e 0xe6c6fb81cf1042 0x32446f41cf8456)))) (q (q (q (w 0x344a1800f039e 0x20fc632400d813a 0x12cc2ff8536801f 0x10401f83848193) (w 0x2dfc6a88c58839f 0x3a92112c7030292 0x22116c13501f6 0x22121cf5913d2)) (q (w 0x2b44ad42498036 0xd944438d1084df 0x2e6c3458f530936 0xa5e55d84ea84f7) (w 0x2b4c253850f1a21 0xa6634586411e9e 0x296c0048f371a31 0x2a7c3b086f30532))) (q (q (w 0x35c43c6868b0c82 0x20f216bc46b0c3a 0x3d3c00442d98d6e 0x20f43a1874714b6) (w 0x15545c686cf058a 0xa147398bf10512 0xbe637986410d16 0xa1416b86d312c1)) (q (w 0xbfc4f382f885ff 0x1a2c3208a9f1c0e 0x34c216bc94305ae 0xa24642834f0aba) (w 0x2f52144c68b0c82 0xb5c4a942f98c1e 0x250c1ce8b9a85af 0xa412d42d785ae))))))) (q (q (q (q (q (q (w 0xa14688891905ce 0x2e2416282d88053 0x1604275876305d2 0xdf41c08b71097e) (w 0x19043798d711736 0x2e6c27e82850d16 0x19043798b81094a 0x31ea174c0290d16)) (q (w 0x2e2217fc6410d16 0xa2416284810ec2 0x1a2c3208657107a 0x2e22144cd71050a) (w 0x3b9416c8a03058a 0xa24285896d0f06 0xba417f8d7119d2 0x1a2c32086f30052))) (q (q (w 0xa64a182d7050a 0x2b32144c6d519ad 0x7434586411c8e 0xa1468882e704b6) (w 0x1e0c4ad42e99232 0x126c17442ff8da6 0x1a2c7038d7105fe 0x17ec3b742e9850a)) (q (w 0xb5c01482e88603 0x167c69840299286 0x39cc01442d78e5e 0xd44a140299286) (w 0x16243748cec806b 0xba625f85ff16f6 0x15a2144c28906b1 0x314479185550c4a)))) (q (q (q (w 0x68c07843059ada 0x205c1ed854d0432 0x15ac074835f14b2 0x1e9c68640f19422) (w 0x173457488f9114a 0xf6a10cc3f10b5e 0x296426e88170a9a 0x23e42b88d0d0036)) (q (w 0x3c940048e81093a 0x86407886e90ab2 0xc144b08ccf1222 0x144c77288df1316) (w 0x112c4a983f10d22 0x8ec52c8a4c81e3 0x230c39189108433 0x3c611d80f0860b))) (q (q (w 0xcae10c85af165d 0x248c2a880f11311 0x27e2078c9771266 0xd401480f1072e) (w 0x116c5cf40299286 0x3c60068952806b 0x7342ce853309d5 0x34cc25c8c51006e)) (q (w 0x2e0450740378aaa 0x258201bc555006e 0x237c01b81cd85a2 0xa44a189f90746) (w 0xde2ec8a448053 0x283a1a1c1831265 0x84c78c43458dd2 0x10140e1434d80ee))))) (q (q (q (q (w 0x10465184da86fb 0xdc45b88a130626 0xee21c2c6410052 0xd2c1eb4391813a) (w 0x15c408a83b88697 0xecc6eb43998d0e 0xe9e368873c873b 0xf562758a510945)) (q (w 0x38a21ebc3f11b11 0x140426d43e9884e 0x103e1db88de87f7 0x3acc09780130f39) (w 0x397c1ab83591da2 0x203c3d38add06f2 0x103c4fc412f867a 0x10464d78eba881f))) (q (q (w 0x3752220c42f115d 0x177c08c875f158e 0x114621885870b1a 0x1bcc25c83390d72) (w 0xed453144798052 0xed637988df12da 0x1bcc0cf8b890709 0x1a2c320802906e2)) (q (w 0x262c2188952833f 0x1b0c6a2447f8052 0x120e30489108903 0x85c243ce2f09d5) (w 0x254c21784831222 0xa43be83010902 0x237c23f896d084a 0xcf414a4301876a)))) (q (q (q (w 0xc7454986a6852b 0x1fb456188710582 0x1d6c2cd84fb0a42 0x2eba160c73b142e) (w 0x11fe1ef83ef1dd6 0x7941148bcd08dd 0x2a4c2a58bcc8913 0x11fe2e7847f0c7a)) (q (w 0xcf423f85cb10f5 0x2cdc577447f92ee 0x8ec23f81e50442 0x35c419e892312ee) (w 0xa437987831bd2 0x120c5fe896088ff 0x205c24486370c02 0x2cb43fc8a591356))) (q (q (w 0x120e014877d12ee 0x229445882c115d1 0xfc419e8719052a 0x1b0c29286788583) (w 0x123e31d8e2f19b6 0x18043048bb712c1 0x2b741bb8263091e 0x29644d588170912)) (q (w 0x120c4bb8b2d0ff2 0xfc419e83710de6 0x2624160898b0efa 0xa4180840f08fe) (w 0x35c446f896d0cbe 0x197c160898b0efa 0x25b423f89890052 0x248c20788df0602)))))) (q (q (q (q (q (w 0x353c1e342c1881e 0x24cc1d789f88603 0x254c46f82c108ff 0x28dc12742c1876a) (w 0xcf440787a71706 0x5b4499424f8476 0x1a445a787d882db 0x126c1dac6410de6)) (q (w 0xf1a244cee30907 0x2a82180c301026e 0x4f442a43c7820e 0x128e04e8952891f) (w 0x2ee2252c5571ab9 0x84c02f44a7896a 0xb6e17082da80bf 0x1dc5a780cd1e2e))) (q (q (w 0x103c37986410d16 0x5da170c4a308d6 0x1274626800901f6 0x84c3488dcf00ee) (w 0x237c109805f05c2 0x2d3c6df82e480bf 0xb8634586410de6 0x1ccc02f8977081e)) (q (w 0x2d6448c405f91be 0x12fe5d48bca85cb 0x644307876703c5 0x125c6c384eb1316) (w 0xb9c3fc8d11139e 0x8cc12d813306ae 0x2cc7a984b50012 0xcf41f884bf1992)))) (q (q (q (w 0x1bcc6b68b4f1266 0x128c207802906e2 0x3474345864111be 0x127c35f40b38582) (w 0x2cc0018cc9096a 0xdc437986410d16 0x25dc46f840f0052 0x14a4241405f80be)) (q (w 0x103c02f89771a3a 0x17e46f87330582 0x2dc4668821d17b9 0x19043798ba9097a) (w 0x2ff423a40b38d16 0x64640e880f08ee 0x8cc577842f1221 0x229475d86a10cae))) (q (q (w 0x31c2d78e1b0322 0xc5c26384cb0a46 0xb6c0598a130012 0xed424b849f05b2) (w 0x1d943b0833d07e2 0x1e340ce89331dc6 0x35b44fc82e1169e 0x103c01483710de6)) (q (w 0x128c399846b0c3a 0x3474345864111be 0x27b423f40b38582 0x243421781f9025a) (w 0xb04014805f0166 0x17e4b088df0946 0x2ce19e823b18f1 0x1932063cad719ad))))) (q (q (q (q (w 0x1a8c368829b104a 0x193c1f98eb30016 0x2475d873d0406 0x16bc47c837706f2) (w 0x294408c81390266 0xcf42538d6913fe 0x21743fc89ab0476 0x84c3d388a50ffe)) (q (w 0x296440b8b4b1186 0x30a099c3f1165a 0x193c3e3831b00fe 0x23e405182030b72) (w 0x3a40b98107154e 0x262c11d833d0266 0x25843fc89cf1b0e 0x205c5a588c30426))) (q (q (w 0xa402f8b2d14b2 0xfc4160840f1246 0x128c4fc83af1266 0x7e44f6405f91be) (w 0xdc44888bb7085e 0x128c160805f08fe 0x17e014896111be 0x35b43748c330f19)) (q (w 0xdc43798d7f0972 0xb0430e840f0052 0x17c39984a308d6 0x464721407f9222) (w 0x35fa099c58d0672 0x4e60148371068a 0x1e343b282990601 0x11ac30e8d1d1ae2)))) (q (q (q (w 0x237c16084a30e66 0x2cc23f405f80be 0x237c491805f12ee 0x103c03f842f03f2) (w 0x17e25182c10052 0xa41b88ddb12ed 0x27f4244407f881e 0x35b2059c68b081e)) (q (w 0x17c03f80b31602 0xb5c275407f8eae 0x9e416586770692 0x1b141dc8e35080e) (w 0x3b8c392877714ce 0x238c320868b1a3a 0xa41b8807f11b6 0x128c23582c1081e))) (q (q (w 0x11243c6407f80be 0x35c41c2852f09d6 0x187420786411a3a 0x1a44251846b0582) (w 0x2b3203fc07f12ee 0x2d3c273849b1e8a 0x1fc46f840f0de6 0x1fe4bb868b0c82)) (q (w 0x23c2059c7771589 0x87476341738bb2 0x41c5e683df0dca 0x1d1401885d91b2a) (w 0x8ec1a08c2311f2 0x191420782c11246 0x35b43bb898b0862 0x24cc014833d0946))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc34888df169e 0x5ac09c407f80fe 0x103c46f807f12c2 0x290202fc05f1312) (w 0x63473583a5080a 0xe142d2407f8e56 0x3874416418d8d22 0xba471284ea8323)) (q (w 0xdc43798d7f1906 0x30fa0f1c6910052 0x1efc0b282798246 0xce435c8c151162) (w 0x68c029804110de 0x12f464f84eb09b6 0x3d642b5800901d2 0x177c31286290c56))) (q (q (w 0x2d520d1c9dd1422 0x9e44a984310f66 0x10426d854d10de 0xb24367833904c6) (w 0xa6625e80070326 0x11c26d863108c5 0x12f40258041050e 0x23e41fb83da8097)) (q (w 0x254c74f88b1103a 0x254a143c7190a9a 0x1c643db89cf1d3e 0x59409189608537) (w 0x794029829b0583 0x1ae4143863509b6 0x44c14c804b0672 0x1b8c2b585ad01d2)))) (q (q (q (w 0x12f42758a030b7e 0x78c0d18a1106e2 0x2624772898b1b56 0x1bcc38983a90aa2) (w 0x17c49986911ada 0x336c7ac404b8052 0x2774508804b0012 0x2ac145404b9266)) (q (w 0x268a055c3390a6e 0x254c38c88f907ee 0x173405586b90347 0x2403e8f590c4a) (w 0x17c0af802906e2 0x1c4c1d48d6d1b56 0x262c2a889890de6 0x1a442a084db1dca))) (q (q (w 0x17340d1407d896a 0x79416040ab8d72 0x2ac2b5863501d2 0xce435c85330536) (w 0x136c029807d0082 0x27740258541096a 0x1bcc38983a900be 0x3b944c585511312)) (q (w 0x36ac0f180290d22 0x30d42bf404b9266 0x1ba434886f3097e 0x12d4275407d8ab2) (w 0x12fc03e8a130b92 0x12c37485571c3a 0x36ac01483710de6 0x17a025c6911266))))) (q (q (q (q (w 0x2ae2aa807d839a 0x68e25e8ba909b1 0x23cc1fb81fb164d 0x15b20f1c989129a) (w 0x164c02f42879532 0x17c6d5847d0533 0x12f4143849b12da 0x2b6a143c0ab0972)) (q (w 0xbbc669843b059e 0xa2c4588b551d72 0x262c19c880f04c6 0x145c4d385330266) (w 0x167448084eb085e 0x314408c81470bbe 0x247448f82090272 0xa41b8865f0306))) (q (q (w 0x1c4c1d48dab00be 0x125400386f30d22 0x23e2099ccdf0936 0xea44a9429b87ee) (w 0xb0637986910e26 0x17c4b685930265 0x1472099c2870156 0x9ec0c1891f183e)) (q (w 0x36ac02f87770012 0x277437986911ada 0xce41fd8d5684f7 0x314460f803f0b3a) (w 0x60c48f80090272 0x36ac02f827b031a 0xa6434886f313ba 0x12c09982870156)))) (q (q (q (w 0x2ae025896d1266 0x13aa099c49d0731 0x150c2bf418d894a 0x81c0898e971176) (w 0xea402f8209162e 0x81e37986910e26 0x1ba42ab85010cdd 0x60a143c56b0ae2)) (q (w 0x692164c05f0532 0x188c4c988b10fa2 0x1ae440488150ebe 0xce44c586ad161a) (w 0x9ec08c85df1202 0x4e4628814d183e 0x23a414c891f0aaa 0xd940898f530592))) (q (q (w 0xdc429c82c1050e 0x3d643898dab0052 0x4e634886f3040e 0x17c49185930305) (w 0x25b409c8dd31b56 0xea40998f590012 0x36ac37986910e26 0x4cc79b802906e2)) (q (w 0xea402580ab1eb2 0xdc437986910e26 0x12e4998dab0052 0x38ca055c2ed17d9) (w 0x4ce621811513d2 0x8ba09cc1fb11f1 0x18ec29b80a5015e 0x31416f809a815f)))))) (q (q (q (q (q (w 0x78c01441838196 0x88c7a841a580be 0x1a2c32082e483c7 0x9ee5638e9e840f) (w 0x2bb2143c5bb1ca9 0x36a214cc7190862 0x3c3414542c187de 0x14bc3638b71054e)) (q (w 0x12c1aa802906e2 0x9d61f082748517 0x130c35c86910671 0x177c004875f183e) (w 0x1bcc2aa8d7d1a66 0x203c45889611316 0x1ddc4c584311256 0xd540178029067a))) (q (q (w 0x3d2c02f815f0096 0x1a4c1dc402f8bb2 0xdc43798af70e22 0xd5402f815f0052) (w 0xbc4a942c98096 0xf84578402f8592 0x328c1868e828597 0x1a425e84db0672)) (q (w 0x27e469d83b90012 0xdc401782630d22 0xd5402f815f0052 0x1ddc2ec8f4b0096) (w 0xbe32281b10592 0x262c21882c111f1 0xbc04e82c90eee 0x254c014805f0096)))) (q (q (q (w 0x332c258402f813a 0x14241288d210012 0x2e6c5c683b91e92 0x25a42aa86410d16) (w 0xdc4164878305fe 0xd5402f815f0052 0x13aa128c1b10096 0x126c224828b1812)) (q (w 0x2e6c34586411ea6 0x2e6c68e83b91626 0xdc412881b112ee 0xd5402f815f0052) (w 0x1a62017c02f0096 0xee4320802f0936 0xa41b88d710efe 0x57c5cd804b06aa))) (q (q (w 0x391c68841b180be 0xee415981b1092e 0x57c01483710efe 0x1a44025835500be) (w 0x96a0d8cd711736 0x125c103850516be 0x67c16282d9107a 0xd540d8878d073a)) (q (w 0x1904348802f0096 0xd4414b419f9ae2 0x242c475818a8363 0xa44c4895b129a) (w 0xbc025835500be 0x23c447583728317 0x164c4b2894b1212 0x2ec0ed82790316))))) (q (q (q (q (w 0x129420f82ed017a 0x334407280db01c2 0x1dfc3b18cd509b6 0xa9c15782ad15fa) (w 0x280c664876504c6 0xd541b8886d0cea 0x17c014804b067a 0x1a443798713005e)) (q (w 0x2ee2af80071ada 0x1acc05d84b900f9 0x1bcc0d8819f005e 0x2a7469940bb89d6) (w 0x3ac01440bd8aae 0x62a06dc04b00be 0xae42c980c103ba 0x17c336854f12c2))) (q (q (w 0x2a7c0d2898a81c3 0x167401280e10cd6 0xd4c1e9840d0b5e 0x155c2b4856d01ca) (w 0x13ac24e80bd09ba 0x12f40ac800900e6 0xee405d802f0972 0xd54014837101b6)) (q (w 0x1a4437987130096 0x22012c05f02be 0x19d414082af1cf6 0x2ec06d83b9004a) (w 0x17c0af802906e2 0x1bcc389804b06aa 0x12fc66440258d22 0x1e34436839d0a52)))) (q (q (q (w 0x35b40128d3d096a 0xbc01483710de6 0x22c465f40258d22 0x35c004880f183e) (w 0x29146998d730886 0x18342ce898b122a 0x12c02f802919aa 0x1bcc2c385df005e)) (q (w 0x136c15783908177 0x2f629985270672 0x57c1b880bb09d6 0x17c014804b06aa) (w 0x161c50786910e26 0x2f205dc6f30972 0x12c1aa815f06e2 0x1a44389805f0052))) (q (q (w 0x2f637984b90b0e 0x307c23c809d120d 0x34cc17d80d70012 0x18342ce898b148a) (w 0x2ec05e84eb19aa 0x12e450785870bbe 0x17c014804b0de6 0x17c0e686e90d22)) (q (w 0x140c68f4025804a 0x1f405dc4951a42 0x9ec6ea4025804a 0x15dc004407d8e32) (w 0x3a046c280e90ad6 0x258447c84230b9a 0x254c1f884310582 0x27e477283b91316))))))) (q (q (q (q (q (q (w 0x17c0af802906e2 0x944c4869106aa 0x13aa014c04b005e 0x320c05d8555017a) (w 0x9604e8029004a 0x359a014cd731221 0x2294063402f98de 0xd5c3ff87a710ba)) (q (w 0x10bc4f6404b87e2 0x2ee0f18ec480bf 0x24ca05ec69d1dc9 0x392c4a140c7875a) (w 0x27aa070c69d01b7 0x3961d68a390dbe 0x3d457481a706b1 0x237a0acc3f7067a))) (q (q (w 0x28643128da501ca 0x1e9c4d781591266 0xfdc45888ab103a 0x262c47c8431142e) (w 0x2f44da80e112a6 0x377a072c9890bbe 0x230c275854d00f2 0x79410286070bfa)) (q (w 0x11c423989110636 0x18a46e5418b9b5a 0xedc77a82211bea 0x67e34e88df1d12) (w 0xeb451c81131449 0x62c1ef83f11266 0x10c450b88b1103a 0x1a740cf80db0bbe)))) (q (q (q (w 0x2f404e89531316 0x292a06dc0e51312 0x62e69280e59882 0x1c3436d86df0b96) (w 0x36e06d87830d3a 0x67e4f5862f1b79 0x278c10b8aa71691 0x67c49941a5876e)) (q (w 0x2e54458880f17fa 0x1b7c4b081a51222 0x381c5a18b571286 0x3b7c4c48ef50d3a) (w 0x26d44a988df076e 0x262a0cfc0bd1316 0x1e0c38540bd817a 0x35f42df8c58834b))) (q (q (w 0xeb40808b8e834f 0x15740a3858a8363 0x78e21889ec828f 0x15547568a11034d) (w 0x326416088f0834f 0x229440780e10862 0x15042e681a71252 0x24cc2e485bf09d6)) (q (w 0x2f406d819f12a6 0xcd415e40e1936a 0x2ef417181830522 0x15b469a81b10996) (w 0xeb47328a990012 0x26d434e802501c2 0x15042e6873312be 0x16fc2758531096e))))) (q (q (q (q (w 0x2c9c4a140e18b92 0x24cc4a983f10307 0x3840f2862f1432 0x16bc4da80bd12be) (w 0x250c64c896081c3 0xfc457488a5101e 0x7ec76041b192a6 0x250c4a98b27040f)) (q (w 0x24cc1d68a3507be 0x1e403480090362 0x257c34e84db105a 0x39f400441b18b5e) (w 0x12dc07085590ac2 0x16fc27585410362 0x67c4da85cd0b92 0x36c34e81a7017a))) (q (q (w 0xcf42188af081c3 0x81c128c9430363 0x15ac4a980e907e2 0x247ac85591266) (w 0x1ce039807900d2 0x1e624d82d51091 0x3a347148287164d 0x258447c89770246)) (q (w 0x266c40b89af0d7a 0x11cc40a89cf1d3e 0x9e64bf87190862 0x9ee0f28d47040d) (w 0x250c13d829b04f1 0x1cc03c8953004a 0x26d434e81a712be 0x1a741d68c7280e7)))) (q (q (q (w 0x58e0b1842284f3 0x10c41f88961151a 0x9e449989531286 0x67c4da80e100e6) (w 0x36c0d3895f017a 0x2b9c13984ea80e7 0x26243c185cb034a 0x1e6a039c0db00e6)) (q (w 0xc60c40bd884e 0x1b7c4d08b4f1dd2 0x126c34b80250ada 0x127477440db9be6) (w 0x67e2ec8d3a81c3 0x2a46948ee10385 0x7c01180cd014e 0x8e045820f004e))) (q (q (w 0x1c9c2e280d90ad5 0x1bd42aa8402804f 0x6962738f40819b 0x9437885fb09d1) (w 0x6962e281a4834f 0x24ca13cc3c709d5 0x185c78e427b89be 0xa2e372856c850f)) (q (w 0x123a148c4431389 0x32542c442978966 0xa9e2598de68537 0x3c420c8cc830321) (w 0x273c4dc42ad8936 0x10c444a8889101e 0xace5108932855f 0x36e2160c1131265)))))) (q (q (q (q (q (w 0x2c4449942c98efa 0xb661d18cf885af 0x2bc2089c11306f9 0xfbc57682030daa) (w 0xb7e0a08dba85b7 0x24ca170c4151265 0x91c499425384a6 0xb961b38932848f)) (q (w 0x24ca174c36b1265 0xda449942ed871a 0xbee1cb893285df 0x24ca17fc36d1265) (w 0x2754499430186de 0xcd64cc8932862f 0x24ca08bc355022d 0x3f4499410f821e))) (q (q (w 0x3e607c893281fb 0x24ca080c1011265 0xd8c49941098212 0x45608a8932868b) (w 0x24ca1a8c3ab1265 0xe4c499424d849a 0xd8e1ca893286a7 0x24ca1a3c3471265)) (q (w 0x96449943498692 0xd961aa83c084b3 0xeea1b3c3550771 0xd5412d436986aa) (w 0x97e1aa825e84b7 0x24ca1b5c355083d 0x1064499436186c2 0xdbe20b893286db)))) (q (q (q (w 0x24ca1b9c9eb1265 0x2c3c499437795f6 0xe1656f893286fb 0x24ca1c6c4051265) (w 0x2eac499439197d6 0xe565d689328727 0x24ca1cbcb0b1265 0x101c499439996a6)) (q (w 0xea65e78932873b 0x24ca1d5cbc51265 0x2efc49943ad9726 0xed66188932875f) (w 0x24ca1dccc271265 0x315c49943bb90fe 0xf4e4ee89328783 0x24ca1edc7311265))) (q (q (w 0x56c49943fb9532 0x1016662893282b7 0x24ca203ccef1265 0x326c499440d9902) (w 0x10565658932881f 0x24ca20bcdb71265 0x38ec49944199a56 0x108e6ee8932883f)) (q (w 0x24ca21dcca51265 0x37b44994463909a 0x11d6720893288e3 0x24ca23cccff1265) (w 0xd5427742c38586 0x11fe6da893288fb 0x24ca241ce9d1265 0x3b3c49944899dba))))) (q (q (q (q (w 0xe961d28932891f 0x24ca22bc4571265 0x289449944979d62 0x4160828932893f) (w 0x24ca251ca331265 0xd5420e44b19c9a 0x13062608932883b 0x24ca0b7c16f1265)) (q (w 0xf6449944c39066 0x131e413893287b3 0x24ca265c3550d99 0xd546a143318662) (w 0x135e5cb8932899f 0x24ca26fcf591265 0x337c49944e394ee 0x13be51a893289cf))) (q (q (w 0x24ca233c4671265 0xd5428343d187a2 0xf361aa83cc89ef 0x24ca12ac2551265) (w 0xd5472444fd9d9a 0xa16142893289ff 0x24ca280c3551d35 0x33dc499450797c2)) (q (w 0x144e54389328a13 0x24ca28ece331265 0x3814499451f980a 0x148e59289328a43) (w 0x3732296cc611265 0xd2c499453386aa 0x151e3cf89328697 0x24ca121c2431265)))) (q (q (q (w 0x1fc499410d821a 0x4ce099893280ff 0xab22a8cc2f1265 0xb2449942ad86aa) (w 0x44e08989328593 0x1fba02fc12d00bd 0x1ed40988439087e 0x2622000c0010f3a)) (q (w 0xef44c6413195f2 0x29244c341318262 0xd5604c81310e66 0x134407380510011) (w 0x14bc29a8195093a 0x1b94373872d0516 0x11ec1468d230ee2 0x1c440398025089e))) (q (q (w 0x150431d86f10e1a 0x13ac30282730b9a 0x1463be8099034e 0x39e39683490ddd) (w 0x2bc05286c91b19 0x39c0ca843b0012 0x12742b084c909a2 0x18ec13985cd045e)) (q (w 0x325a052c6050a82 0x2be4db852f1c22 0x8bc052856d09ce 0x940ab805106ce) (w 0x1bc4386871100e6 0x17342a0863b019a 0x69c275860504e6 0x32a2028c77d0132)))))))) (q (q (q (q (q (q (w 0x25fc4a188c3194e 0x1354029892312ee 0x15b44db86b90a5e 0x1c3433d8073004a) (w 0x13ac30285410de2 0x2963be8099034e 0x1f74256823d0b85 0x16c15188611612)) (q (w 0x230c0918ca704d6 0x248c4bb897f1286 0x35d4052849112c2 0x190c3ab80510436) (w 0x1c3433d8073004a 0x18ec06685170de2 0x69c27586050a82 0x2aa028c0990efa))) (q (q (w 0x1274364809704be 0x2e1422e828b0ee2 0x1bc4039822f066e 0x9cc2e685410c76) (w 0x2640d384eb0c0a 0x25e3be84c70896 0x8ec20d8d611a19 0x248c4bb897f11f2)) (q (w 0x156405740a58922 0xdac04b80a50ada 0x1734028844b098e 0x13ac302854104e6) (w 0x943be8073034e 0x2641aa86b3130e 0x146098873311be 0x1ce1c68b730749)))) (q (q (q (w 0x130204bc06d0189 0x168c0ca40a588ae 0xf443748d4c8157 0x134c26e804307f6) (w 0x2e9c3ba40af89ce 0x34f436186950826 0x161c37486e50b12 0x2a6a073c4b90dfe)) (q (w 0x26fa098c5b91362 0x26bc14441579a76 0x13fc124419594b2 0x349403c8db10ab2) (w 0x2bd43238c7880f3 0xfc438c8431067a 0x8f62aa8a108437 0x1554699425f844a))) (q (q (w 0x155464e82738012 0x320c4bf425f84be 0x25441e589828513 0x1ae438382af119e) (w 0x136c06484430cf6 0x369c5ba8045121e 0x25042b580d70012 0x26044c281190d12)) (q (w 0x15042ff8b7b0966 0x15540668deb13b2 0xa24275428d84be 0xfc0044289851a) (w 0x2844144428d89aa 0x2adc68b42898aaa 0x276406c84ea8547 0x155436d8d330996))))) (q (q (q (q (w 0x354464540d9847a 0x13aa0a9c55b02a6 0xd2625d89d91762 0x18cc31b854d045d) (w 0x35e43a9800d0f16 0x64e0c982c7079e 0xc3441b800d045d 0x350406486cb058a)) (q (w 0x64c2d684eb1c3a 0xd242c2803f008a 0x1bec69985690012 0x15540a986db0dea) (w 0xa2432f825f1b5e 0x3646f84153847a 0x35c4ec84eb0bf2 0x36611e800709be))) (q (q (w 0x3640a98da704e5 0x54e2ad800881b3 0x3ec00481410691 0xa20c9c23d0d0e) (w 0x3cec3838895101e 0x261c4a1898b0cbe 0x1bd437d8da711be 0xa240c980d90566)) (q (w 0x34ec0048daf04be 0x54c0c980d901fe 0x64c06c8d3b01fe 0x15542b5823d0aaa) (w 0xd2c1198cf48053 0x3ac4a940d98922 0x1cf41ef80d91c6e 0x1c1c44589af0e32)))) (q (q (q (w 0x3cec4c5898912ee 0x237c4bf89871286 0x35c09b8e310ada 0x37ac4ec8b7b0232) (w 0x155411284eb019a 0x17242df85cb0b5e 0x2dd412440d98052 0x126c6a680eb89aa)) (q (w 0x159c07541538aaa 0x1c1c15780f081d7 0x261c79d89431316 0x32435c81531bd6) (w 0x15b424e8009008a 0x100c08c870301d6 0x3344ec85ff16f6 0x15542758e1d18b2))) (q (q (w 0x36401485c90b7e 0x3260c480088053 0x29c41ba86d7186d 0x1c1c608888a819b) (w 0x16bc59340d987fa 0x1e044a340eb87be 0x54e4b8891512ca 0xde20c9c6e105d1)) (q (w 0x22ba112c2690252 0x259211ec33d07de 0x5ce1f883ef02e6 0x4c2124c26b0569) (w 0x109c65d413183da 0x9a63a586b684bf 0xaa139c1071a99 0x95e12b865b05d6)))))) (q (q (q (w 0x196c1198c111311 0x1c1c44580ad0d6e 0x5cc4a5428992c2 0x21d42e6897082e7) (w 0x36447742af87e2 0xabc4a68957137a 0x164435b865b0466 0x16bc1448173015a)) (q (w 0x36c4272867b130e 0x2a9c00486e904ae 0x135426e8697096e 0x15546f989a10936) (w 0x9a417f4173801a 0x95c0b9825902de 0x12dc55380091b62 0x135437486ed09ca))) (q (q (w 0x5be24d8df31342 0x4340b9c2a9130d 0x5bc2ab84eb0d2e 0x268424d84dd0aaa) (w 0x16444b842579be6 0x205c6088965131a 0xda41c7842508e6 0x8cc078846b10ea)) (q (w 0x5dc0bd865b03ca 0x175c2ea85c90a1e 0x1bb436f85af0ac6 0x1314026821f0d2e) (w 0x135426e868d0aaa 0x13ac12b89a10936 0x1ba46f9855702de 0x2699e86)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1744443222983347055652775141621764),(2,963857191877664901),(6,193),(7,4686036011203349512252),(12,7674638256168252850309),(17,4564057203424649486019440007061637),(18,2040039),(19,1139532766213980294),(20,1843415),(23,76171514082626737076666398),(24,4685909879624235917343),(25,770029838001851637697752670233),(26,9408879910273146044591),(27,139102650605716),(29,886458763716739102561779728391),(37,309517654655852330344134361124),(40,1148541610239361144),(42,968389380887691396),(46,1724914395572043808),(47,37782141889190203077427231),(48,6383334645262242160775),(57,5172559195142638352926123196817460),(60,70126147159865124015243317),(62,38388006954214600514904086),(63,42373828151974209019683787113413877812),(65,16711688345),(66,1071984270166843558),(67,100616656429108),(68,1207024624592855044),(75,7674566190327676371077),(76,15101173908),(78,2040001),(79,16643711001),(80,26125390024826175387184786943403835493996145197060),(82,77077544220446314779017268),(85,995397782834741403),(86,16979533911),(87,1044961021591584820),(89,9408979025203304317148),(90,515045321926098099812703469702),(93,77380661308244732228640913),(94,1751935993403334700),(99,136901614182452),(100,716158662817661060),(102,8377402720568368475406257415856166),(103,1033125767164584837124),(104,17531416839961858464342022),(105,13825712261),(106,15827698258648691277843),(108,37783396443447941759533085),(109,9187509990681044263060),(112,8560325195772399239301),(114,9445872513899271258322),(115,1148544913472413903),(117,66800124974994000628342816),(120,64),(122,38388006751547119590703133),(123,15033376793),(124,84122639949876),(126,86321663205428),(128,10000425012),(129,8301971695155180470431),(130,6789185535630768283700),(132,84122639835188),(134,123708816695348),(135,86321663090740),(137,8117351106738832638004),(138,10000310324),(139,5756068780064155664437),(141,113260234948742),(144,9224385467181551575197),(147,51509674140275880401838574466934915076),(149,16980295801),(151,1072086602608110823239584227366),(152,314474552489441279634735095837),(153,120958628175924),(156,85766269313049),(163,1108007568553533587),(166,1108003719927292039),(169,9297717512285737893918),(170,7895918115861831000198),(171,120956816367750),(172,940927521831035315783253532701),(173,1121500773101920308),(174,1148536115768516765),(176,16980574295),(177,26296424243129542303293465),(179,6287802010311564384735479185162244),(181,14429659287),(182,7932946729590055813172),(183,1031440327104913561),(185,16644833494),(193,55010810828460884993998880),(194,3137893),(195,122060220588179),(197,1153060609606779090),(198,113263389155476),(199,77077138554231571340304516),(200,8560329705424642687109),(201,1112490274037334068),(202,126035128867268016761905172),(203,16644833305),(204,544759509646406076895413289100),(206,636377351706632984446465417281),(207,16979828869),(208,1153060606586691772),(209,9076843046387410567303),(210,140754468765915),(211,1153061709051338971),(212,36573843384974869593858077),(213,8302025738897511932049),(216,38385793119740276307656724),(221,6936696433976968110220),(224,1052364497245899770231578312751),(229,11363649242107862130708),(230,15034138649),(231,855785096552194183),(232,67405731727066671241920652),(234,557121078272726585324201902213),(235,968375087236645017),(241,38388006751547119590703126),(244,8486529181490973843486),(247,84625951183758698876117000),(249,66498484090639526938181777),(259,702640711069343769),(266,139102650818719),(268,126038633730647414276530217),(269,314474552784620701765276704800),(271,114362363994247),(274,11437229051169969790983),(275,15100780691),(278,869295344135118995),(282,9298271529816292950212),(283,828750302635163782),(286,19647332212729982784610326),(289,120957353115700),(290,140202833617056),(291,95119098552372),(292,314474552710815711071929016361),(294,92919806599220),(295,1072087509819083444718221467677),(296,55010810558227314360188948),(297,95118829854772),(298,9335083923479846879284),(299,1031440327104471092),(300,125905155432500),(301,774711505958502453),(303,7261357684283166105865730734260265),(304,139103321989303),(308,1031445824864387225),(311,1139533865389334624),(313,125908175528089),(314,2068966730215651793863039443591174),(316,119860593139865),(317,846777896961876020),(321,7010591510958125006983),(322,127008962437172),(323,77076658808251026444042385),(325,16845930644),(326,7674737355151666987140),(328,11437553313092724842518),(330,130868618329269356340879401),(331,118211392823449),(332,4686035998006323896349),(333,8191322751509248131204),(337,9076766472547482501255),(338,89464347790445215033270289),(339,968387732492722311),(341,711654512695975969),(342,8560320695473454391349),(344,9408970008105223291046),(345,123709487816756),(346,38388006895667805359087654),(351,1139528906781696021),(352,10537312308),(353,9076622339214444511284),(356,9408961009154117541940),(357,19647332230744382502076436),(360,15033098265),(362,15369773275),(363,1121500773102043188),(364,75264708893351529837396103),(365,37782510824075525559132180),(366,12819341489),(367,127008022667399),(368,103915459944500),(370,846777896962129972),(372,828760198978109492),(374,828757449729155124),(375,846777896961998900),(378,122060220588185),(380,77077101530108795473338518),(381,136901614297140),(383,846774597487591476),(384,846777896022474804),(385,3542193746400837730332),(386,101165337657360),(388,7563885733583007129735),(389,9445746396065931976861),(394,68009641311112967805321352),(395,56825417196149820548546612),(404,2361444477154332344336),(405,126035128849273409461723177),(406,4686036004055584063548),(407,8523251547150365376678),(408,139103523020852),(410,6936804526965497307188),(411,105564995911824),(412,1071984270166769830),(416,29318849481636657039179805),(417,8412152194057900466201),(418,103916265185332),(419,12282388532),(421,103365100068916),(422,1121496923200757905),(424,101716168220724),(425,101717107875892),(430,31133566345106709893292054),(432,103916265316404),(433,101717107744820),(434,9150449853404493840437),(435,7084382990302365024309),(436,9150449853405433495605),(437,1135012671898484789),(438,139100905775156),(439,139100905906228),(441,120960373170228),(443,846777897297674292),(446,1121499673590530100),(450,74355727132364972410175540),(454,103915527053364),(456,1148518520964980788),(457,115461875507252),(458,118210654576692),(459,828760199582089268),(460,623979815286658157105034461236),(462,139100905914420),(466,9408623198495705374772),(467,1711436584522055740),(468,9408668240540165390388),(469,9076626847213594787892),(470,6789203547829985910836),(471,8449437545956878884916),(474,139102315061300),(476,968361341596360756),(477,68915560921586090655162420),(480,614076294861622585172696399924),(481,10537312390),(482,8449617709735532109977),(483,13758603417),(484,5172623584951930333804486771073181),(486,4787215711312213236697871265628213),(489,14093951028),(490,981897979001733253),(491,11363757335096324431892),(492,9408979025199143247924),(493,828760199649271860),(500,4611978784842451255318),(501,1711436584052023325),(505,11806208965891655467037),(506,37783433323410446352719904),(509,10000318516),(511,31133566376633007601950745),(512,1153045214430617760),(514,4624854908890749959165362425724980),(515,828750302635139124),(516,96725429056282854917668884),(517,114859759342613973703311405),(518,120960708747316),(519,136903627366452),(520,15385147566806989807669),(522,8449437548707335872564),(523,968358592548855860),(524,8449437545957482864692),(525,13134545706772720951337),(526,7084410015748688412725),(527,1153058408234164276),(528,77078282130749906077515828),(529,68915560921577844452261940),(538,2140043014223769698320),(542,1720444882952609823),(544,19647258425752038678978582),(546,38388006895661207014055961),(547,37782658519626953905217568),(548,1139538264443338957),(550,9187491959239500570760),(552,4990005140191114650248081272397877),(554,140200551833772),(555,77076068480920418014887988),(559,9408965512752537133215),(560,139104932602039),(561,14429495348),(562,1144019871287656606),(563,74356022284786945529905204),(564,140204444491960),(566,8523251546600273862791),(568,120960708714548),(570,1121523861571182644),(572,6789122479187865673780),(574,864795044049289269),(575,9076653868810956357684),(576,9445881510652964102334),(577,9408663727593414115380),(578,628947897159989211547749826710),(579,9445746397715870892192),(580,76775866172376164510892084),(581,828750303037956231),(582,9445881518899636953303),(583,5608481308422950846488),(585,178125984538633),(587,47153752236140336288874524),(591,1112492474402766900),(593,846777895552704564),(594,14698127508),(595,1148544912465322129),(600,1153058409375014964),(607,9076843046387410665607),(608,1040435979809529908),(609,55617155432282649463857204),(611,140754199961652),(613,5756068781163868618805),(615,614076294640225621443714646069),(619,846777896962039860),(623,14765154356),(624,9887819639268466335748),(625,9408663729242681434164),(627,13154541620),(628,9445881518899636977883),(631,103366442246196),(632,37783433336941040001228877),(634,4021840609816753848364),(635,8449626711985977663541),(636,140202430685341),(638,86321663098932),(639,702645114753835061),(640,3164365419753325190078576009142301),(643,123709756219444),(644,76472859846120726573711412),(646,93394205601230858849075253),(648,113945944534679554819080245),(649,7932928714642998607924),(650,8322490455),(652,13208337187768711651407),(653,314474553374930043264500744252),(654,950360687451996212),(655,824251650474549300),(656,100616321048628),(657,1121531562716225588),(661,67103315912816914783772817),(662,63777921358638847949439028),(665,5030513005692728290866910381350965),(675,6789090952890425581620),(680,120960373202996),(681,11363649242107862032389),(690,1139548160517578940),(702,933445176853336177676560818217),(708,122060220711062),(711,140202162249863),(716,9408965508355497320620),(723,9076816020391130185906),(731,11474167580812160262173),(734,19647258425752038611853334),(744,1013431975707672733),(749,9445872513899338244253),(757,106389051208812818512216095),(762,702640713217089569),(783,9408771818932743168154),(807,250093206785087918140614320157),(808,1139547610292166844),(809,14094442994028134785086),(824,5829873724570430832665),(834,8412539540466071183465),(835,14765203589),(836,120960239321221),(852,4575283464424686755886),(858,1400689311288639550),(896,8523224525002509590663),(911,765085332285319236583472726060),(913,101165741318289),(916,105562780344361),(924,2576123542324171682469133957726216),(927,3137845),(934,968374535534575763),(948,8264852992934283845665),(949,2576106208444534829790038247866390),(952,1153061708313116862),(953,14093884498192089202719),(956,1040449725516931225),(960,123709488029855),(969,9482761497898582278336),(971,218254266122244),(972,1860020734655873062),(974,222652312633348),(976,11806479192864413949969),(977,15385147558008749203476),(978,3514653),(979,3547445),(980,549700692219197856098387468438),(984,216057927548972),(989,10367538570177045381128),(990,3514649),(992,828750302635253896),(993,11437445230550093045801),(996,10268876852),(999,7647018130938571280943393435738153),(1000,3547423),(1002,4686036011203080978492),(1005,136904567349432),(1010,3547433),(1012,89464975227449398050234376),(1013,217707194990636),(1015,222105241501740),(1016,224854020571180),(1017,93089317490890625937285126),(1021,37781330218940160975093792),(1031,3547447),(1032,609136019573626447386241253544),(1033,3252549),(1036,8301904129062719258757),(1038,3547457),(1044,828750302635163781),(1045,3318087),(1048,711647910324084761),(1053,101165338640517),(1056,828750302635278483),(1057,828754151395762311),(1058,4464580475937112850464),(1059,968375085223272584),(1061,126034354072493372836585513),(1064,3514721),(1068,3416421),(1070,3481957),(1071,3984960646211910934569),(1075,3481959),(1077,13909417040410885677094),(1079,864777999537676313),(1081,77380661420849021262217422),(1082,1134992872366907445),(1083,4685968444011913281567),(1084,79169199546393),(1088,15237452002731508555814),(1089,15385071003414905503780),(1090,17531453724441157293981700),(1094,74356280566225577106915463),(1100,4686035992508094652447),(1102,1445725307562344510),(1103,1148541615004664012),(1107,5192923331756370241040753789149225),(1108,140202833862860),(1127,4686036011203483729982),(1128,1121498015665127448),(1153,4685909879623765975069),(1165,4686035998006323879967),(1168,11806208974137992618001),(1171,9298280511169976664088),(1173,11437553318590417354790),(1175,140752589529248),(1176,9445872501804442026144),(1178,55616491349509744580001820),(1226,1008923976489967670),(1231,6383316631413488566420),(1232,10268852361),(1233,314473646274561299195126587417),(1237,3383607),(1238,14093884498192760234015),(1239,3416445),(1245,115463853326531619520241686),(1248,16846127252),(1249,1153060609539670164),(1250,1396149973036736534),(1252,1153045214363123871),(1254,1148536116573626521),(1255,3383679),(1259,87421443301508),(1260,123709488226454),(1263,11363757328498918924313),(1264,1148557009912430812),(1268,14765301893),(1271,96718751479049958212427805),(1273,1148557009912299708),(1278,140204713124072),(1279,990879889623294100),(1280,9408668240539762811030),(1282,9408668240540568117398),(1283,1062975421309026473),(1284,115758484614792717451845673),(1286,15348127970173423058976),(1287,127008023134358),(1290,122060220391559),(1291,14093884498192558989367),(1293,3137857),(1295,725165861937610782),(1297,84122639171612),(1299,1387138925356941332),(1300,1153060608666992819),(1301,38385793097219529056239648),(1302,3320765255823988736044),(1303,140754200223928),(1304,140752589136017),(1309,118210855846020),(1311,9076626847213796114495),(1313,4464580473187998277652),(1314,14765711508),(1315,9408695262688423854230),(1316,1135044010664624276),(1319,121510666289309),(1320,14832746653),(1322,127557107761288),(1323,105015844151461),(1324,3416373),(1325,1126035161940942995),(1326,1711436584052072507),(1327,13758603411),(1330,19647258416744840498020384),(1332,8458398706495535807934369781587988),(1334,4464580475937247166496),(1335,36573843258876828940754973),(1336,3383655),(1337,1720444883154198590),(1338,950360688727212182),(1341,140204712927420),(1344,118207768879236),(1345,51509329277412593564895366843241381892),(1346,703187724824897537175839735820),(1349,100615582834820),(1351,3121461),(1354,37783433282875301464260644),(1355,37783433282875301464145940),(1357,14020097521897922011165),(1360,13758603412),(1361,125909249368228),(1362,84122639843460),(1363,10268876934),(1364,720660063086346385),(1365,869295893421146257),(1366,36573843430036155776032809),(1368,38385793119740276106379296),(1369,38388006873149807692054560),(1370,828750302903738501),(1372,14161658060),(1374,86321663197318),(1376,711652310518341665),(1379,3137847),(1382,9298203974172413624516),(1386,1387141674270367780),(1389,4095636594410358423596),(1390,1396149973036736550),(1392,89464348029142593159110694),(1394,11437553318590417379366),(1396,1711437685778513980),(1398,4612235510912603635741),(1400,19647332235247982129446932),(1401,1139547610292166804),(1402,37783433354935644885319712),(1404,139104932864148),(1409,141304358969468),(1410,141303955308668),(1411,127557309071495),(1414,15237582613718174720022),(1418,1148541613997547677),(1420,1720444882952634419),(1421,11437274089914821238809),(1422,77380661434359820144066734),(1423,139644487065687),(1424,11437445226701668032534),(1425,2250741493063529701382),(1427,38388006873149807557795872),(1428,631424986385772028161695146137),(1430,11363649245956488470569),(1431,126035128835757662777286697),(1432,15790975927630359339028),(1433,100615985537171),(1434,136904567087257),(1438,8191075032088595030158),(1439,11437274089915827929119),(1440,309514328670826706480123846678),(1442,135254830145686),(1445,11806353092076122742801),(1446,7084252354570109820981),(1448,136901614051380),(1451,136904768676024),(1453,1153060608466002139),(1454,11806479192865219412000),(1456,14430011540),(1457,11806479192864883712025),(1458,8154032906459895627836),(1459,14093884496542821785631),(1460,9187302805307445731481),(1461,14094114949),(1463,122060220457095),(1472,118209782145156),(1473,130870057143776410199203876),(1475,9076694401758298259591),(1477,38387490413869084560539692),(1484,933438225492970886117168898080),(1486,71937838568131166416920721),(1488,8301958157414907936913),(1490,13134969046789176180772),(1497,125352446599209),(1498,136903627776207),(1499,100066162040855),(1501,38388006873161902521286687),(1502,1135012671898640540),(1505,886461786031288140784654999584),(1507,1148554809277931677),(1508,31133566403653505653219348),(1510,79169199677481),(1512,13208413748962578186278),(1513,864788446912512165),(1515,7674566198024459092103),(1518,6494006103054195196039),(1519,9445881518900173586611),(1521,37782916774043986040168465),(1522,1720444885033402430),(1523,14093884498192089227295),(1524,9297978754048064987190),(1527,125355601207437),(1530,14093426709),(1531,14093884489946221633567),(1532,38387859353240413409640479),(1533,59152755433121046056936124568792580132),(1534,11437373174605322559519),(1535,11437801028665221750815),(1536,824242854582960260),(1539,126451958227045),(1540,16980336836),(1541,1013411081765462164),(1542,828750302903738504),(1543,93997782959210404992327709),(1552,1108005919286091926),(1553,139098488815644),(1554,950363987329343654),(1556,63475357754257671850197139),(1557,140202699579596),(1558,1026918033095172228),(1563,108202698242201285109932073),(1564,108202698242202934377373737),(1565,14093884489946423025695),(1566,936862535100989575),(1568,16980263117),(1570,1004420928229703839),(1571,122609976574111),(1573,7084369465202650300469),(1576,15503966423),(1577,9445872502354197823694),(1580,119861197504711),(1581,1607818055877165076),(1583,1108003719927685279),(1587,11363757329598631878676),(1588,1711436584051941421),(1589,127008492937366),(1590,544994935452770372),(1591,9298163434072474353694),(1592,19647332235249081842434080),(1595,10920940888539839766533),(1598,14429167637),(1599,11806488233050628382752),(1602,108312969494662),(1603,11806479192865621934111),(1604,140202162446495),(1606,999917325447741572),(1607,11437229051169768464409),(1609,9298167939327006572692),(1614,118211594346631),(1616,9371954918371362455710),(1621,14905261980171404451857),(1623,14094540948),(1627,2941239),(1629,886396201694690895436865437737),(1630,38387195225417763256680495),(1632,11400231966485950660616),(1639,38388006850631809420746777),(1642,140202431144134),(1644,255035295425001063863829135382),(1648,10201538647),(1649,106389051217826614702506001),(1653,1035950524204638342),(1656,123708883902597),(1657,1139547610023387289),(1660,74355727132375417971966087),(1661,13135149190774271000644),(1662,999917328870596761),(1665,136905708314808),(1667,828749752879423623),(1668,828746454007996425),(1669,828750302635262087),(1673,52896666541324006669254792),(1674,100615985488004),(1675,135254360244374),(1677,9445746396616359247902),(1680,14765711556),(1682,15369732306),(1683,1035925232349929606),(1686,118210789040263),(1687,74355727132375418374512679),(1689,14765670533),(1692,5152341173534926836467689682354326),(1693,14765236357),(1695,140202162249881),(1700,1040449725516660871),(1701,27918278760),(1702,15369650324),(1704,1108009218089869462),(1706,9445881514501254660255),(1708,8449613206687204286623),(1709,1143998427991883804),(1714,1108003719927685270),(1716,716156463458975889),(1719,11806208975237504294929),(1722,1148554809277931665),(1723,1108007568553951367),(1725,11806353092075787255839),(1726,136904097628375),(1728,93695551342177160307925014),(1729,136904566931604),(1732,1387141674270367764),(1735,11363487112521276694548),(1736,1013431975908999325),(1737,16980304077),(1738,139102315061401),(1739,139102650605721),(1741,1044953324808372359),(1742,1153060607593439420),(1743,118211392823431),(1744,1044962120297414791),(1746,11806208975238779346969),(1751,15369732311),(1752,15369732244),(1753,136904298659964),(1757,15503909014),(1761,1013430876330262687),(1762,11806488200064943972400),(1763,9408852908469007302810),(1768,1135030266232430748),(1769,136904567292102),(1770,11437553318590417379350),(1772,127008022667411),(1776,14130777965446639697951),(1777,1044962121103302792),(1778,11806353092076257116189),(1780,1153058410314539060),(1781,17114521807),(1783,9076622340864584368191),(1785,15369183379),(1788,7932955736241568268438),(1789,140204713124024),(1790,314473343821745462803484106781),(1791,139103322128580),(1792,1135044011872788705),(1793,4686036011203080994878),(1797,1751935993403244575),(1798,9408663734191356371094),(1799,11806479192865823432736),(1801,15101305041),(1802,139104932864184),(1803,96718677692073663508422681),(1804,7261830578286269596025549368918022),(1805,711647912471830561),(1806,15101280465),(1807,96718751479049957876768785),(1809,14020088513049064284205),(1811,15385147558008279416877),(1813,37783396443433098956496925),(1814,38388006873149805678551069),(1815,1153045214564819104),(1816,15369691284),(1822,77077802650515278864507046),(1831,138003474841748),(1834,38386900045993434027507756),(1837,19647332235249081842401300),(1838,9408969982265693298838),(1841,13208422760010325221414),(1843,123709689569425),(1844,1144031963700273247),(1845,9408965504507206557855),(1850,1139538264442871961),(1852,9335088447419096809500),(1855,74357276821027540949966995),(1856,15100780677),(1858,5172583969358076896419974768468118),(1859,8486529194685113376822),(1861,440756830163169145189180882972),(1863,55617340012335922936791142),(1864,93091014645392451370721300),(1865,67704494910301063121977368),(1872,59847953106111429574983815),(1873,9408695262138332397718),(1875,1783461190794838047),(1876,1035923583082487951),(1878,136904097587398),(1879,7010591510957722427527),(1884,38386863053417298511839264),(1887,126455112474729),(1892,5608458752490387791896),(1893,105015642783903),(1897,15033376855),(1898,6789226074075533926550),(1899,1013432526336262303),(1900,8301863596116719902868),(1904,123709890871453),(1906,140204444549345),(1907,136901546721376),(1910,9335097462319295946960),(1911,74356280539203979342659716),(1912,8523220018653901873302),(1913,968361341327933585),(1916,102266461036689),(1917,74357719601440902302277839),(1918,968375087236694163),(1919,140754200477925),(1921,1819515276245696551),(1925,8264843959344669401113),(1927,7748194942240954539450896461865004),(1929,140754198904856),(1930,120959433679001),(1931,515041091128496350622567727240),(1937,127008023027895),(1939,1013431976714248337),(1942,1029997548557217048855180664870),(1943,702645111263600673),(1945,77379554490089513927573649),(1948,9371981942711529709673),(1949,126459139006569),(1950,1139547611433074913),(1953,125908041408665),(1955,8302034753246746378385),(1956,16980353230),(1957,16979828883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728004 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaac445819512e1 0x261c43a8a6d0e0e 0x3c5c30d878b1c5e 0x5c42128ecb08aa) (w 0x13140268b87071e 0x250a0cac46b01d2 0x21d40ca89871486 0x1abc35580f101d2)) (q (w 0x36c41e68f150d42 0x87c12b84f704d2 0x1a340b784eb098a 0x137426a867b0d2e) (w 0x1bb436f849b1e86 0x26842aa85570dd2 0x140c2ee416f9be6 0x87e34b8986832b))) (q (q (w 0x5bc70e8195055a 0x141435b42578aae 0x126c5518a070496 0x261a134c16f0dd2) (w 0x155412b810701b6 0x1494275425784d2 0x248c1f88b4a84d3 0x1c1c44a881d01e2)) (q (w 0xa242c888bc8513 0x2b3433d898912da 0x126c28184eb0a86 0x5bc70e85550dd2) (w 0x1e8a144c2570aae 0x23e4154c3fd0b72 0x26244b687071116 0x3c54074867b055f)))) (q (q (q (w 0x126c1448db1055a 0x95c2ab816f1c3a 0x1364282826884af 0x1ba424d869b140e) (w 0x5bc6f989a10aae 0x136422482688513 0x4ac4c342698dd2 0x95c13486970aaa)) (q (w 0x155c0b789a10936 0x5ca12bc2891be6 0xa2412b87c901b6 0x155c2aa816f1c3a) (w 0x153c0958dd081b7 0xaa44b2416f8a06 0xaba0b9c95b11e2 0x5bc26a84b71e92))) (q (q (w 0x387461e84ea82df 0x349424d82d50b92 0x2dac6f9800900ce 0x150c61e425781b6) (w 0x3d24769817284d3 0x5bc383888b04d2 0x36820b7c06701d2 0x16740ca41738d1a)) (q (w 0xa9c2c484d51e92 0x9a603381410976 0x5be1348ebf02dd 0xaf2144c3b11555) (w 0x26a060c17d0182 0x3be415c80c30496 0x5c40ed846507ba 0x1e441b584e90182))))) (q (q (q (q (w 0x168c2d086eb0512 0x153c11a8acd0b3a 0x654026804f0092 0x3d0c26c8dd10a06) (w 0x5bc34d83c51cea 0x5cc6a683930e0a 0x2412b826900ce 0x9cc6928b6b1be6)) (q (w 0x4c2027c49b01b6 0x2634489898f1cd2 0x3bfc274896f11f6 0x7b42f38a0c8137) (w 0x23ec4c689130552 0x67407840c192de 0x5c40ed809b0182 0x26a060c96101d2))) (q (q (w 0x340c5558d070f22 0x8d42ce85a30182 0x1247a4854f09d6 0xe4c2668525009a) (w 0x19c0b985af1a9a 0x37cc004825704d2 0x13c24d827316d6 0x36c69285030a72)) (q (w 0x12410f84d88093 0x37cc004804f00ce 0x12624d80db16d6 0x13c024821f09b9) (w 0x126c6f9800900ce 0x9ba024c0db16d6 0x134446404f8b96 0x9ac3dd81648137)))) (q (q (q (w 0x40400440c18246 0xf6206dce3108c6 0xd94160413185f6 0x1b943738caf140a) (w 0x5ce12982fe82df 0x676308860b04f1 0x7ca10fc5ed0879 0x4b411e41f38bae)) (q (w 0x10dc02e4235885e 0x1bc4059405d97ce 0x58e0b181e28167 0x3420f1c6f70a45) (w 0xb3456a403d807a 0x2b7401c89c481a3 0x9a636a8e268497 0x1c5c3688cfb0ea5))) (q (q (w 0x9e63038f3284e7 0x14b2144c5291df5 0x1f241b989e91516 0x7ac11a42a78a42) (w 0x2c7423e8750846b 0x9ec00442ad8e4a 0xd1c76a838d0946 0x147a157c3531d5e)) (q (w 0xabe1578d15021e 0x25b44c4820916b9 0xe1a15cc95311be 0xaf61a386fd08ae) (w 0x2eea175c01b16c1 0x10c428843498b5e 0xd9637682ee86ab 0x16321b5cdd90011)))))) (q (q (q (q (q (w 0x5040bd804306ca 0x5fc00e80088087 0x19449143659a16 0xdd6024893e80cb) (w 0x1d021bcc1071815 0x248a1c7c3fd0b72 0x1e9c51342bb8576 0x364c0138c588727)) (q (w 0x33a013c4bb0aaa 0xec612580cf8026 0xe321dec6b51389 0xd4c1a3838704ee) (w 0xb14051828e878b 0x117430a852b03c2 0xc4c3c8876c8147 0x5be2eb816f0226))) (q (q (w 0x13e45ce86c907a9 0x185c52881d08797 0xf3617d846883a3 0xc5406585450319) (w 0xc342d58598831b 0x6f40cc88a9058a 0x1c05f854b0226 0x13aa05fc2c10b9a)) (q (w 0xc3429b85990e56 0x23c04888a90666 0xb040c680bf018a 0x116022804d007e) (w 0x119a026c4790011 0x3e405fc6fd06c6 0x11ac0438009026a 0xa3a043c8df09c6)))) (q (q (q (w 0x1bf416184831086 0x4d4026418d86c6 0x7ac45b818d027e 0xd8c1c881e503fe) (w 0x2a2a026c08711be 0x288c0bf818d8a8e 0x794026819986c6 0x10449a42c591be)) (q (w 0xb141618483051e 0x237c1b18087009a 0x3aa2026c6fd03ca 0x78423f8087814e) (w 0x239c745860908ba 0x7941a38371040e 0x7ec0f886fd0eae 0x3a144884207809a))) (q (q (w 0x1340f88207068e 0xbb407e8008858b 0xe2c1d4845704fa 0x81c162835308fe) (w 0x5ba103c6fd068e 0x25bc275826f0122 0xb5c143847f0146 0x242c22e8e0d05f2)) (q (w 0xd1c10388f3117e 0x57c37e81e508d6 0x7ec0f88209040a 0x1b406140a3809a) (w 0x52c693828f014e 0x1dc2061cd150116 0x43c1e5830d0f22 0x1bf41a3838705f6))))) (q (q (q (q (w 0xe340b9416f88ba 0x7440b78207874a 0xe1c17d896f04de 0x117437e83470186) (w 0x53c68a808b021e 0xd4c1e283348187 0x242c68a845d0186 0x30e37e88f3117e)) (q (w 0xd4c1e283350011 0x81a0b7c45d0dfa 0x18246aa84870d92 0x75419b41d1821e) (w 0xe9420280b10632 0xbfc129801d04b2 0x6d40d54207821e 0x2c418c861f066e))) (q (q (w 0x2c63b08207071a 0xe3404985cd0385 0x43c058845f074a 0x18241e481d108d6) (w 0x1b4461409383ca 0x70c1b084990056 0x24c2758ee1012a 0x43c0b783470702)) (q (w 0x52c0a280090792 0x28c06186090dfa 0x81410481f103f6 0x117423581e5009a) (w 0xeec0ea88c28057 0x204420c831103be 0x24087802b070e 0x11740a5814502de)))) (q (q (q (w 0x30c37e83470c12 0x8240f881fb0146 0x11ac0f2804d040a 0x13ac3028f468057) (w 0x37c0718ba11b8e 0x114002800902aa 0xf6c13b82bc800b 0x173400283530582)) (q (w 0x20c4159846b068e 0x7ec05180c30056 0x57c102820903e2 0x23e423581e5009a) (w 0x237a002c04d03f6 0x393c735402b8272 0x399c01185cd0226 0x1824461807f0116))) (q (q (w 0x13041a3846d09fa 0x237c102846b08ba 0x11b40a280090056 0x7941a3813b08ba) (w 0x7c44884023800a 0x13646f8023008b 0x41c01a83650209 0x7941a3804d06c6)) (q (w 0x267c180404d800a 0xdfc22d8455071a 0x6ec5f7830080ff 0xa141a38035071a) (w 0x13aa049c0d7014a 0x1cac15884b50ba2 0x3b2446640958eea 0x18142758ba110de))))))) (q (q (q (q (q (q (w 0xe3436280950bf6 0x24c1c0840505c2 0x4d406f80a500fe 0x11ac1a3804d01ae) (w 0x1414286fd03ca 0x7ac466404d8046 0x19c4465407f83f6 0x7ac0cc407f80fe)) (q (w 0x8c026807f03ca 0x7fc23c88b68127 0x1fc0f284970012 0xd8c38081350126) (w 0xd1c1b8804d00fe 0x8e01180050eae 0x2b0448581f111b1 0x1fe104896c809b))) (q (q (w 0xf6a049c8df0046 0xd1c0498363006a 0x7e44734035800a 0x7ac47940938406) (w 0x57c1c880931d26 0xd4011875706e2 0x3cbc78588d8812b 0x8e0118035012a)) (q (w 0x13f40c481730011 0x18240ee87a9071a 0xd1c22e846d1de2 0x7c40f280231222) (w 0xd601588df000a 0x22cc1438a4f00e5 0x66c46c848f0416 0x1ce02681e505f2)))) (q (q (q (w 0xc5c004810f03e5 0x22fc143808f09d6 0xe3403982050412 0x11b477882f9074a) (w 0xac01a804d08ba 0x1401181e5068e 0x11ac01180bf006b 0x42407c80088047)) (q (w 0xd41b187010046 0x22da002c347000a 0x239c00481ff00d6 0x2403588b48047) (w 0x4d401181eb03ea 0x7940bc8d0b02fe 0x3b62011c3630f92 0x8e1b180230f92))) (q (q (w 0xd1c0e783971d95 0x1ce0f28178806b 0x634011810706c6 0x41c0f2817f06c6) (w 0x1da2011c3630046 0x2423c80959c36 0x79409d813f026a 0x23ca051c02306c6)) (q (w 0x4142fa88bf03fe 0x1ac00e81930586 0xd8c0f2810902ea 0x22035c0a30046) (w 0x5d429680351852 0x122201ac363020e 0x1dc0ba40a58dee 0x7fc45f83630163))))) (q (q (q (q (w 0x28c035803511e6 0x1f24011846b03ca 0x288a01ac0231216 0x28c01a80730406) (w 0x41c058403586c6 0x7ac0fc809511e6 0x8c0518035038a 0x237c011c1e506c6)) (q (w 0x2422035c1f1006b 0x8c46682b30b2a 0x52c141406b80d6 0x15bc0c98459190a) (w 0x173416083db1666 0x1ce03586df068e 0xba41c2814b0485 0x1ac1a385cd0582))) (q (q (w 0x82445f406b80e6 0x82c46c40739166 0x1fc46f4095840a 0x2f72035c06b0046) (w 0x23c004837d14ae 0x114c08780fd071a 0x2941c583ab1d96 0xd1c4b786f705ae)) (q (w 0x2f74616837c80ff 0xe3420a808f00c2 0xeac765810f091e 0x1bdc16b80a50716) (w 0xd1c03f820911c2 0x1ac0cd800503ca 0x8c04a8073009a 0x74689838680c3)))) (q (q (q (w 0xba40458ecb071a 0x1bdc00ec39705de 0xd1c470848f0012 0x43c00e407f8336) (w 0x8244b78d150dee 0x1840a5814500fe 0xd1c026809500e6 0x76035802303ca)) (q (w 0x3454053854d0031 0xeec0624019860e 0xabc08783af0116 0x1b6c0908d151cce) (w 0x29c00c8387184a 0xf6a00cc34708b2 0x740228019068e 0x6601188df03ca))) (q (q (w 0x6600c88790069 0x2314026c2c10149 0x640358005040a 0x18402688e080c3) (w 0x640358023000a 0x2f4c2a680ca809b 0x24020804704fa 0x3f408781e508d6)) (q (w 0xe2c1d5838d06fa 0x141a386f7014a 0x261c0268019003a 0x8c46f813900d6) (w 0x7605688f08033 0x53c6fc808703c1 0xae011802a808f 0xac16082550661)))))) (q (q (q (q (q (w 0x180c023404d868e 0x261c05689611186 0x11e765834708da 0xf040df80210191) (w 0x174c1b684fd0a12 0x794235804d008e 0x6417d83530046 0x860158035040a)) (q (w 0x8e0ef837f03b5 0x3145eb806d0011 0x9e401181890366 0x8e2a686070152) (w 0x6240ec80970011 0x24418484fd037a 0x8c77084eb0c72 0xac0f2854d0616))) (q (q (w 0x8400c82fb0f16 0x814461846b000a 0xd4104896d006a 0x140228034800b) (w 0x15540138586800b 0x863818dee8033 0xc22011c77d034d 0x1bec246402b841e)) (q (w 0x11608883d4806b 0xb62023c61101cd 0xfc4261404d8dee 0x1ae06e8e7e80c3) (w 0x2ea036c19b0a01 0x7ac6fe40738446 0x21e00682a680ff 0x1c54045c3b71245)))) (q (q (q (w 0x2461238922811f 0x248a04ac69d1245 0x1a5449140978d36 0x2961d089228147) (w 0x248a053c3b31245 0x1ec491407580ea 0x1be037892280f7 0x248a034c0691245)) (q (w 0xe7c49140a9849a 0x2ee1a989228163 0x248a05fc2771245 0x9fc49140c38502) (w 0x32613e8922818b 0x248a065c3511245 0xadc49140c7818e 0x376149828e81af))) (q (q (w 0x96a06fc29304b9 0xa4c1df40e38526 0x3e6149869e81cf 0xda207ec29306cd) (w 0xb9c07141058526 0x1362071c6590caa 0x1244a7410980f6 0x44637e898a821f)) (q (w 0x44e37e8bdf070d 0x4e61a3836309ad 0x4fe058807b0575 0x2062001c00301c1) (w 0x30040be40e180de 0x19400441458f82 0xa4449e414b828a 0x220aac1190286))))) (q (q (q (q (w 0x31620b7c46309ce 0x345c321834f0b4e 0x2e04791858b0012 0x3274381849d092a) (w 0x171c0c741738aaa 0x5d66f580d319aa 0x1a0c1f8832b1a95 0x291c22d80dc8313)) (q (w 0x246ec834f1dfa 0x5ec038807b00ce 0x10bc536418d8286 0x64e2178e5a831f) (w 0x220cccb6f01b9 0x1363768559009a 0xe645de80dd070d 0xd8c1a3813919f2))) (q (q (w 0x69e3e4800d0dfa 0x29c445283a7186d 0xce20d5c7f90f4e 0x345a0d9c4bd0186) (w 0x1c4a0dac4bb007e 0x5ba0ddc095018e 0x554485416f82e6 0x1de40628a7482ab)) (q (w 0x21aa0b9c0b10286 0x6f613587cf0bbe 0x220dfc8290289 0x2e2a0e1ceef1a5a) (w 0x2bd42dd85b30d4a 0x1c4a0e8c9a31566 0x36c0b741d5812a 0x7520b7c555193a)))) (q (q (q (w 0x1ba407141d9814a 0xdc7a58abc81c7 0x7e00f82ea806f 0x3bf41c4830f01b9) (w 0x7620edc34f0292 0x5451341df8dee 0x38c2b44015802e 0x192a00bc6970936)) (q (w 0xca2071c6a5047e 0x221457082a100ae 0xfe41f387f301da 0x2cb411d81cb1706) (w 0xcf43d385530fca 0x72e11980d680af 0x7860a08a3b0b19 0xd7a0f9c3250fd1))) (q (q (w 0x218c3d3884b17ea 0x1f0a102c23b10d2 0x260c4a389150886 0x3840a542079322) (w 0x386115822d0736 0x18da0a5c9c91dad 0x22a4105c63b1c26 0x1bc004420f925e)) (q (w 0x2441bb406580ca 0x3240a88512845b 0xdbc11641518176 0x4ec72e422d8176) (w 0x22da121c6091652 0x90a111c2230422 0x4640b34243842e 0x2c455a814482cf)))))))) (q (q (q (q (q (q (q (w 0x30320a2c22100f6 0x91e03d80cb0442 0x35e1c182dd01ad 0x11cc12582cf04e9) (w 0x7e42178d7b05e2 0x2954275424d967e 0x28c03d8cd5008e 0xc4c06e40478972)) (q (w 0x1bb404d87751d46 0x23746c088d48137 0x22ec5b188b484a7 0x26c2c442558e52) (w 0x26e0a186fb19fa 0x411c8c77144d 0x1f0c590826b024a 0xcf411287a70fca))) (q (q (w 0x3449c4001901e 0x8e61f88a94844b 0x5b212cc3f10529 0x11c43e487490086) (w 0x23e41f78a6e8087 0xf7c2b2416d9222 0x15a4074850b1b12 0x6212dc5d5195e)) (q (w 0x6637d8d931856 0x4dc004810b0515 0x1bec5a28d7710e6 0xd427584950aaa) (w 0x211c51d40359bd6 0x50c03d883b0b1a 0x237a085c5550162 0x643828791006a)))) (q (q (q (w 0x34014896d0b2e 0x297c62c403598a2 0x37ac06981751476 0x23f443a8a6e81a7) (w 0x5d64a38957122a 0x239c1f88093031d 0x23ba0c7c8ef11da 0x32ba12ec8f50312)) (q (w 0x23ba137c5550f92 0x7e40f689571b2e 0x9de6c988e284eb 0xf1c6c9810b02e9) (w 0x13ac30a86fb04ee 0x9de01a86110c16 0x234a0cec19d0069 0x32741f880e91486))) (q (q (w 0x67446a8aa102ae 0x182c27585550bae 0x250a0abc0350c22 0x1bec085818f00da) (w 0x237c4a980350c2a 0x3cea036c27702ae 0x1b446f80470092 0x3401a86151222)) (q (w 0x222c3548882808f 0x211438384330852 0x1de44c1863f14da 0x21d4341823b02ea) (w 0x1244ab8c6f12f6 0x15543ab83c71b26 0x182c27584ed0c2a 0x2d32036c0350c22))))) (q (q (q (q (w 0x13d4208415787e2 0x10cc21483211116 0x243453688450e0e 0x185412e85b90312) (w 0xf1c0ab804909da 0xd4308860b09d6 0x16e406c417580da 0x5d408788ef0476)) (q (w 0x184430584eb078e 0x1245d9806d006a 0x11e006804711be 0x24c47781ed120d) (w 0x5dc0468aa480db 0x135425d8583016a 0xf1c15580770a92 0x182c2758615092a))) (q (q (w 0x2360f280350c22 0x297c022828d1a2d 0x22cc465854901a6 0x23340fb81ed092a) (w 0x185437d8047011a 0xd4308860b09d6 0x28ec0ca82a2808b 0x139c2b482c107f6)) (q (w 0x118c6c98495195e 0x18042aa86fb008a 0xd4308860b09d6 0x25b401a860101ee) (w 0x2c6201ac0350c02 0x28b2010c33b0042 0xb2a022cb8b17ee 0x3145004047867e)))) (q (q (q (w 0x24e38181d8811b 0x2d640e87a70811 0x2b6a06cc3ed0869 0x176c072417585ee) (w 0x262c58287251856 0x3966be85550e66 0xef41ef885704e5 0x10c408c8031161a)) (q (w 0x25dc4a18d171222 0x36bc04984bb029a 0x177c2aa86f501ca 0xdc69084911afa) (w 0x3620c7c5af130e 0xc40238a2b016e 0x244433085270a9e 0x12ec0a6845109b6))) (q (q (w 0xcf42188cbd1b26 0x237c07289430412 0x1554012861d12fe 0x3a46be85df1b2e) (w 0x1bd40da85af148a 0xdc33d8b57014a 0x1072023c987031e 0x1ddc61582ad0d62)) (q (w 0x944f080b313e6 0x190c03540a58dea 0x35946c98daf09d6 0x1ae2aa84cb022e) (w 0x752059c3ef0361 0x34cc03580b78116 0x9437a8555148a 0x11e2d78047130e)))))) (q (q (q (q (q (w 0x1e32035c11d0881 0x25438684951856 0x35f469080d98dea 0x396235861d0b5e) (w 0x261a035c33d00d5 0x752023c04701ca 0x316c20d40e5924e 0x3fc02a418f8476)) (q (w 0x246c0c988ff1292 0x156074855507e2 0x106c1fa81851e1d 0x245c487890d0e32) (w 0x3fc62f8c4481ff 0x124424a8c2b00aa 0x29146998daf0bbe 0x942aa8d7d1a42))) (q (q (w 0x16c44c382090dea 0x16bc02385b90b6a 0x23dc08388dc80ab 0x236c08388f481ff) (w 0x64e6ad88e4830b 0x239a0cac6131ab1 0x246c0ca88cd020e 0x6142508c2b0326)) (q (w 0x124407480ff031e 0xfc46be8d21148a 0x16e44c38055004a 0x2aa202ac0470b5e) (w 0x944bf4185843a 0x2f220cec9870327 0x106c4bb41d9867a 0x25dc0ec894283db)))) (q (q (q (w 0xf0c2488daf193a 0x16bc2aa8d21148a 0x24440ca897683b3 0x23e41f78903031e) (w 0x262c6be8d210922 0x26242d7846b014a 0x1540238c7d03b2 0x2b92023c19d130e)) (q (w 0xa44b6405584d6 0x76a023c047014b 0x1e37a8025000e 0x2da0cac89d08e5) (w 0x11c078419d8dea 0x76604a8714808f 0x2c9a0edc5f71459 0x14ec31141f787e2))) (q (q (w 0x327462f811a84bb 0x46e2aa87031666 0x3622139cc2109d5 0x9de1fe80ef1982) (w 0x13aa13cc62d09b9 0x7ba13ec9d91aa2 0x12e40c841ef80b6 0x9fe07d80648323)) (q (w 0x11744e686e50135 0x28fc58c409b8c2a 0x3cc54142818676 0x1e5a079c33d01da) (w 0x112094c129024a 0x273c4288a7319c6 0x21dc40a881b0d76 0x17b40fc83251ade))))) (q (q (q (q (w 0x17b43b54045886e 0xa166cf80088507 0xa0a143c7811219 0x229457442838886) (w 0x96621883f104b2 0x2442145c3ef13dd 0x3ab2146c8f91206 0x3d247768c590a4e)) (q (w 0x310424d8daf1812 0x14e4141428f8aaa 0x345c26d89110232 0xdc25d8069029a) (w 0xafc12883ef11f2 0x261c04a86f50aaa 0x8240fb898906e2 0x25b44c5804701e2))) (q (q (w 0x24c4a1406991be 0x1a6014898700d2 0x24e4ef8a8f071d 0x294475680d90ad1) (w 0x1dfc0ec40d981a6 0x3b9406c40a7814e 0x37ac053809513fa 0x2e404440d98aaa)) (q (w 0x2f413b800b0f5a 0x2a1463481190012 0xae44528b45028e 0x1e9c30a858f0f4a) (w 0x24c4888b31102e 0x3bc16d82a913be 0x250c47c833d00d6 0x8241f881df01b2)))) (q (q (q (w 0x254c46f896d1312 0x1a477289fd014e 0x261c37a8047012a 0xf0c5da8b068017) (w 0x126c718869714a2 0xffc4bb40699b5e 0x262c21888df12fe 0x941b880fd0fb6)) (q (w 0xa3c3c6406b88d6 0x187437a8eff0d2e 0xdc146409388d6 0xde2aa8c9d042a) (w 0x1114488811b11f1 0x8ec01b89891236 0x250c46f809312ee 0x3c44c3800b00d6))) (q (q (w 0xba01bc0a51316 0xd740198c8f0232 0x260c4bd833d04d6 0x1382017c025128e) (w 0x59431187ad00b2 0x1e840e381c91c16 0xb6c54281af07e6 0x1ef43d28851102e)) (q (w 0x2cc43d188f91222 0x322407488751312 0x3bfc3bb8e3100d2 0x1f6c07e82090dea) (w 0x97a019c0f108d6 0x25dc1ff8447040a 0xfc433d897f1286 0x942aa802f0e26))))))) (q (q (q (q (q (q (w 0x3f46fd87570dea 0xcc078820908d6 0x12c0088088805f 0x2a5c3d286d5150a) (w 0x8240778b31031e 0x205c5a5867f0476 0x572008c3f1165e 0x1eb400888f901a6)) (q (w 0x2cbc40b8e171c16 0x25fc4bb8911088e 0x64644898907e2 0xcc0178209004a) (w 0xdc46f80a501e2 0x2e4c380470016 0x365c47c40118092 0x10c412c83411312))) (q (q (w 0x662017c23b067a 0xe241c58b6903a6 0x2f3447c864f0676 0x1bd4012834d041a) (w 0xce1d181d70286 0xf8410e80451185 0x240c01888f907da 0xe8c0eb80331222)) (q (w 0x674078802f1286 0x64c4c58977014a 0x4402389870016 0x218c38e8cba805f) (w 0xfc459782390d4a 0xcf442f80191312 0x660ce823b01e2 0x21745fd85190bd5)))) (q (q (q (w 0x1c6c38e84771786 0x205c42788630ffe 0xfc4597835f152e 0x244407481e51312) (w 0x26c0c681d71bf6 0x9400c89430746 0x67433f823b01e2 0x64c4bb80a50c7e)) (q (w 0x11c0058011005e 0xa1c4b4400b930e 0x6648d89048023 0x6aa017ce1d1629) (w 0x32ea018cb2d0cfe 0x218c352857b1102 0x217c31f80310ff2 0xc61358b2d165e))) (q (q (w 0xce65d8cb71641 0x1d7a01bc43118e1 0x1c844e7879d1e06 0x90411f80ed0072) (w 0x3ae411e8195102a 0xfbc14583410166 0x116218833d0406 0xfc47078cab08ed)) (q (w 0x1666838236808f 0x6fa034c6c30109 0x2c410b8ed904fe 0x21609a806480d7) (w 0x2c409d808d0485 0x2360f5805c8113 0xd6a049c1ff01e9 0x16204dc3571646))))) (q (q (q (q (w 0x258202cc0750116 0x1b7c0c540a78016 0x25da05cc70d0db6 0x11411980e91b06) (w 0x250c1f780370166 0x29c58f80f11316 0x20c4ab4037930e 0x80c078404591c6)) (q (w 0x39201bc0370167 0x2f6378809513fa 0x34e471804912f5 0x21a421383211975) (w 0x25dc12788a70c9e 0x1c944fe8eff0cf6 0x3c44bf89891606 0x2f43788025067a))) (q (q (w 0xdc2c98943130e 0x1244ba4037814e 0x286c14040bd91ba 0x230c3948a651696) (w 0x25dc391813b0476 0x240c1d180491222 0xfbc4c588df0bca 0x164c0ef80f108d6)) (q (w 0x3c4a06cc9870dee 0x261c06c85931606 0xd3445d40d986e2 0x114230806d11aa) (w 0x3640fe82030402 0xde0538987006e 0x262a022c095011d 0x1b62dc83fd0306)))) (q (q (q (w 0x25446f808b0e25 0x23e2c989870de2 0x109c01884470065 0x25da018c26b0ff6) (w 0x250c46f80310092 0x1b42c9808f12fe 0xdc2dc83fd01e2 0x2cc4c38025014e)) (q (w 0x13cc36a804a8063 0x20e428c853f09e2 0x24442f38e0b0c46 0x11dc5a58bcd069a) (w 0x205c42788631bca 0x8ec33f8447165e 0x2cd44bb863f03be 0x164c078897f11be))) (q (q (w 0xff40538987004a 0x2cc01880370b72 0x237a018c96d11f2 0x6fa019c9530106) (w 0x2bc201bc22900ea 0x104212838b0676 0x3a455381ff039e 0x4ec3918ed91186)) (q (w 0x3b9c0468911089a 0xe8c37b83ef0c3a 0x1a5c0b889308083 0x385457c80b901fa) (w 0x45a025c7830b96 0x37fc67585590d12 0x33cc248863309fe 0x694025818f1c3a)))))) (q (q (q (q (q (w 0x3a434b809512ee 0x25fc2e58af90172 0x1e0c078846b07de 0x261c012800b1312) (w 0x380477f404b8062 0x7ec02c88de80db 0x3d448888c303ca 0x3b944c582350126)) (q (w 0xc400589611286 0x261c04a80f10096 0x1c4a02cc98703be 0x1a5c12b8e0101fa) (w 0x1f0c434825e80eb 0x217c607812f0d4a 0x25844a1897704d6 0x94005807512fe))) (q (q (w 0xff43998031130e 0x164078846b0096 0x6c59e811680eb 0x137452484eb0a62) (w 0x189431785c91ba6 0x126c03680791c3a 0x2e2a00dc69705aa 0x16cc2dd881718fe)) (q (w 0xfd454b832b0e3e 0x25dc11d867f1d22 0x1c6404689110036 0x25fc1fe87331316) (w 0x237c0fd80ef004a 0x59440984928037 0x35d4488811f1d4e 0x11ac490825508e6)))) (q (q (q (w 0x205c071864b0d46 0x200452c885d0f7a 0x8ec748818f0ffe 0x1b433d89770c7e) (w 0x7ec00d877d1dca 0x1ccc02088df01de 0x2584012897f07fa 0x12c078805900ea)) (q (w 0x6e01889870016 0x23e2018c0950171 0x34ec00b401b8036 0x15ac69d804c802f) (w 0x77c4a14041820e 0x13600581cc8097 0x2c3442b804903d9 0x4b461140598bca))) (q (q (w 0x2dc020894300b2 0x15c436f8b050922 0x237c0838d951386 0x25b44c485d9009a) (w 0x66c01280f112fe 0x2c4c389610036 0xdc400680fc80b3 0x1e0c2e9803080db)) (q (w 0x6dc2008c528063 0x1e0c2e9865116b6 0x230c5e682a480eb 0x8ec5348a310fbe) (w 0x254c33d807512ee 0x250c37b82611e7a 0x2be4074803100da 0x1e0c00d85d31c2a))))) (q (q (q (q (w 0x57c02c89871312 0x2be408388de8063 0x261c02c80311312 0x1e4c0ea40318036) (w 0x250a022c08b008a 0x5fc08c83a31642 0x230c03b821d02ee 0xcac40b88071696)) (q (w 0x1244bb80450cfe 0x237c23583f1020e 0x1344b6897f0066 0x1ccc00d8987004a) (w 0x22c1bc40338062 0x48c2188162809b 0x3b944a188df1316 0xfc404a81df009a))) (q (q (w 0xac081404d81e2 0x230c1118dc30a9a 0x173466789211222 0x47c0f7402b81e2) (w 0x1cc48880e91186 0x262c3be8bc700a2 0x242e6815f0056 0x2442015c2271d02)) (q (w 0x88402089ff17fe 0x1ee401588df020e 0x19fc10c8817100e 0xfc4026801712ee) (w 0x17344bf896101e2 0x261c012800b0066 0x23f2005c0310036 0xf43334017803a)))) (q (q (q (w 0x2fc1c3401b8cca 0x24ec01a8948803b 0x264401a89648057 0x242401a89168063) (w 0x256401a894a8067 0x256c01a8972807b 0x225416983928083 0x13600587071486)) (q (w 0x1661f680d11b89 0x5641eb83b115a9 0x1b61f884311baa 0x1ce4be803512b9) (w 0x258403ac0351315 0x20e2cb80a480f3 0x2a017c4f9005d 0x1654005407580ea))) (q (q (w 0x23e2cb800a8117 0x6c70c86bb095d 0x1ec43eb87ef1056 0x99c73187588127) (w 0x24bc0a540a78d7a 0x2de3c580b38416 0x2e647f803511e1 0x3464d782691c45)) (q (w 0x270455c812109d5 0x8442e680991b86 0x36647c89110133 0x22c071c02912c1) (w 0x2a045c08f12da 0x4a43f5408f80f2 0x184c6cf829a81cb 0x17147a4849d18b2))))))))) (q (q (q (q (q (q (q (q (w 0x3be2aa8a450ada 0x2582045c08b11bd 0x2944b040f582e6 0x40e024808a81fb) (w 0x57c03f80f31b1d 0x92c19e87a70116 0x1c1c44a880f0862 0x4f40aa41178016)) (q (w 0x7d402e411f8116 0x1ac1f888c31222 0x250c4c480b1006e 0x22c07e896d015a) (w 0x3844a941218016 0x484045896d1286 0x1c1423580b68243 0x22c10b800b0eae))) (q (q (w 0x262444c891101e2 0x48407e896d015a 0x33c454541218016 0x19ec3428069027e) (w 0x1a6062808b0016 0xd3c1ab80650395 0x10943d383870676 0x211453688950636)) (q (w 0x230c0fa80690e0e 0x31404480371222 0x250c37c83f10162 0x2c045898b1312) (w 0x11c040879c80cb 0x6040ff80d5035a 0x1e9440b81dd1186 0x200452c87671d42)))) (q (q (q (w 0xb406181b3097a 0x3a455381691b12 0x2c056898907e2 0x9e2023c08b00f6) (w 0x5da034c687093a 0x1a44eb817d008e 0x182401780b311f2 0x262c07e896d042e)) (q (w 0x3c9a017c08b00f6 0x17341e388c31152 0x16f402f88f903ea 0x19ec0178bb71222) (w 0x262c032833d06e2 0x484056898907e2 0x2c07e808b12da 0x2444051802e808f))) (q (q (w 0x1c1c44a880f17fe 0x2b40328371008e 0x2c07e896d0242 0x41c43a8a42805f) (w 0x11e045800b01d2 0x3c202fc22b0489 0xbe0458049005e 0x22c0bc827f02f9)) (q (w 0x41c63388ee80cb 0x25fa034c08b01d2 0x3d449d402f805e 0x12741b540818116) (w 0x28c25c82df0212 0x20604580810113 0x2ce45c82130a65 0x197c01785910101))))) (q (q (q (q (w 0x164401740818016 0x93401740c38016 0xd5c067835881ab 0xcb2067c08b02be) (w 0x3d610d86470c42 0x3f6047865f0185 0x205401c89ab01e5 0xa2c11e8ab10362)) (q (w 0x57c10183ef1206 0xe6218833d0116 0x2ae40048289097d 0x3d2c0cf86df0dd2) (w 0x259400b83c71b2a 0x1c1a00bc08b0016 0x1444286835701ea 0x257401c801707e2))) (q (q (w 0x2c19e865f005e 0x28c04580890092 0x164404080fd0862 0x5e32f802f0016) (w 0x254a040c5910015 0x9ca00bc00d002e 0x59a044c13d052e 0x6a426780d114ba)) (q (w 0xdc4045870503ca 0x2c52180ed135e 0xb3409340d187e2 0x3b406888451c1e) (w 0x2ff456a801301b2 0x222c40e880f0f4e 0x1c1c0238a43112a 0x30c4a983f1067a)))) (q (q (q (w 0x25b479d800b015a 0x22c02480170102 0x2c05689890016 0x8ac122898a8027) (w 0x204009808b12da 0x192009c00b00f2 0x19604581bf010a 0x38f2042c0131285)) (q (w 0x19a413181130c56 0x1ae443e86c10956 0xc8c31f801b0fe2 0x230c4bb898b190e) (w 0x207453881e51222 0x2254444842505e6 0x4c3838a6d108a 0x1940f283f10092))) (q (q (w 0x1ac0588037005e 0x2c4a9808112da 0x5c79d808b010a 0x6e04580490016) (w 0x2622042c5150015 0x6e00580ad0036 0x252402f89950015 0x384769405f8116)) (q (w 0x22c00d801300be 0xc0a009c08f0016 0x13ec2f985ef0352 0x3c3ea8e0314da) (w 0x6e21883f10016 0x6c4838217016d 0x20405687570e0a 0x3cec00588990116)))))) (q (q (q (q (q (w 0x4c024808112da 0x250c045800b002e 0x2c0568989001a 0x39544e78f0e8037) (w 0x10ac44486a30b66 0x3c3ea831f0646 0x1c644228a6d0e0e 0x22dc48681e90016)) (q (w 0x55c4a9805d11ce 0x25b40a2803700d6 0x1940f28081005e 0x4c00580170092) (w 0x34045801b0162 0x2542007c961010a 0x133a009c94106aa 0x1d4007401b841a))) (q (q (w 0x287c09e84ce805f 0x2a6c4d688ef120e 0x9c2c4403780d2 0x6c47e4027988e) (w 0x22c3828047122a 0x375408c8573022e 0x3c3838895101e 0x2ca00dc02f0016)) (q (w 0x22c05a832301d2 0x24a023c00b0e0a 0x22a016caa7005a 0x1e9c0058705006e) (w 0x273c44589af112a 0x9a01bc9391112 0x2dac62089071502 0x3944dd40278aaa)))) (q (q (q (w 0x8fc01385ed043e 0x365c47785530fe6 0x18fc01d803712ae 0x24e4087833d0382) (w 0x203c448808b12a2 0x273c53888950f4e 0x5c00787071112 0x250a01dc00b005e)) (q (w 0x1e9c407815f00da 0x22c44589af112a 0x2c01787070076 0x2a9c3068a1480bb) (w 0x239c14b80ef09d6 0x1e9c00d8d9704b6 0x15cc08b805d0aaa 0x203c6ea81190ca6))) (q (q (w 0xbc01d8431112a 0x2c3838889139e 0x5b200dc00f0116 0x13ec63680d31b2e) (w 0x1fdc193853d0c46 0x2845c587b1002a 0x17b461d81250382 0x71413a80d51af6)) (q (w 0x29cc06783e10036 0x45c02c8dd50496 0x22440af833d0862 0x1e9c3e8880f103a) (w 0x22c4498851112a 0x1c1c44489cf0076 0x2c0078573005e 0xb4077401580ba))))) (q (q (q (q (w 0x2414540842b008e 0x240c6f28b9908ee 0x18fc4768c4b0406 0xdd46cb8c4116d6) (w 0x17400a8941128e 0x225440e85730076 0x5c383888914e2 0x3c2aa808b0016)) (q (w 0x5600780a5005e 0x26240248d9511e9 0x19f4007808b0aaa 0x39e44c1401b8016) (w 0x3c00b808b0036 0x5400785730072 0xb6052800e8037 0x124743401b8036))) (q (q (w 0x5c0058015005f 0x43a00dc01b0116 0x5c01dc9510cfa 0x5400d808b0016) (w 0x2f9439f80ce8037 0xfc4138866100fa 0x22a023c431067a 0x1660058705099e)) (q (w 0x23dc07f813d041a 0x246c01c8047121e 0x15cc045815f056a 0x6c00a8017001e) (w 0x5c045802f005a 0x22c01d80150016 0x6e00a80170016 0x5400d80491e71)))) (q (q (q (w 0x3c01a80170116 0x42a00ac00d0016 0x3c00a808b0e06 0x5603f800a801f) (w 0x2c4a6807f11e5 0x23bc02a88f6802f 0x43a00dc00f11da 0x22c1f78c4b00ae)) (q (w 0x2c0078707112a 0xd7c11d8374805b 0x41c00d802d1486 0x22543d3880f0116) (w 0x3a4005800f0e0e 0x2c382810502f6 0x2e2016c08b001e 0x46c78033041a))) (q (q (w 0xac01e833d009a 0x15cc0af802d130a 0xd438388950f4e 0x4140bd80e902fa) (w 0x22c007800b0e0a 0x2c8449c40019b76 0x81a016c00f12a2 0x5448d88ed033e)) (q (w 0x22544078dd5120a 0x2c00780350e0e 0x504004813d0232 0xaa00ac08b026e) (w 0xb400a89851642 0x1c1c44a880f0ae6 0x464005800f006a 0x13542938ca0802b))))))) (q (q (q (q (q (q (w 0x12e4628849d0d0e 0x50409e8009002a 0xd40458001026e 0x92400c40018016) (w 0x3d2c1038013006e 0x2c01a800f041a 0x1646ec8895101e 0x4e045813701f6)) (q (w 0xa2c1f78b4b1171 0x9c4ab4015801e 0x8c454d81c5002a 0x3ec02c80130036) (w 0x26bc44a880f103a 0x22c09b8dd91116 0x2403b800b0e0e 0x22c000807100ce))) (q (q (w 0xf40f988c88027 0x376400989850056 0x1dc03880670012 0x15cc045800100a6) (w 0xd438388950fca 0x25aa000c00b001e 0x253402a811f1b76 0x15cc000893d0082)) (q (w 0x3c3838895101e 0x1d3451d40018016 0x186465085a90d0e 0x624463401385ea) (w 0x3bcc43a8b4b1182 0x2a9c00982150236 0xd40078049193a 0x15546b28d170016)))) (q (q (q (w 0x2074381808b0286 0x40058707112a 0x8404d88ee802b 0x4c131826d0236) (w 0x2a9c11d8bd1014e 0x36ec64e810f12a2 0x29c444a87a7006a 0x3c3838889139e)) (q (w 0x177c2aa8d650016 0x1c0c68b84a905ea 0x5404580010286 0x22fc08381848027) (w 0x242c21b80171ade 0x207404580010286 0x2c0078707112a 0x54a00ac013129a))) (q (q (w 0x12410a80110312 0x15cc007808b0016 0x400a81c506e2 0xa403a8013129a) (w 0x46033808a8003 0x149c24286ff0179 0x57c25d858909b6 0x1a04341867b006a)) (q (w 0x22c0a0800f0016 0x352405e40138022 0x1a04341815f0aaa 0x22c0a0800f0016) (w 0x22c2aa8b6a802b 0x22c0bd81370012 0x2c3828105002a 0x2f200bc001001e))))) (q (q (q (q (w 0x57c03880091bb2 0x2c34086830116 0x5400b8019801e 0x1c41b540178002) (w 0x5455380168037 0xdaa00ac08b0002 0x1a044bf40178322 0x1212010c00f0016)) (q (w 0x12e463584db0a4e 0xd400980190042 0x366a009c67b0016 0x25fa008c67b0022) (w 0x19ec13e8011002e 0x1c0c007800b0d02 0x295200bc08b0286 0x44010801b0972))) (q (q (w 0x19ec00b80130112 0x404581430e06 0x3ba000c00d002a 0x4ac4c440119b26) (w 0x600580010027 0x2c0c4810312ed 0x60788001001e 0x10a005c5df0f9d)) (q (w 0x420f8b510dea 0x5602488de801f 0x36c37f86410345 0x19ec340897f0936) (w 0x20c00a40178002 0x6d426c40138026 0x126c06d84bb0d2e 0x70a00cc0010dea)))) (q (q (q (w 0x4c4c34007800e 0x194200dc0190027 0x45798e15068a 0x6c4b0801505a2) (w 0x2ba009c9890026 0x25c00dc2d51c3a 0xbfa010c0010936 0x24ac14f833b0466)) (q (w 0xf940ba8adb04ca 0x26bc28d840b07be 0x15f440e880f0fca 0x233c38388951116) (w 0x9e00084310e32 0x52014c9ab0199 0x2c6a010c02101ee 0x844c3402d8b6e))) (q (q (w 0x23e41608e308043 0x10c400b8a6d07ee 0x4009807912c2 0x25b415988f88027) (w 0x4c10481fb12c2 0x165400a80210002 0x4e4c380f1002a 0xac1b98be916c9)) (q (w 0x439988d3044a 0x4e0098942802f 0x4c000816f12c1 0x4e4c380150b2a) (w 0xa1452840198032 0x42aa85510772 0x6600c89608043 0x4c24d86970035)))))) (q (q (q (q (q (w 0x52009c96d0002 0x4e00980190b26 0xbec1a386f7000d 0x2c70140078002) (w 0x2e21886810e0e 0x1e6200ac4310379 0x2bb423988150daa 0x2200cc20307ee)) (q (w 0x4172401b83c2 0xbe00082e88057 0xc0201bc00105dd 0x416040398002) (w 0xf600081008077 0x452020c0010689 0x41a340438002 0x1260008372808f))) (q (q (w 0xdda026c0010f91 0x41c240538002 0x15e00088d080ab 0xe5a02cc0010729) (w 0x41ce405d8002 0x19600083ac80bf 0x1082033c0010769 0x41e940698002)) (q (w 0x1b6000834280d7 0x56a038c00107b5 0x420340758002 0x1fe000827a80fb) (w 0x103a040c0010819 0x420b40838002 0x22e0008422810b 0x11c2047c00108c5)))) (q (q (q (w 0x423a40938002 0x26e00083fa812f 0x12c2050c001093d 0x409840a58002) (w 0x2be00084c6814f 0x135a058c0010661 0x426f40b38002 0x2de00084ee816b)) (q (w 0x147205ec00108cd 0x429040c38002 0x33e00081e2819b 0x432068c0010695) (w 0x42a840d38002 0x366000850681ab 0xd8a06dc0011bd1 0x417d40e18002))) (q (q (w 0x3b600082c881cb 0x4ca077c00116a1 0x406340f38002 0x32e00080ca818f) (w 0x12054c0010151 0x41e640058002 0x21e000808681eb 0x24205dc0010175)) (q (w 0x409c40918002 0x3f6000824681f7 0x6ea07fc0010459 0x40d341018002) (w 0x41600081508207 0x3b2000c00104dd 0x37843b940ed8de2 0xa61358028820f))))) (q (q (q (q (w 0x1f44eb88410011 0x42610b807d8916 0x34206ecbbd01b9 0x2ac16383cf01be) (w 0x2160098093010a 0xf7c51480cb0165 0x2fe43508989002a 0x301c6368e030e0e)) (q (w 0x12440b58dbb12fe 0x10c402c81f90bda 0x261c3c788df1222 0x1d5c4bb894312a6) (w 0x65c4b689610026 0x1660478c8c802b 0x23da049c0cb11bd 0x15540478a0f0042))) (q (q (w 0x24c073800b027a 0x10c44c4871915da 0x24e02680108017 0x26c02c8d9f1889) (w 0x460088d93007a 0x1b84045400b8016 0x134000813d0112 0x23c01040598026)) (q (w 0x1c6457688cb0113 0x2c02c80111312 0x7c0bb400b8862 0x262400b820d0042) (w 0x16406586830126 0x24fc469804d027a 0x2e00985550016 0x205470f8ef31189)))) (q (q (q (w 0x2604254867f0052 0x311c0658c6b0b12 0x134000813d00b2 0x25144bc88e10862) (w 0x2e4b080130016 0x12a43418aad12a1 0x311c2c480cb18d6 0x2354000813d00b2)) (q (w 0x253c11289551296 0x2bb2000c0130016 0x4447d898d0e32 0x3dc4a284310112) (w 0x258a005c0150002 0x54000800b01ee 0x61a000c96d12a6 0x242b581491a72))) (q (q (w 0x1c0c0478c9d0136 0x22005c5550eae 0x324a008c0b700fe 0x85408d814d0136) (w 0x15540a787031842 0x2a4017400b8016 0xf405e40158086 0x41400a8b810012)) (q (w 0x2c00040178176 0x11c00b400192c2 0x2a401c400b8e06 0x5e05b809b0012) (w 0x237a000c00d0001 0x3ac06a401f80da 0xec38986df0142 0xe2c064809a8043)))))))) (q (q (q (q (q (q (w 0x11c00a8d1500aa 0x258437a81008053 0x2b1c129403d8002 0x15c4c488cd142e) (w 0x94077806d11aa 0x1e3451740438026 0x3ab42ef804300ab 0xf43ab808318b2)) (q (w 0xec65784a500ce 0x3545288d650232 0x10e00086f50aaa 0x2624465829911a5) (w 0x4c077806d11aa 0x23c003875700aa 0x7a003c001007a 0x10c01e8007001e))) (q (q (w 0x60098001013a 0x10c466c8d090e71 0x2584000896c800f 0x3e2c889868003) (w 0x5844c4401f8002 0x32402f8016807b 0x200bc0bb017e 0x1d24024404385a2)) (q (w 0x25405286df0142 0x31c46f804d03aa 0x42c9801f1312 0x7c02288de8093) (w 0x42c980490e66 0x126106807c808b 0x24ac2bc8a091631 0x156135843106f6)))) (q (q (q (w 0x16639083e30329 0x17e55a81b901e5 0x25da033c0130161 0x17406f407d8026) (w 0x15ac37680c300ff 0x2fea041c0130d0e 0x22c401c8a730466 0x3ae4407885907be)) (q (w 0x9ac00380551e5a 0x145c4bf863f0cfe 0x179407780831e92 0x1a01cc431004a) (w 0xe418e897f0cfe 0x1f401288df01de 0x23e4101843100b2 0x237a003c5e500ce))) (q (q (w 0x1d240414039809a 0x250c46f8f1301f6 0x262401c800700ae 0xb4400f80450002) (w 0x1c4a003c9530002 0x15201cc0ef0142 0x236c46e863f0cfe 0x1ac06f40578026)) (q (w 0x25c01c86df05c6 0x4c02680ef0e26 0x25fc31f80548073 0x15c01c867b12ee) (w 0x9450b88b1101e 0x1e3478940398026 0x42f287570072 0x1c399801f008a))))) (q (q (q (q (w 0x25b400689530086 0x1e1fb8da48003 0x5e40bf806f13ad 0xe601d8098803f) (w 0x76a021c0e30001 0x16ec2d986a505fa 0x2bd401689a3032a 0x1c641fb8e2d07d2)) (q (w 0xb6221811d03ce 0x7e10b804d003d 0x9a022c3f70119 0x22244e78a170be6) (w 0x10c03e86830e0e 0x1560708108804f 0x15e009807f005d 0x166488804511f1))) (q (q (w 0x9c065801f06f2 0x44c3804d007a 0xd2448840278086 0x38402a808700c2) (w 0xf40138943008e 0x261c67080430002 0x162013c0f10086 0x3bc6d983790212)) (q (w 0x15600080270086 0x346c40788b116cd 0x1c5c091843106f6 0x15a44a1826b0342) (w 0x31c0208d9d0ea2 0x2be42e581a5015e 0x25fc02187831c2a 0x237c0008027004a)))) (q (q (q (w 0x23e202cc01300aa 0x26ac01c8815000e 0x9ac083837b1222 0x1644c4802512fe) (w 0x237c09180270002 0x1e218804300aa 0xb447c80950041 0x1644c4807d03e2)) (q (w 0x1c063805511be 0xfa40e84007804e 0x944bf81fb07ee 0x48c03e8719004e) (w 0x23e2010c4310086 0x1c48880210072 0x1644c4805511be 0x9c02580078002))) (q (q (w 0x23e401d80368043 0x10c667804507be 0x1644c4805511be 0x1c4a180e5008e) (w 0x34bc004402d804e 0x29c407980b50cd2 0x65440a85af0aea 0x25fc31f84731566)) (q (w 0x11c03e8719004a 0x19ec37b800501ca 0xe447c83f7019e 0x250c021802d1222) (w 0x402c8989000e 0x3740084005804e 0x11c0128075070e 0x12008c6f701ca)))))) (q (q (q (w 0x244401c8011084a 0x402c846b005a 0x840038943004e 0xd4472400181e2) (w 0x1e44c3400591ae 0x4601e80078002 0x1e2002c0010009 0x294404040218002)) (q (w 0x25b407e88de804f 0xde000898a805b 0x1c016c5910059 0x10bc71588f88073) (w 0x32c00f8910807b 0x25b433e803d11be 0x1c00880390b22 0x1c2ca894300fa))) (q (q (w 0x1a452d4039930e 0x2f2004c09b0012 0x237c0268a8b0222 0x405d8047002a) (w 0xe1a021c03908d6 0x3fc00b86fd08aa 0x2ec023803112ce 0x2c02185950002)) (w 0xbc03908d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,1044961571749560453),(2,83571004588056),(3,2031702),(4,5172623583741897551915599505965188),(5,118210386386984),(6,193),(7,16643792983),(8,2031740),(9,229),(10,101167016222760),(11,9150143573441097769000),(12,37782510824075525693423645),(13,9076766473643973820548),(14,74355948497810652570968104),(15,1013411081899679784),(16,991318),(17,140204444491995),(18,2040039),(19,14430093469),(20,1107986675685122088),(21,103366442500260),(22,707131667789447192),(23,101167016476820),(25,711638018477965342),(26,17114521721),(27,254),(28,1116992770058756136),(29,1286293),(30,47152719195981699080445983),(32,12685090965),(33,1116949336799117336),(35,1499315),(36,101165741351065),(38,1253525),(39,1139532216121892960),(40,1148541610239361144),(41,103366442541220),(43,828760197904236585),(46,101167016550548),(47,851281495180124293),(50,828760198709715077),(54,1026874047126118425),(56,101167016558749),(57,1026889992394014806),(61,10268778536),(66,64985592678059274734174249),(67,14765449369),(71,1761413),(72,11611185192),(77,1220742),(78,2040001),(79,16643711001),(81,15638257704),(83,140204713124023),(86,16979533911),(92,702630819223224348),(93,12416639016),(94,9076662876560906436756),(96,17282053248811273806551123588829839368),(98,127005875298344),(99,16711622696),(100,100616522227752),(101,12416393256),(102,12282265753),(105,15101173913),(107,472950223541218124266982146088),(108,15101288601),(109,140754200477849),(112,12416639129),(113,1843286),(114,16711622839),(118,140204444491929),(119,16711622809),(120,64),(122,140204444491959),(124,1117020816129425449),(125,12617965721),(129,77078319195374289580924969),(234,136905707946024),(263,140754602959008),(302,106389051217826614836723729),(360,15033098265),(386,101165337657360),(407,8523251547150365376678),(501,1711436584052023325),(547,37782658519626953905217568),(554,140200551833772),(564,140204444491960),(576,9445881510652964102334),(595,1148544912465322129),(916,105562780344361),(976,11806479192864413949969),(990,3514649),(1038,3547457),(1064,3514721),(1068,3416421),(1075,3481959),(1103,1148541615004664012),(1237,3383607),(1239,3416445),(1259,87421443301508),(1302,3320765255823988736044),(1335,36573843258876828940754973),(1341,140204712927420),(1409,141304358969468),(1421,11437274089914821238809),(1440,309514328670826706480123846678),(1490,13134969046789176180772),(1497,125352446599209),(1499,100066162040855),(1510,79169199677481),(1521,37782916774043986040168465),(1542,828750302903738504),(1564,108202698242202934377373737),(1644,255035295425001063863829135382),(1656,123708883902597),(1695,140202162249881),(1716,716156463458975889),(1722,1148554809277931665),(1736,1013431975908999325),(1777,1044962121103302792),(1781,17114521807),(1806,15101280465),(1813,37783396443433098956496925),(1863,55617340012335922936791142),(1897,15033376855),(1906,140204444549345),(1942,1029997548557217048855180664870),(1949,126459139006569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728004 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x2ec023845b0039 0x324004401d8dfa 0x2e47158425070e 0xa4019801d00e2) (w 0x1cc4b3867d0dfa 0x11ac005865f0c86 0x402380bb002a 0x1bf4004400b8026)) (q (w 0x5c2ca800a8013 0x14a005c0430072 0xfc22a809101ae 0x24064838b070e) (w 0x2ec023801500e2 0x263c004c01d0dfa 0x197c32180390016 0x2e009800108d6))) (q (q (w 0x243a00ac02d11f1 0x2b44c48f3b007a 0x28c6f140178026 0x7c2758e1d002e) (w 0x1ec06580d301b2 0x540cd88df1da6 0x5601089430016 0x5600a85950041)) (q (w 0x261a00bcdeb004d 0x244c24015802a 0x2600980010c86 0xbc06b803f0135) (w 0xdc22a80910056 0x240628e8f065e 0x2ec023800b08d6 0x752000c001002a)))) (q (q (q (w 0x401b80c70de2 0x36c46f400181e2 0xdc00886f11606 0x1600288e08013) (w 0x421682650031 0x28b42f1825c8017 0x1a8c1f5873d0e36 0x206c5f189af10a2)) (q (w 0xfdc3d08325102e 0x42dc8203088e 0x10bc0968b408023 0x3c4b640158406) (w 0x21400d4007800e 0x155400b808f1a7e 0x1dc606400f8002 0x7e466c8bcd043a))) (q (q (w 0x1244888bb7085e 0x4418240178002 0x5c47c800b002a 0x25844a1801312ee) (w 0x237c4bf80ef001e 0x274378895312da 0xdc0048007004a 0x2f40a18960800f)) (q (w 0x1bf4006804d01c2 0x17c02b4005800a 0xdc76980048013 0x40a002c987000e) (w 0x237c02680fb0012 0x1401280e5014e 0x401b8007008e 0x387444f8d90800b))))) (q (q (q (q (w 0x1e11080d901a6 0xa004c03512c1 0x35a425389d701f2 0x20743d088c300ee) (w 0xfdc53788951222 0x250c5d988f90e0e 0x24056898912a6 0x13400680d309d6)) (q (w 0x1c14002800701b2 0x4c0008037006a 0x40c31784808007 0x13c678806508aa) (w 0x334043805700ba 0xd4001804701c2 0xdc30e8007009a 0x261a001c001000a))) (q (q (w 0xdc002800301da 0x4c036400391be 0x25b400182d10002 0xa745d284d4800b) (w 0x30e40b2846f0952 0x216443387bd102a 0x3cb4405880d1356 0x8bc2178b1b00c6)) (q (w 0x48c235815f1222 0x79413589770c7e 0x302003c0130002 0x439488c300b6) (w 0x46ba80068003 0x29ec0f2898907ee 0x83c33d8e1d11f2 0xec04d804112fe)))) (q (w 0x1df4772802301d2 0x261c028802508d2 0x11ac4a180e30b2a 0x1401b800302be) (w 0x27c071400181e2 0xdc00080f50006 0xa 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h44 h56 h58 h59 h64 h100 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u106 := (R (R (R Z4120 u42 42) u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2728004 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3569,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z792,Z1527,Z2414⟩,⟨⟨Z258,Z3833,Z258,Z258⟩,Z972,Z1644,Z2656⟩,⟨⟨(R u106 Z495 106),Z3963,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u21 Z1144 21),(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,Z1375,Z2211,Z3300⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,Z816,Z1550,(R u44 Z2442 44)⟩,⟨⟨(R Z323 u5 5),Z3876,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1013 u28 28),(R u106 Z1755 106),Z2753⟩,⟨⟨Z520,Z4026,Z520,Z520⟩,Z1193,(R u37 Z1972 37),(R u57 Z3118 57)⟩,⟨Z677,Z1429,(R u101 Z2310 101),Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,(R u65 Z117 65),(R u65 Z117 65)⟩,Z903,Z1571,(R u121 Z2516 121)⟩,⟨⟨Z399,Z3910,Z399,Z399⟩,(R u21 Z1044 21),Z1810,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z547,Z4058,Z547,Z547⟩,(R u57 Z1245 57),(R u100 Z2042 100),(R (R Z3184 u58 58) u64 64)⟩,⟨Z721,Z1446,Z2358,Z3441⟩⟩,⟨⟨⟨Z173,Z3784,Z173,Z173⟩,(R Z934 u81 81),Z1600,Z2601⟩,⟨⟨(R u65 Z446 65),Z3937,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1106 85),(R u37 Z1879 37),(R u121 Z2938 121)⟩,⟨⟨(R u44 Z569 44),(R (R Z4129 u56 56) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,Z1325,(R u106 Z2148 106),Z3239⟩,⟨Z775,Z1501,Z2385,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3575,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z796,Z1536,Z2418⟩,⟨⟨(R Z270 u5 5),Z3858,(R Z270 u5 5),(R Z270 u5 5)⟩,Z982,Z1651,(R (R Z2673 u36 36) u56 56)⟩,⟨⟨Z499,Z3971,Z499,Z499⟩,(R u85 Z1157 85),(R u101 Z1936 101),Z3085⟩,⟨⟨Z645,(R (R Z4163 u56 56) u120 120),Z645,Z645⟩,Z1390,(R Z2218 u108 108),Z3309⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,Z821,Z1556,Z2469⟩,⟨⟨Z335,Z3881,Z335,Z335⟩,Z1018,Z1765,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z529,Z4033,Z529,Z529⟩,(R Z1206 u56 56),(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨Z687,Z1433,(R u101 Z2317 101),Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R u65 Z127 65),(R u65 Z127 65)⟩,Z921,Z1583,(R Z2562 u58 58)⟩,⟨⟨Z403,Z3917,Z403,Z403⟩,(R u85 Z1066 85),(R u100 Z1847 100),Z2852⟩,⟨⟨Z554,Z4064,Z554,Z554⟩,(R u121 Z1268 121),(R u100 Z2050 100),Z3200⟩,⟨Z740,(R u21 Z1462 21),(R u106 Z2366 106),Z3456⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3792,(R u100 Z177 100),(R u100 Z177 100)⟩,Z944,Z1604,(R Z2618 u59 59)⟩,⟨⟨Z459,Z3943,Z459,Z459⟩,(R u85 Z1111 85),(R u101 Z1895 101),(R u121 Z2942 121)⟩,⟨⟨Z594,Z4133,Z594,Z594⟩,(R Z1337 u122 122),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3252⟩,⟨Z779,Z1507,Z2390,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,Z807,Z1541,Z2425⟩,⟨⟨Z288,Z3862,Z288,Z288⟩,(R Z988 u81 81),Z1712,(R u100 Z2681 100)⟩,⟨⟨(R u106 Z503 106),(R (R Z3977 u56 56) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1167 85),(R u101 Z1940 101),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z657,Z4167,Z657,Z657⟩,Z1421,(R u44 Z2229 44),(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R u1 Z90 1),(R u1 Z90 1)⟩,Z827,Z1560,Z2481⟩,⟨⟨Z346,Z3886,Z346,Z346⟩,Z1027,(R (R Z1788 u33 33) u36 36),Z2799⟩,⟨⟨Z534,Z4041,Z534,Z534⟩,Z1220,(R u101 Z1997 101),(R Z3155 u117 117)⟩,⟨Z697,Z1437,Z2332,Z3408⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,Z925,Z1589,Z2579⟩,⟨⟨(R u1 Z411 1),Z3923,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1080 21),(R u100 Z1860 100),(R u57 Z2923 57)⟩,⟨⟨Z558,Z4072,Z558,Z558⟩,(R u121 Z1280 121),(R u57 Z2080 57),(R Z3207 u122 122)⟩,⟨Z757,(R u85 Z1482 85),Z2370,Z3467⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3816,(R u100 Z182 100),(R u100 Z182 100)⟩,Z956,(R (R Z1628 u28 28) u64 64),Z2642⟩,⟨⟨Z473,Z3951,Z473,Z473⟩,(R u21 Z1130 21),(R u37 Z1907 37),(R u121 Z3026 121)⟩,⟨⟨Z603,Z4139,Z603,Z603⟩,Z1341,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3261⟩,⟨Z783,Z1513,Z2398,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,Z812,Z1545,Z2432⟩,⟨⟨(R Z297 u69 69),Z3868,(R Z297 u69 69),(R Z297 u69 69)⟩,Z995,(R u100 Z1751 100),Z2688⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,Z1180,(R u37 Z1959 37),(R u57 Z3106 57)⟩,⟨(R Z670 u69 69),Z1425,(R u44 (R (R Z2247 u36 36) u42 42) 44),Z3322⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,(R u1 Z102 1),(R u1 Z102 1)⟩,Z897,Z1565,Z2485⟩,⟨⟨Z365,Z3902,Z365,Z365⟩,Z1038,(R u100 Z1799 100),Z2806⟩,⟨⟨Z543,Z4050,Z543,Z543⟩,(R Z1234 u120 120),Z2011,(R (R Z3179 u58 58) u64 64)⟩,⟨Z713,Z1441,Z2345,Z3433⟩⟩,⟨⟨⟨Z155,Z3776,Z155,Z155⟩,Z929,Z1596,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z437 65),Z3931,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1086 21),(R (R u100 Z1868 100) u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z562,Z4078,Z562,Z562⟩,(R (R Z1311 u28 28) u58 58),(R u121 (R u106 Z2100 106) 121),(R (R Z3232 u59 59) u64 64)⟩,⟨Z765,(R u85 Z1490 85),(R u106 Z2374 106),Z3501⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3821,(R u100 Z186 100),(R u100 Z186 100)⟩,Z968,Z1635,Z2646⟩,⟨⟨Z488,(R (R Z3957 u56 56) u120 120),Z488,Z488⟩,(R u21 Z1140 21),(R u37 Z1911 37),(R u121 Z3036 121)⟩,⟨⟨(R Z614 u108 108),Z4145,(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R Z1365 u28 28) u59 59),(R u44 Z2179 44),Z3293⟩,⟨Z787,Z1517,Z2409,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,Z793,Z1530,Z2415⟩,⟨⟨Z261,Z3835,Z261,Z261⟩,Z979,Z1645,Z2662⟩,⟨⟨Z496,Z3964,Z496,Z496⟩,(R u21 Z1145 21),(R u101 Z1933 101),(R u121 Z3041 121)⟩,⟨⟨Z621,Z4152,Z621,Z621⟩,Z1384,Z2214,Z3302⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,Z818,Z1552,(R Z2459 u64 64)⟩,⟨⟨Z331,Z3878,Z331,Z331⟩,(R Z1014 u28 28),(R u106 Z1756 106),Z2770⟩,⟨⟨Z522,(R (R Z4030 u56 56) u120 120),Z522,Z522⟩,Z1196,(R u37 Z1974 37),(R u57 Z3124 57)⟩,⟨Z678,Z1430,(R u101 Z2311 101),Z3331⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z904 u17 17),Z1572,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z400,(R (R Z3914 u56 56) u120 120),Z400,Z400⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1811,Z2849⟩,⟨⟨Z548,(R (R Z4061 u56 56) u120 120),Z548,Z548⟩,(R u57 Z1248 57),(R u100 Z2044 100),Z3186⟩,⟨Z723,(R u21 Z1449 21),Z2359,Z3445⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3786,(R u100 Z174 100),(R u100 Z174 100)⟩,Z936,Z1601,Z2607⟩,⟨⟨(R u65 Z447 65),Z3938,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1107 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2939 121)⟩,⟨⟨(R u44 Z578 44),Z4130,(R u44 Z578 44),(R u44 Z578 44)⟩,Z1326,(R u106 Z2150 106),Z3242⟩,⟨Z776,Z1503,Z2387,Z3512⟩⟩⟩,⟨⟨⟨⟨Z35,Z3577,Z35,Z35⟩,Z797,Z1537,Z2420⟩,⟨⟨Z284,Z3859,Z284,Z284⟩,(R Z983 u81 81),Z1653,Z2675⟩,⟨⟨(R u106 Z500 106),Z3972,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u85 Z1158 85),(R u101 Z1937 101),Z3096⟩,⟨⟨Z647,(R (R Z4164 u56 56) u120 120),Z647,Z647⟩,Z1391,(R Z2219 u108 108),(R Z3312 u120 120)⟩⟩,⟨⟨⟨Z87,Z3649,Z87,Z87⟩,Z822,Z1557,Z2471⟩,⟨⟨Z336,Z3882,Z336,Z336⟩,Z1019,Z1782,Z2796⟩,⟨⟨Z530,Z4034,Z530,Z530⟩,Z1213,(R u101 Z1988 101),(R u121 Z3143 121)⟩,⟨Z690,Z1434,(R u101 Z2322 101),Z3351⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,Z922,Z1584,(R Z2563 u58 58)⟩,⟨⟨Z404,Z3918,Z404,Z404⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z1848 100),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨Z555,Z4069,Z555,Z555⟩,(R u121 Z1271 121),Z2052,Z3204⟩,⟨Z747,Z1470,(R u106 Z2367 106),Z3458⟩⟩,⟨⟨⟨Z178,Z3793,Z178,Z178⟩,Z945,Z1606,Z2630⟩,⟨⟨Z462,Z3944,Z462,Z462⟩,(R u85 Z1112 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2943 121)⟩,⟨⟨Z596,Z4134,Z596,Z596⟩,(R Z1338 u122 122),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3258⟩,⟨Z780,Z1510,Z2391,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,Z808,Z1542,Z2426⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,Z989,(R (R (R Z1734 u33 33) u36 36) u42 42),Z2682⟩,⟨⟨(R u106 Z504 106),Z3978,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u85 Z1168 85),(R u101 Z1941 101),(R (R Z3102 u108 108) u122 122)⟩,⟨(R Z665 u69 69),Z1422,(R u44 Z2230 44),Z3317⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R u1 Z92 1),(R u1 Z92 1)⟩,Z883,Z1561,(R Z2482 u108 108)⟩,⟨⟨(R Z349 u69 69),Z3895,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1029,(R u100 Z1796 100),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z539,(R (R Z4046 u56 56) u120 120),Z539,Z539⟩,(R Z1230 u120 120),(R u101 Z1998 101),Z3158⟩,⟨Z706,Z1438,Z2339,Z3412⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,Z926,Z1591,Z2580⟩,⟨⟨(R u1 Z415 1),Z3924,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1081 21),(R (R u100 Z1865 100) u108 108),(R u57 Z2924 57)⟩,⟨⟨Z559,(R (R Z4075 u56 56) u120 120),Z559,Z559⟩,(R Z1282 u81 81),(R u57 Z2083 57),(R Z3209 u122 122)⟩,⟨Z760,(R u85 Z1484 85),Z2371,Z3488⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3817,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z957 u17 17),(R (R Z1629 u28 28) u64 64),Z2643⟩,⟨⟨Z476,Z3952,Z476,Z476⟩,(R u21 Z1131 21),(R u37 Z1908 37),(R u121 Z3027 121)⟩,⟨⟨Z605,Z4140,Z605,Z605⟩,(R Z1362 u28 28),Z2170,Z3262⟩,⟨Z784,Z1514,Z2399,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,Z813,Z1546,Z2434⟩,⟨⟨(R Z298 u69 69),Z3873,(R Z298 u69 69),(R Z298 u69 69)⟩,Z996,(R u106 (R u100 Z1752 100) 106),(R u100 Z2689 100)⟩,⟨⟨Z515,Z4018,Z515,Z515⟩,Z1182,(R u37 Z1961 37),(R u57 Z3111 57)⟩,⟨Z671,Z1426,(R u37 Z2278 37),Z3323⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3694,(R u1 Z103 1),(R u1 Z103 1)⟩,Z898,Z1566,(R Z2486 u108 108)⟩,⟨⟨Z383,Z3903,Z383,Z383⟩,Z1039,(R u100 Z1800 100),Z2823⟩,⟨⟨Z544,Z4055,Z544,Z544⟩,Z1235,Z2020,(R (R Z3180 u58 58) u64 64)⟩,⟨Z718,Z1442,Z2349,Z3436⟩⟩,⟨⟨⟨Z158,Z3778,Z158,Z158⟩,(R Z930 u81 81),Z1597,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z440 65),Z3932,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1103 85),(R (R u100 Z1869 100) u108 108),(R u121 Z2935 121)⟩,⟨⟨Z563,Z4124,Z563,Z563⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2102 121),(R (R Z3233 u59 59) u64 64)⟩,⟨Z772,(R u85 Z1493 85),Z2375,Z3505⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3823,(R u100 Z187 100),(R u100 Z187 100)⟩,Z969,Z1638,Z2647⟩,⟨⟨(R u106 Z489 106),Z3958,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u21 Z1141 21),(R u37 Z1913 37),(R u121 Z3037 121)⟩,⟨⟨(R Z615 u108 108),Z4146,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z1366 u28 28) u59 59),Z2185,Z3294⟩,⟨Z789,Z1518,Z2411,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,Z794,Z1532,Z2416⟩,⟨⟨Z262,Z3841,Z262,Z262⟩,Z980,Z1646,(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z497,Z3965,Z497,Z497⟩,Z1154,(R u101 Z1934 101),Z3052⟩,⟨⟨Z622,Z4153,Z622,Z622⟩,Z1388,Z2215,Z3303⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,Z819,Z1553,Z2464⟩,⟨⟨Z333,Z3879,Z333,Z333⟩,(R Z1015 u28 28),Z1757,Z2771⟩,⟨⟨Z524,Z4031,Z524,Z524⟩,Z1199,(R u101 Z1985 101),(R u121 Z3132 121)⟩,⟨Z681,Z1431,(R u101 Z2313 101),Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3727,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z906 u17 17),Z1573,Z2541⟩,⟨⟨Z401,Z3915,Z401,Z401⟩,(R u85 Z1060 85),(R Z1817 u97 97),Z2850⟩,⟨⟨Z550,Z4062,Z550,Z550⟩,(R u57 Z1251 57),Z2046,Z3187⟩,⟨Z724,(R u21 Z1452 21),(R u106 Z2361 106),Z3446⟩⟩,⟨⟨⟨Z175,Z3787,Z175,Z175⟩,Z941,Z1602,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z449 65),Z3939,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1108 85),(R u101 Z1889 101),(R u121 Z2940 121)⟩,⟨⟨(R Z586 u28 28),Z4131,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1328,(R u106 Z2152 106),Z3245⟩,⟨Z777,Z1504,Z2388,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,Z804,Z1538,Z2421⟩,⟨⟨Z286,Z3860,Z286,Z286⟩,(R Z984 u81 81),Z1654,(R u100 Z2676 100)⟩,⟨⟨(R u106 Z501 106),Z3973,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u85 Z1159 85),(R u101 Z1938 101),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z648,Z4165,Z648,Z648⟩,Z1392,(R Z2220 u108 108),(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,Z823,Z1558,Z2475⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,Z1020,Z1785,Z2797⟩,⟨⟨Z531,Z4035,Z531,Z531⟩,Z1214,(R u101 Z1995 101),(R u121 Z3144 121)⟩,⟨Z692,Z1435,Z2325,Z3372⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,Z923,Z1586,(R Z2565 u58 58)⟩,⟨⟨Z405,Z3919,Z405,Z405⟩,(R u21 Z1077 21),(R u100 Z1850 100),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z556,Z4070,Z556,Z556⟩,(R u121 Z1274 121),(R u100 Z2055 100),(R Z3205 u122 122)⟩,⟨Z748,(R u85 Z1475 85),(R u106 Z2368 106),Z3460⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3797,(R u100 Z180 100),(R u100 Z180 100)⟩,Z946,Z1614,Z2639⟩,⟨⟨Z465,Z3945,Z465,Z465⟩,Z1128,Z1905,(R u121 Z2944 121)⟩,⟨⟨Z597,(R (R Z4137 u56 56) u120 120),Z597,Z597⟩,(R Z1339 u122 122),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3259⟩,⟨Z781,Z1511,Z2392,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,Z809,Z1543,Z2427⟩,⟨⟨Z291,Z3864,Z291,Z291⟩,Z990,(R u106 (R u100 Z1749 100) 106),(R u100 Z2683 100)⟩,⟨⟨(R u106 Z505 106),Z3979,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1170 85),Z1957,(R (R Z3104 u108 108) u122 122)⟩,⟨(R Z668 u69 69),Z1423,(R u44 Z2233 44),Z3318⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3670,(R u1 Z99 1),(R u1 Z99 1)⟩,Z894,Z1562,(R Z2483 u108 108)⟩,⟨⟨(R Z352 u69 69),Z3896,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1031,(R u100 Z1797 100),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z541,Z4047,Z541,Z541⟩,(R Z1232 u120 120),(R u101 Z2000 101),Z3167⟩,⟨Z707,Z1439,Z2343,Z3427⟩⟩,⟨⟨⟨Z146,Z3764,Z146,Z146⟩,Z927,Z1592,(R Z2588 u122 122)⟩,⟨⟨Z429,Z3925,Z429,Z429⟩,(R u21 Z1083 21),(R (R u100 Z1866 100) u108 108),(R u57 Z2925 57)⟩,⟨⟨Z560,Z4076,Z560,Z560⟩,Z1288,(R u121 (R u106 Z2093 106) 121),(R Z3210 u122 122)⟩,⟨Z761,(R u85 Z1487 85),(R u106 Z2372 106),Z3489⟩⟩,⟨⟨⟨Z184,Z3818,Z184,Z184⟩,(R Z959 u17 17),(R (R Z1631 u28 28) u64 64),Z2644⟩,⟨⟨(R Z481 u42 42),Z3953,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1132 21),(R u37 Z1909 37),(R u121 Z3028 121)⟩,⟨⟨Z612,Z4141,Z612,Z612⟩,(R (R Z1363 u28 28) u59 59),(R u44 Z2175 44),Z3263⟩,⟨Z785,Z1515,Z2401,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,Z814,Z1547,Z2435⟩,⟨⟨Z308,Z3874,Z308,Z308⟩,Z1001,(R u106 (R u100 Z1753 100) 106),(R u100 Z2693 100)⟩,⟨⟨Z518,Z4019,Z518,Z518⟩,Z1187,(R u37 Z1962 37),(R u57 Z3112 57)⟩,⟨Z672,Z1427,(R u101 Z2304 101),Z3325⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,Z899,Z1569,(R Z2487 u108 108)⟩,⟨⟨Z394,Z3908,Z394,Z394⟩,Z1040,(R u100 Z1801 100),Z2824⟩,⟨⟨Z545,Z4056,Z545,Z545⟩,(R u57 Z1239 57),Z2026,(R (R Z3181 u58 58) u64 64)⟩,⟨Z719,Z1443,(R Z2351 u42 42),Z3437⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3780,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z932 u81 81),Z1598,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z441 65),Z3933,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1104 85),(R (R u100 Z1870 100) u108 108),(R u121 Z2936 121)⟩,⟨⟨Z564,Z4125,Z564,Z564⟩,(R Z1313 u58 58),(R u121 Z2106 121),(R (R Z3234 u59 59) u64 64)⟩,⟨Z773,Z1496,Z2379,Z3508⟩⟩,⟨⟨⟨Z188,Z3825,Z188,Z188⟩,Z970,Z1640,Z2649⟩,⟨⟨Z491,Z3959,Z491,Z491⟩,(R u21 Z1142 21),(R u37 Z1915 37),(R u121 Z3038 121)⟩,⟨⟨(R Z616 u108 108),Z4147,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1370,Z2188,Z3296⟩,⟨Z790,Z1519,Z2412,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,Z1533,Z2417⟩,⟨⟨Z265,Z3854,Z265,Z265⟩,Z981,Z1648,(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R u106 Z498 106),Z3966,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1156 85),(R u101 Z1935 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z643 u5 5),(R (R Z4162 u56 56) u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1389,(R Z2217 u108 108),Z3306⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,Z820,Z1554,Z2465⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,Z1017,(R u106 Z1758 106),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z528,Z4032,Z528,Z528⟩,(R Z1205 u56 56),(R u101 Z1986 101),(R u121 Z3137 121)⟩,⟨Z684,Z1432,(R u101 Z2316 101),Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,(R u65 Z126 65),(R u65 Z126 65)⟩,Z920,Z1580,Z2554⟩,⟨⟨Z402,Z3916,Z402,Z402⟩,(R u85 Z1062 85),(R u100 Z1845 100),Z2851⟩,⟨⟨Z551,Z4063,Z551,Z551⟩,(R u121 Z1265 121),(R u100 Z2048 100),Z3198⟩,⟨Z736,(R u21 Z1455 21),(R u106 Z2362 106),Z3454⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3789,(R u100 Z176 100),(R u100 Z176 100)⟩,Z943,Z1603,(R Z2616 u59 59)⟩,⟨⟨Z455,Z3940,Z455,Z455⟩,(R u85 Z1109 85),(R u101 Z1891 101),(R u121 Z2941 121)⟩,⟨⟨Z592,Z4132,Z592,Z592⟩,(R Z1336 u122 122),(R u106 Z2161 106),Z3246⟩,⟨Z778,Z1506,Z2389,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,Z805,Z1539,Z2424⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,(R Z985 u81 81),Z1658,Z2677⟩,⟨⟨Z502,Z3974,Z502,Z502⟩,(R u85 Z1166 85),(R u101 Z1939 101),(R Z3100 u122 122)⟩,⟨⟨Z651,Z4166,Z651,Z651⟩,Z1393,(R Z2221 u108 108),(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,(R u1 Z89 1),(R u1 Z89 1)⟩,Z824,Z1559,Z2477⟩,⟨⟨Z344,Z3885,Z344,Z344⟩,Z1023,(R (R Z1787 u33 33) u36 36),Z2798⟩,⟨⟨Z532,Z4040,Z532,Z532⟩,Z1219,(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨Z694,Z1436,Z2329,Z3385⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,Z924,Z1588,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z408 1),Z3922,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1078 21),(R u100 Z1856 100),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z557,Z4071,Z557,Z557⟩,(R u121 Z1277 121),(R Z2061 u120 120),(R Z3206 u122 122)⟩,⟨Z749,(R u85 Z1481 85),Z2369,Z3465⟩⟩,⟨⟨⟨Z181,Z3810,Z181,Z181⟩,Z954,(R Z1627 u28 28),Z2641⟩,⟨⟨Z471,Z3946,Z471,Z471⟩,Z1129,(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z602,Z4138,Z602,Z602⟩,(R Z1340 u122 122),(R (R u106 Z2168 106) u122 122),Z3260⟩,⟨Z782,Z1512,Z2394,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,Z810,Z1544,Z2428⟩,⟨⟨(R Z295 u69 69),Z3866,(R Z295 u69 69),(R Z295 u69 69)⟩,Z993,(R u100 Z1750 100),(R u100 Z2687 100)⟩,⟨⟨Z506,Z3980,Z506,Z506⟩,(R u85 Z1171 85),Z1958,Z3105⟩,⟨(R Z669 u69 69),Z1424,(R u44 Z2242 44),Z3321⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R u1 Z101 1),(R u1 Z101 1)⟩,Z896,Z1563,(R Z2484 u108 108)⟩,⟨⟨Z353,Z3897,Z353,Z353⟩,Z1036,(R u100 Z1798 100),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z542,Z4049,Z542,Z542⟩,(R Z1233 u120 120),Z2009,Z3178⟩,⟨Z709,Z1440,Z2344,Z3432⟩⟩,⟨⟨⟨Z147,Z3775,Z147,Z147⟩,Z928,Z1595,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z434 65),Z3930,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1085 21),(R u100 Z1867 100),(R u57 Z2927 57)⟩,⟨⟨Z561,Z4077,Z561,Z561⟩,(R (R Z1310 u28 28) u58 58),(R u121 (R u106 Z2096 106) 121),Z3211⟩,⟨Z763,(R u85 Z1488 85),(R u106 Z2373 106),Z3500⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3820,(R u100 Z185 100),(R u100 Z185 100)⟩,Z967,(R (R Z1632 u28 28) u64 64),Z2645⟩,⟨⟨Z486,Z3954,Z486,Z486⟩,(R u21 Z1133 21),(R u37 Z1910 37),(R u121 Z3029 121)⟩,⟨⟨(R Z613 u108 108),(R (R Z4144 u56 56) u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R Z1364 u28 28) u59 59),(R u44 Z2177 44),Z3291⟩,⟨Z786,Z1516,Z2402,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,Z815,Z1549,Z2439⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,(R Z1011 u28 28),(R u100 Z1754 100),(R Z2695 u120 120)⟩,⟨⟨Z519,Z4024,Z519,Z519⟩,Z1190,(R u37 Z1970 37),(R u57 Z3117 57)⟩,⟨Z675,Z1428,(R u101 Z2307 101),Z3327⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,Z901,Z1570,(R u57 Z2490 57)⟩,⟨⟨Z395,Z3909,Z395,Z395⟩,Z1041,Z1808,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,(R u57 Z1242 57),(R (R Z2034 u36 36) u56 56),(R Z3183 u58 58)⟩,⟨Z720,Z1445,(R u106 Z2356 106),Z3439⟩⟩,⟨⟨⟨Z172,Z3783,Z172,Z172⟩,(R Z933 u81 81),Z1599,Z2594⟩,⟨⟨(R u65 Z443 65),(R (R Z3936 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1105 85),(R u37 Z1875 37),(R u121 Z2937 121)⟩,⟨⟨Z565,Z4126,Z565,Z565⟩,(R (R Z1314 u28 28) u58 58),(R u121 Z2109 121),(R (R Z3236 u59 59) u64 64)⟩,⟨Z774,Z1500,Z2382,Z3509⟩⟩,⟨⟨⟨Z247,Z3830,Z247,Z247⟩,Z971,Z1642,Z2651⟩,⟨⟨(R u106 Z492 106),Z3960,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u21 Z1143 21),Z1931,(R u121 Z3039 121)⟩,⟨⟨(R Z617 u108 108),(R (R Z4150 u56 56) u120 120),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1373,(R Z2196 u59 59),Z3297⟩,⟨Z791,Z1520,Z2413,Z3568⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
