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
private def s2500764 : Store4 := (node (node (node (node (node (lf 155655) (lf 7449600047) (lf 12986944727638820388896) (lf 155655)) (node (lf 7674566190327676371080) (lf 106115557073053) (lf 208915397443644) (lf 7674566190327676371080)) (node (lf 88520954929289) (lf 14027366537) (lf 3506487) (lf 88520954929289)) (node (lf 123705863938201) (lf 14430027926) (lf 3375485) (lf 123705863938201))) (node (node (lf 1105927) (lf 97318524493969) (lf 61029808136231) (lf 1105927)) (node (lf 86321931657363) (lf 69823216672799) (lf 3162371) (lf 86321931657363)) (node (lf 1286173) (lf 7315497029) (lf 3162443) (lf 1286173)) (node (lf 1368103) (lf 6241869853) (lf 105563317338136) (lf 1368103))) (node (node (lf 22541666164743) (lf 1499191) (lf 893005) (lf 22541666164743)) (node (lf 47830433718279) (lf 1441187619047702560) (lf 3178773) (lf 47830433718279)) (node (lf 7010483411371519295630) (lf 14027448519) (lf 3178845) (lf 7010483411371519295630)) (node (lf 1035927981531652230) (lf 53332690001999) (lf 139648580960286) (lf 1035927981531652230))) (node (node (lf 112709673787525) (lf 101717040758936) (lf 1666398938913718322) (lf 112709673787525)) (node (lf 100615985488019) (lf 1613957) (lf 3162411) (lf 100615985488019)) (node (lf 53328528777241) (lf 14027432081) (lf 3285391) (lf 53328528777241)) (node (lf 3288703013) (lf 140202833862863) (lf 1835104) (lf 3288703013)))) (node (node (node (lf 9798992004) (lf 11745419407) (lf 1153045214564941984) (lf 9798992004)) (node (lf 1543675923) (lf 69823350956091) (lf 69826438225983) (lf 1543675923)) (node (lf 828746454143238280) (lf 127557309087880) (lf 3277119) (lf 828746454143238280)) (node (lf 123705863905425) (lf 5973401625) (lf 3539325) (lf 123705863905425))) (node (node (lf 2617434119) (lf 106114751766673) (lf 13208364209916567142438) (lf 2617434119)) (node (lf 10537345173) (lf 106115691405495) (lf 3252619) (lf 10537345173)) (node (lf 121506840682651) (lf 14832738445) (lf 3293515) (lf 121506840682651)) (node (lf 56628540203047) (lf 12839366271999406604316) (lf 86871887822876) (lf 56628540203047))) (node (node (lf 92919001325703) (lf 1396149973036613654) (lf 69826438291535) (lf 92919001325703)) (node (lf 47832446984199) (lf 141300197728433) (lf 3408153) (lf 47832446984199)) (node (lf 8191210140077751713934) (lf 14966972615) (lf 3375457) (lf 8191210140077751713934)) (node (lf 10920940892388331913224) (lf 69825498701855) (lf 117659958689846) (lf 10920940892388331913224))) (node (node (lf 918828892453732493) (lf 1548349) (lf 25233784920) (lf 918828892453732493)) (node (lf 118208171532423) (lf 56630687883271) (lf 3309867) (lf 118208171532423)) (node (lf 53328528744465) (lf 6107586579) (lf 3391859) (lf 53328528744465)) (node (lf 7315234853) (lf 122610245099679) (lf 7315234853) (lf 7315234853)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 7315677221) (lf 4630585349)) (node (lf 84672462880915) (lf 35738356146207) (lf 141304358887615) (lf 84672462880915)) (node (lf 10404224882845128286226) (lf 181425459019852) (lf 3440961) (lf 10404224882845128286226)) (node (lf 8265006124671624773776) (lf 8255152219) (lf 3441023) (lf 8265006124671624773776))) (node (node (lf 11208302727) (lf 417811) (lf 1908841) (lf 11208302727)) (node (lf 1237015) (lf 140200686117047) (lf 3350935) (lf 1237015)) (node (lf 121508719763613) (lf 6376005711) (lf 3211601) (lf 121508719763613)) (node (lf 10847144912193109417990) (lf 15101305037) (lf 1277980) (lf 10847144912193109417990))) (node (node (lf 92919001325701) (lf 101167352037526) (lf 140203773452495) (lf 92919001325701)) (node (lf 100615582834835) (lf 9445602264933595480224) (lf 3490077) (lf 100615582834835)) (node (lf 53328528793629) (lf 1712209) (lf 3514795) (lf 53328528793629)) (node (lf 8560118005452542083208) (lf 52232641437727) (lf 139650191573046) (lf 8560118005452542083208))) (node (node (lf 113810124955783) (lf 4362575917) (lf 1007675) (lf 113810124955783)) (node (lf 1253401) (lf 15503843527) (lf 3211569) (lf 1253401)) (node (lf 123705863954589) (lf 12617996333166656897094) (lf 3408249) (lf 123705863954589)) (node (lf 1433647) (lf 140202699579551) (lf 1433647) (lf 1433647)))) (node (node (node (lf 10000375941) (lf 35737416605713) (lf 1603340847951675428) (lf 10000375941)) (node (lf 1946361877) (lf 69823216705591) (lf 141304358772929) (lf 1946361877)) (node (lf 120407060603027) (lf 1679437) (lf 3293509) (lf 120407060603027)) (node (lf 368677) (lf 122060556427418) (lf 1179664) (lf 368677))) (node (node (lf 13356032135) (lf 169328817618980) (lf 860201) (lf 13356032135)) (node (lf 17044108140551) (lf 140200551833775) (lf 3547567) (lf 17044108140551)) (node (lf 8117414157133615890572) (lf 5302181903) (lf 3359063) (lf 8117414157133615890572)) (node (lf 127004935774343) (lf 1008927827197264028) (lf 117658348077086) (lf 127004935774343))) (node (node (lf 11342585993) (lf 101717107875993) (lf 1007667) (lf 11342585993)) (node (lf 118208171548823) (lf 5167947781) (lf 3375401) (lf 118208171548823)) (node (lf 35736342749201) (lf 1513254010252525584) (lf 3359079) (lf 35736342749201)) (node (lf 1433773) (lf 123710025195679) (lf 139650862661696) (lf 1433773))) (node (node (lf 1187857) (lf 4362575901) (lf 8255283293) (lf 1187857)) (node (lf 10330573015638421454856) (lf 15503777927) (lf 3506485) (lf 10330573015638421454856)) (node (lf 106113677910161) (lf 122609976533143) (lf 3506553) (lf 106113677910161)) (node (lf 4228243495) (lf 53332690018337) (lf 4228243495) (lf 4228243495))))) (node (node (node (node (lf 141838207991812) (lf 91277957943850287122137102) (lf 141302345474257) (lf 141838207991812)) (node (lf 7674638247921714299016) (lf 1564735) (lf 208915397312572) (lf 7674638247921714299016)) (node (lf 101715631349911) (lf 127557309087940) (lf 3522871) (lf 101715631349911)) (node (lf 106113677893777) (lf 122060220711062) (lf 3391869) (lf 106113677893777))) (node (node (lf 1543577607) (lf 106114751783057) (lf 13208364209916567371846) (lf 1543577607)) (node (lf 10268876947) (lf 96111964126363120197550110) (lf 3187075) (lf 10268876947)) (node (lf 51129505521685) (lf 7315628109) (lf 3195211) (lf 51129505521685)) (node (lf 30239724216359) (lf 6510321741) (lf 123155503644696) (lf 30239724216359))) (node (node (lf 22541666230281) (lf 1396149973036711974) (lf 892973) (lf 22541666230281)) (node (lf 47832447000599) (lf 1441187619047604256) (lf 3227925) (lf 47832447000599)) (node (lf 8191075032088930599054) (lf 14966989007) (lf 3293533) (lf 8191075032088930599054)) (node (lf 1384489) (lf 69825498701911) (lf 126455112319016) (lf 1384489))) (node (node (lf 112710479126669) (lf 4228358203) (lf 25233784920) (lf 112710479126669)) (node (lf 118208171532435) (lf 13758931077) (lf 3195179) (lf 118208171532435)) (node (lf 35736342732817) (lf 15101206673) (lf 3342703) (lf 35736342732817)) (node (lf 4094042157) (lf 123710025097375) (lf 1884262) (lf 4094042157)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 1153045214564843680) (lf 1089541)) (node (lf 82814444134824463330082835) (lf 35738356211759) (lf 1720444884832075870) (lf 82814444134824463330082835)) (node (lf 828750302635278472) (lf 127557309071496) (lf 3309887) (lf 828750302635278472)) (node (lf 123708011454617) (lf 6510288921) (lf 3359103) (lf 123708011454617))) (node (node (lf 4764917767) (lf 106114751733905) (lf 130857454854342) (lf 4764917767)) (node (lf 10268876933) (lf 106115691405471) (lf 3260675) (lf 10268876933)) (node (lf 103914386186381) (lf 8707854109071898083468) (lf 3342667) (lf 103914386186381)) (node (lf 56628540137479) (lf 15101305051) (lf 100066027552796) (lf 56628540137479))) (node (node (lf 10268778631) (lf 855785096552431766) (lf 69826438291503) (lf 10268778631)) (node (lf 84022336846697872777953286) (lf 141300197695649) (lf 3490073) (lf 84022336846697872777953286)) (node (lf 1318945) (lf 16040845519) (lf 3408225) (lf 1318945)) (node (lf 128105521225897) (lf 69825364451415) (lf 123157516910646) (lf 128105521225897))) (node (node (lf 87420906365063) (lf 4362575931) (lf 25233784920) (lf 87420906365063)) (node (lf 118209782210711) (lf 1468220762757849094) (lf 3326251) (lf 118209782210711)) (node (lf 53330676293657) (lf 1522266157846519826) (lf 3539315) (lf 53330676293657)) (node (lf 7315365933) (lf 140202699612319) (lf 7315365933) (lf 7315365933)))) (node (node (node (lf 2483200005) (lf 26941189333009) (lf 7315726373) (lf 2483200005)) (node (lf 1220629) (lf 69823350956079) (lf 140754603065566) (lf 1220629)) (node (lf 87421711769747) (lf 1695949) (lf 3522881) (lf 87421711769747)) (node (lf 1351717) (lf 104576584825608357357961242) (lf 3539327) (lf 1351717))) (node (node (lf 11208351879) (lf 3959873587) (lf 860263) (lf 11208351879)) (node (lf 17044108140563) (lf 106115691307167) (lf 3416479) (lf 17044108140563)) (node (lf 6936696433977169445004) (lf 7449747535) (lf 3293521) (lf 6936696433977169445004)) (node (lf 100617059377319) (lf 15101304989) (lf 139648446742556) (lf 100617059377319))) (node (node (lf 10268778629) (lf 104465886920854) (lf 131407076245678) (lf 10268778629)) (node (lf 118207768879251) (lf 9445602264933327044768) (lf 3211559) (lf 118207768879251)) (node (lf 18144022437905) (lf 53331750412305) (lf 3391845) (lf 18144022437905)) (node (lf 8560118009301034123400) (lf 69825364418591) (lf 117660629778496) (lf 8560118009301034123400))) (node (node (lf 113811198828687) (lf 4362575901) (lf 8523833435) (lf 113811198828687)) (node (lf 48929945346069) (lf 13893165191) (lf 3375413) (lf 48929945346069)) (node (lf 88521357598865) (lf 12617996333166656897046) (lf 3424633) (lf 88521357598865)) (node (lf 3288719399) (lf 140202699514015) (lf 3288719399) (lf 3288719399)))) (node (node (node (lf 11074183301) (lf 11215841098488869093392) (lf 1892455) (lf 11074183301)) (node (lf 1677893637) (lf 69823216705567) (lf 17249059040) (lf 1677893637)) (node (lf 837756402579759250) (lf 6241787981) (lf 3342661) (lf 837756402579759250)) (node (lf 303109) (lf 1810525) (lf 139647641436176) (lf 303109))) (node (node (lf 7305658333200028598407) (lf 169328817618964) (lf 15638257833) (lf 7305658333200028598407)) (node (lf 30238650343447) (lf 140200551833759) (lf 3383707) (lf 30238650343447)) (node (lf 1302559) (lf 7449862223) (lf 3424599) (lf 1302559)) (node (lf 100617059360903) (lf 1826911) (lf 123155906297886) (lf 100617059360903))) (node (node (lf 11342651529) (lf 106115288604825) (lf 811091) (lf 11342651529)) (node (lf 100615582834823) (lf 178125984538628) (lf 3408169) (lf 100615582834823)) (node (lf 53330676293663) (lf 15101206735) (lf 3424615) (lf 53330676293663)) (node (lf 1532077) (lf 123710025162959) (lf 126458199326806) (lf 1532077))) (node (node (lf 44532435656713) (lf 499757) (lf 8255283261) (lf 44532435656713)) (node (lf 10330573015638421438472) (lf 127008023044231) (lf 3522869) (lf 10330573015638421438472)) (node (lf 123708011454623) (lf 14899929286) (lf 3539321) (lf 123708011454623)) (node (lf 3154436111) (lf 12986944728738600517712) (lf 3154436111) (lf 3154436111))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 1153045214564942032) (lf 1106053)) (node (lf 7674638256168252850316) (lf 35738356244535) (lf 208914457788476) (lf 7674638256168252850316)) (node (lf 720660063086346376) (lf 114362498449544) (lf 3211583) (lf 720660063086346376)) (node (lf 123708011454621) (lf 6510288983) (lf 3416479) (lf 123708011454621))) (node (node (lf 2617319431) (lf 106114751766697) (lf 13208364209916567371814) (lf 2617319431)) (node (lf 10537312403) (lf 96114251527134608856825886) (lf 3195139) (lf 10537312403)) (node (lf 51131384602653) (lf 14027432133) (lf 3244363) (lf 51131384602653)) (node (lf 30239321546759) (lf 6510321693) (lf 126454038577176) (lf 30239321546759))) (node (node (lf 9740061023700435124228) (lf 1396149973036711958) (lf 1941676) (lf 9740061023700435124228)) (node (lf 47832446984211) (lf 1441187618913386528) (lf 3211543) (lf 47832446984211)) (node (lf 8191210140627843104918) (lf 16040730831) (lf 3342685) (lf 8191210140627843104918)) (node (lf 10920940892388331929636) (lf 53332690001951) (lf 1376296) (lf 10920940892388331929636))) (node (node (lf 95118293049477) (lf 12819325083) (lf 3080296) (lf 95118293049477)) (node (lf 118209782145171) (lf 1630279) (lf 3244331) (lf 118209782145171)) (node (lf 53328528777233) (lf 6107619411) (lf 3482023) (lf 53328528777233)) (node (lf 7315267629) (lf 140202833862815) (lf 139653412798566) (lf 7315267629)))) (node (node (node (lf 1409359877) (lf 16040452239) (lf 1153045214430625952) (lf 1409359877)) (node (lf 10134659219) (lf 35738356211743) (lf 1720444884832075838) (lf 10134659219)) (node (lf 828750302635262088) (lf 745549) (lf 3375425) (lf 828750302635262088)) (node (lf 7084274890716363292816) (lf 6376104027) (lf 3383707) (lf 7084274890716363292816))) (node (node (lf 4765048839) (lf 450611) (lf 1071984270166769830) (lf 4765048839)) (node (lf 10537312389) (lf 106115691372719) (lf 3293443) (lf 10537312389)) (node (lf 121506572230797) (lf 1695823) (lf 3359055) (lf 121506572230797)) (node (lf 10846928735012546469894) (lf 123709890977949) (lf 105563585773596) (lf 10846928735012546469894))) (node (node (lf 11342520455) (lf 104465954168998) (lf 1648378493358686254) (lf 11342520455)) (node (lf 84023517438318590189256710) (lf 7121298999747529801888) (lf 3522841) (lf 84023517438318590189256710)) (node (lf 18144022470681) (lf 14966972559) (lf 3440993) (lf 18144022470681)) (node (lf 6789194545579406164104) (lf 52232909938719) (lf 126456051843126) (lf 6789194545579406164104))) (node (node (lf 96217938927759) (lf 4362575931) (lf 1040507) (lf 96217938927759)) (node (lf 118209782145159) (lf 1468229558850871302) (lf 3440943) (lf 118209782145159)) (node (lf 88521357631641) (lf 14765555860) (lf 3252619) (lf 88521357631641)) (node (lf 11879686285) (lf 140202699579599) (lf 11879686285) (lf 11879686285)))) (node (node (node (lf 4630683653) (lf 35737416622097) (lf 1603340847951921188) (lf 4630683653)) (node (lf 1677893651) (lf 69823350956063) (lf 140754602934462) (lf 1677893651)) (node (lf 102815008792731) (lf 1794255) (lf 3547567) (lf 102815008792731)) (node (lf 3020234789) (lf 14832853147) (lf 85771570872336) (lf 3020234789))) (node (node (lf 11208417415) (lf 3691405331) (lf 7047274537) (lf 11208417415)) (node (lf 30238247673875) (lf 140200686117023) (lf 3449251) (lf 30238247673875)) (node (lf 8117414157133615939732) (lf 6375989319) (lf 3277139) (lf 8117414157133615939732)) (node (lf 100616656707719) (lf 123709890863261) (lf 100066161770526) (lf 100616656707719))) (node (node (lf 11342520453) (lf 106115288719529) (lf 1007715) (lf 11342520453)) (node (lf 87421443301511) (lf 9445602263833815416992) (lf 3227943) (lf 87421443301511)) (node (lf 35736342749209) (lf 53331750395921) (lf 3457381) (lf 35736342749209)) (node (lf 8560118009301034107016) (lf 123710025195735) (lf 126456722931776) (lf 8560118009301034107016))) (node (node (lf 927837190414786694) (lf 532541) (lf 8523833403) (lf 927837190414786694)) (node (lf 10330573015638421454868) (lf 15503909063) (lf 3391797) (lf 10330573015638421454868)) (node (lf 106113677910169) (lf 12617969311018801217558) (lf 3449251) (lf 106113677910169)) (node (lf 4228259887) (lf 1843297) (lf 4228259887) (lf 4228259887)))) (node (node (node (lf 13221798021) (lf 11215908654132681342992) (lf 61029942616103) (lf 13221798021)) (node (lf 1946329093) (lf 34638307647519) (lf 17249059008) (lf 1946329093)) (node (lf 981886983952629915) (lf 7315529805) (lf 3293511) (lf 981886983952629915)) (node (lf 95119098552453) (lf 6510321755) (lf 86871619387416) (lf 95119098552453))) (node (node (lf 1122313) (lf 169328146415636) (lf 15638249640) (lf 1122313)) (node (lf 47830836387863) (lf 1581121) (lf 3227913) (lf 47830836387863)) (node (lf 88521357615255) (lf 7449731087) (lf 3490135) (lf 88521357615255)) (node (lf 1035927981531660455) (lf 53332690034775) (lf 126454441230366) (lf 1035927981531660455))) (node (node (lf 15944059559941) (lf 105565532897448) (lf 811059) (lf 15944059559941)) (node (lf 118207768879239) (lf 1679557) (lf 3457321) (lf 118207768879239)) (node (lf 18143888220177) (lf 14027448465) (lf 3457383) (lf 18143888220177)) (node (lf 1532079) (lf 140202833862871) (lf 1753174) (lf 1532079))) (node (node (lf 44533509398537) (lf 499741) (lf 7315628093) (lf 44533509398537)) (node (lf 88520954929301) (lf 1035945575865442438) (lf 3359031) (lf 88520954929301)) (node (lf 88521223381137) (lf 122060220711062) (lf 3187075) (lf 88521223381137)) (node (lf 7449468967) (lf 12986944728738600517664) (lf 7449468967) (lf 7449468967))))) (node (node (node (node (lf 1204359) (lf 12819226791) (lf 1013431976714698912) (lf 1204359)) (node (lf 7674638256168252833928) (lf 35738356244511) (lf 2089087) (lf 7674638256168252833928)) (node (lf 828750302635278484) (lf 127556637982856) (lf 3244351) (lf 828750302635278484)) (node (lf 106113677861009) (lf 53332287348761) (lf 3441021) (lf 106113677861009))) (node (node (lf 4764803079) (lf 97318390276241) (lf 13208337187768711561254) (lf 4764803079)) (node (lf 86321931657349) (lf 96114251522628260181950494) (lf 3227907) (lf 86321931657349)) (node (lf 85835946946058649289785356) (lf 14832771277) (lf 3260747) (lf 85835946946058649289785356)) (node (lf 56628540153895) (lf 6241755165) (lf 1245208) (lf 56628540153895))) (node (node (lf 9731907719) (lf 1396146124410372118) (lf 1957999) (lf 9731907719)) (node (lf 47832447049751) (lf 106115557171377) (lf 3277079) (lf 47832447049751)) (node (lf 8191210140627843072142) (lf 14027448463) (lf 3318163) (lf 8191210140627843072142)) (node (lf 10920940888539839889416) (lf 69825498701903) (lf 105565330604086) (lf 10920940888539839889416))) (node (node (lf 918828891648401540) (lf 104466222637210) (lf 3080280) (lf 918828891648401540)) (node (lf 100615985488007) (lf 56630687948871) (lf 3260715) (lf 100615985488007)) (node (lf 53330676293661) (lf 5839151123) (lf 3359091) (lf 53330676293661)) (node (lf 4094009381) (lf 140202699612375) (lf 2080894) (lf 4094009381)))) (node (node (node (lf 2483101701) (lf 8781505959783715618958) (lf 843875) (lf 2483101701)) (node (lf 10403111059) (lf 69823350956087) (lf 1720444884831944766) (lf 10403111059)) (node (lf 1269787) (lf 745551) (lf 3408193) (lf 1269787)) (node (lf 8264866511433774596240) (lf 6241869907) (lf 3408255) (lf 8264866511433774596240))) (node (node (lf 10134560903) (lf 483379) (lf 127558852591782) (lf 10134560903)) (node (lf 702645114753925252) (lf 106115691372703) (lf 3326211) (lf 702645114753925252)) (node (lf 121506840682637) (lf 5436465223) (lf 3178833) (lf 121506840682637)) (node (lf 10847144907794660253702) (lf 14832853149) (lf 126454307012636) (lf 10847144907794660253702))) (node (node (lf 9731907717) (lf 104465954168982) (lf 1648386740299874350) (lf 9731907717)) (node (lf 87421443301523) (lf 9445602264933595545760) (lf 3293467) (lf 87421443301523)) (node (lf 35736342749213) (lf 16040714383) (lf 3490145) (lf 35736342749213)) (node (lf 8560081976655523119240) (lf 69825364418639) (lf 1490998) (lf 8560081976655523119240))) (node (node (lf 113810124972175) (lf 499771) (lf 1007707) (lf 113810124972175)) (node (lf 6715326495144419672198) (lf 14430101703) (lf 3178801) (lf 6715326495144419672198)) (node (lf 106113677910173) (lf 1761367) (lf 3375481) (lf 106113677910173)) (node (lf 15906250925) (lf 122609976598687) (lf 15906250925) (lf 15906250925)))) (node (node (node (lf 10000343173) (lf 26941055115281) (lf 1603338648525766692) (lf 10000343173)) (node (lf 1946329107) (lf 34638576148511) (lf 140203706269886) (lf 1946329107)) (node (lf 120407194837147) (lf 14631420108) (lf 3227973) (lf 120407194837147)) (node (lf 335909) (lf 14967070875) (lf 86871082516496) (lf 335909))) (node (node (lf 13355901063) (lf 3422855189) (lf 7047274537) (lf 13355901063)) (node (lf 47830433718291) (lf 140200551866551) (lf 3514795) (lf 47830433718291)) (node (lf 8117414157133615939724) (lf 7449731143) (lf 3293523) (lf 8117414157133615939724)) (node (lf 127005875314855) (lf 14832738461) (lf 105563719991326) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 106115288719513) (lf 1007699) (lf 92919001391241)) (node (lf 100615985504407) (lf 1613893) (lf 3309863) (lf 100615985504407)) (node (lf 53328528793625) (lf 12396644407632502292496) (lf 3539301) (lf 53328528793625)) (node (lf 163831125229612) (lf 140202833862875) (lf 1572928) (lf 163831125229612))) (node (node (lf 927837191354310790) (lf 4362575917) (lf 8255135803) (lf 927837191354310790)) (node (lf 10330573011789929414664) (lf 14430036103) (lf 3473717) (lf 10330573011789929414664)) (node (lf 123705863954585) (lf 12617996333166656798742) (lf 3473785) (lf 123705863954585)) (node (lf 7449485359) (lf 53332690051105) (lf 7449485359) (lf 7449485359)))) (node (node (node (lf 7231862348606289805445) (lf 106114751783081) (lf 57731273252903) (lf 7231862348606289805445)) (node (lf 10182728842672787832836) (lf 69823216672815) (lf 17248813248) (lf 10182728842672787832836)) (node (lf 981886983818403986) (lf 6241755205) (lf 3342663) (lf 981886983818403986)) (node (lf 11544076420) (lf 53332555816989) (lf 100065759117336) (lf 11544076420))) (node (node (lf 13745036271623) (lf 169328817504276) (lf 1941613) (lf 13745036271623)) (node (lf 30238247673863) (lf 1441187619047702576) (lf 3490067) (lf 30238247673863)) (node (lf 105014032031895) (lf 100949364644900102929432590) (lf 3440987) (lf 105014032031895)) (node (lf 1035923583082487942) (lf 69825498701915) (lf 1294366) (lf 1035923583082487942))) (node (node (lf 86321394720901) (lf 105565532897432) (lf 679987) (lf 86321394720901)) (node (lf 118209782161559) (lf 13758931077) (lf 3522857) (lf 118209782161559)) (node (lf 35736342732825) (lf 15101206733) (lf 3211631) (lf 35736342732825)) (node (lf 12483674284) (lf 123710025162911) (lf 139652339056726) (lf 12483674284))) (node (node (lf 6493974569610265067656) (lf 106115557187741) (lf 208915397443676) (lf 6493974569610265067656)) (node (lf 101715094462613) (lf 14027382981) (lf 3424567) (lf 101715094462613)) (node (lf 106113677893785) (lf 14899929238) (lf 3219847) (lf 106113677893785)) (node (lf 4228243471) (lf 12986944728738332016672) (lf 4228243471) (lf 4228243471))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a60a7828d0581 0x172e2e483850b95 0xa842f5c46d091d 0x17be22b848e8bdb) (w 0x154a2f8c4990819 0xe1c1bb45538b0a 0xfb41bd45f3878a 0x17de2c685388beb)) (q (w 0x17e6213845d048d 0x17b22fdc58d09f9 0x16142c145fd8792 0x9122a5c54b0bff) (w 0x1644280848f08b2 0x14ec29e84b5096e 0x140622f8372896b 0x91229dc0a50011))) (q (q (w 0x1806063853d845a 0x162a301c0d906fd 0x181e2c086058b1a 0x33c304c0d50011) (w 0xf6c177837c819f 0x183604c823a8c17 0x77a2f9c0bd0be5 0x42a155c2ab0566)) (q (w 0x103c21142b382ea 0x184612d82b28c1f 0x184e2c5858d0add 0x1614287461588ce) (w 0x148e2bf85228c2f 0x11822a4c58d0a91 0x10222b3c4bb0ace 0xe141ff46198932)))) (q (q (q (w 0x187615d824a8c37 0x14e230fc2bb049d 0x12ec27945398a92 0x153e2a8854e8a93) (w 0xe02310c61709e9 0x115c245462385ea 0xe0a313c3710c4b 0x18a61f8838385ee)) (q (w 0x1432315c28f091d 0x5b42d6462d8b1a 0x16a2159c10b0566 0xacc2db862f82fe) (w 0x131406542b38216 0x13162fd850c8197 0x90a318c22503bd 0xdb20fdc1ff03f6))) (q (q (w 0x13f412141ff85ba 0x18ce116823c89fb 0x14a225bc4b709a1 0x75c18884e90a8e) (w 0xce419e862689a3 0xcf617b80088673 0x13ae0eb84b109d5 0x189e27a85850ae1)) (q (w 0x105a31ac63308ce 0xfc4301463788ba 0xebc1db83168c07 0xc1c19283088c73) (w 0x18f62c284f48c77 0xb741db80a506d9 0x19060d9824a8c7f 0x162a15bc2b703bd))))) (q (q (q (q (w 0x15d42b9462d8c5a 0x1194288c5110c87 0x15662c685588c8b 0x942274c4e903ad) (w 0x4641cc4647836e 0x17be2f783728c93 0x36c325c0d10011 0x193e1c283768c9b)) (q (w 0x161a328c4c50581 0xe9424145878aea 0x19561db81fe8ca7 0x195e05580a30011) (w 0x1602303c6070901 0xa3c24182430bf6 0x284004458188da 0xa3c32882428143))) (q (q (w 0x185e30b85828ca3 0x29c08646598582 0x16760ad859c8cb7 0x113418885230abd) (w 0x16442ba84fe8a47 0x157e247824309ff 0x13942c8c56d094d 0x1644292465d8006)) (q (w 0x120a2c8c3110006 0x120a32fc4b30b06 0x8b411c454b8a96 0x198e22a84148cc3) (w 0x105a332c22d0485 0x12c42574667832e 0x12c62368482895f 0xb0232cc6590905)))) (q (q (q (w 0x19a611d86218c42 0x12022a5c54b07f9 0x12e426646178c2e 0xb4c14082aa899b) (w 0xa335c16f05aa 0x13f2253c4a9094e 0x10c07c44a98976 0x13f6190847e8977)) (q (w 0x140a26fc4b909bd 0x45409b45038972 0x12e625c84fa826f 0x75a27dc65d03ad) (w 0x117412144e589ca 0x149629283108cbb 0x19b61f581170731 0x132627a85850991))) (q (q (w 0xa337c459091d 0x1372250c4a30942 0x5841fe44a38aca 0xfae1f5849689bb) (w 0x91a338c117062d 0xa3c32c4673845a 0xaec24b465988da 0x19de04d80fa8ceb)) (q (w 0x120a33cc1130269 0x160c11d867b88b2 0x51a259c4b309ea 0x2420a4c1490252) (w 0x4d2089c0a50226 0x188411c44f5822e 0x9f40a8854a8b07 0x1d610480748c43)))))) (q (q (q (q (q (w 0x16b2104c05b0219 0x115c1b8467d84fa 0x1a061ef84068cff 0xb12341c2d706d9) (w 0xa54247468584ea 0x116c211468787a6 0xf6c1bd468986ea 0x1a361ea837a8d17)) (q (w 0x22347c0e50701 0xf7424a469181ca 0xa040ef46938562 0xe4128469584fe) (w 0x112c2684697806e 0x81c0df46998892 0xe04128824f0d2e 0xf4c2f6420781be))) (q (q (w 0xb5415686948d2f 0xd7c206469b85a6 0x15262a4858a8d3b 0x196a2aec5650ab9) (w 0x15942aa458b80a6 0x42c00b81068aab 0x196e1cd836c8acb 0xb3c16a82290555)) (q (w 0x15ce2c385728557 0x11b423185878906 0x1a862fb856e8d3f 0x1a841b946a386ee) (w 0xac412646a188c6 0x1a4e24c86928d4b 0xdf2257c4af0005 0x31c2df437d87aa)))) (q (q (q (w 0xae415b46a78b9e 0xae6218830a856f 0xdfa354c40f0849 0x145428946ab87ba) (w 0x816102824a8a27 0x1fa28ac40f084d 0x156a018c0310066 0x814169455b8aea)) (q (w 0x181c2f54205855a 0x181e236848c8aeb 0xb0a343c46d0d0d 0x17aa161c4670a22) (w 0xcc03a46ad87a6 0x1d607486288067 0xce2155c1790555 0xe943104339879e))) (q (q (w 0x12b625680028c43 0xa252c4a50005 0x12fc04540038956 0x12ae27081d68117) (w 0x75a25fc4e303ad 0x13b410141d789ce 0x138629083108407 0xc42271c5270621)) (q (w 0x14ac18844e78a52 0xcfe296833e8623 0xdaa276c53706d5 0x14fc1c9436b8a6a) (w 0x14862b484608727 0xcfa230c56b08c1 0x1614290433f8b1a 0x132e2a884ca8a43))))) (q (q (q (q (w 0x12aa045c5510115 0x15f427044ab8afa 0x12962bf84a489c3 0x12f225fc57f097d) (w 0x15b426144bd8ada 0x13562b684d48987 0xa28bc56d0a2d 0x15840eb40038ac2)) (q (w 0x138e2b084e283af 0x1462267c547099d 0x151c28e45198a8e 0x149e2a385328a3b) (w 0x12b2294c5470a85 0x151c27344ad8a8e 0x13b62a384ec89cf 0x1062295c6450589))) (q (q (w 0x18dc11c4419832e 0xb84004452d832e 0x8c411784fa8a67 0x18f42a9852c8a6b) (w 0xa3406382448a5b 0x164c28182448a6f 0x8b415086970a7f 0xf8418b4543818e)) (q (w 0x189c11d43e187ae 0x154611684650a8f 0xb022b0c2b7049d 0x139a2b4c4650a22) (w 0x14da1e8c3d1079a 0x15ae2e78537845a 0x222b6c6450bd1 0x10cc2f1457d81b6)))) (q (q (q (w 0x161628884668aff 0x17fc20a845508fd 0x88c0ef44558aa6 0x2d425342298452) (w 0x18a60d386a88b1b 0x912001c003098d 0x18de05a84c7846a 0xc5a322c4a30aed)) (q (w 0x117c122469787ce 0x17d617785f48d5f 0x21a358c1a5048d 0x123a043c05f009e) (w 0x2fc2c646b38536 0x163617a85ae817f 0xe0a35ac0bb0489 0xac424d40e981d2))) (q (q (w 0x14221c1c2d5059a 0x98c35bc2a503ae 0x1aee23884828d73 0x1232348c0ed0d21) (w 0x13ba35ec1f503ee 0x14ba10ec21d0956 0xdea297c35909c2 0xbbc18b46bf85ea)) (q (w 0xb6c257851a8d83 0xdfa361c0150a37 0x7cc12446c581d6 0x7d412146c783ea) (w 0x1b2e0f184848d93 0x159a366c26d0d75 0xfc42ec44118822 0xac21346cf8b6e))))))) (q (q (q (q (q (q (w 0x7dc0f986a88057 0x15562aa85768d53 0x1b4619a833b0845 0x15ea015c0290055) (w 0xc341ac46d3899a 0x11d4247430d861e 0x1b4c23543598512 0x1b5e207802a8dab)) (q (w 0x122a36cc3f10b7d 0x1b6e1e383ff0666 0x1b7622181e30901 0x104236fc2890581) (w 0xa1c160441188f2 0x198c36e447984da 0x79436546638886 0x1b761f886c48d97))) (q (q (w 0x722370c6d501e9 0xd2418b46458c8a 0x11aa1a4c38106fe 0x91a288c2c50a22) (w 0x17d418b46e38176 0x11a42ae85768dcb 0x15de2b1844c8abb 0x20a136c26d0dbd)) (q (w 0x142415346df80ee 0x3b60768380854f 0x1814247450985ee 0x1ba614c82448dcf) (w 0x10d43148337084d 0x152a375c1a7081e 0x185c16046ed88da 0xf1c1df84e68c2f)))) (q (q (q (w 0x12a625484d8877f 0xff21aac3550801 0x17ec12246ef874a 0xfbc1bd46f18a1a) (w 0x82c22946f385de 0x1bd601783048417 0xffa37bc46d0915 0x6a412146d18da2)) (q (w 0x6ac12346f98516 0x139425680bf0df7 0xcbc21146fd89d2 0x1b4636886ff8666) (w 0xdea0d9c1b30499 0x190c231470187ce 0x12022a6c3fd0a9a 0xeac18b470384ea))) (q (q (w 0x102a383c3b10e0b 0x14e41b9470986b6 0x37c1bf453987fa 0x15361d2854c8e17) (w 0x18861e4846d0c41 0x17ac236865f0b1d 0x42a2c7c3a504fa 0xa04166465f81aa)) (q (w 0x38407380088503 0x9fc114866a8e1b 0xce619c833e84ff 0xb3213fc27f0555) (w 0x1a22155c1790452 0x14e219fc5f70ab2 0x19ae1ce83bd06ca 0x1a2613b86cb0589))))) (q (q (q (q (w 0x15ba365c0c306e9 0x914233870f8bf6 0x3d2389c22d0e23 0x5ac07a47158132) (w 0xf140a885388e2f 0xe541cb84088a73 0x2b4170836c872b 0x1144178842a8e33)) (q (w 0x41c02d825c8857 0x15c4232425d820a 0x1c7602d81088e37 0xbd4183471f84b6) (w 0x1c8e25c85568e43 0x1ad2392c2ef0701 0x140c3004727845a 0x1bc637882c08e53))) (q (q (w 0x1c9a315c46d0c55 0xdc1bf47278542 0x82c24a472b86f6 0x8b411d420b8926) (w 0x125622c87108927 0xb2e08282cb0211 0x3a2388c15707f9 0xd7c203472d87be)) (q (w 0x16162c282c48e5f 0xe62398c3e3080d 0xa3c122473387ae 0x8b43064735845a) (w 0x1ce60b382c08e6f 0x42a39dc1b703a1 0x1cfe06d873d8096 0xc2a3a0c2b10495)))) (q (q (q (w 0x1554235474380b6 0x5460a8854c8aab 0xb023a2c05b0215 0x1404123474784ea) (w 0x16041fb855e8e93 0x157e147846d0ca2 0x13422c0c21f0c61 0x6b2318c299053e)) (q (w 0x1d2e211842703fa 0x47a2cec16b0b39 0xd7c18b411f84ca 0x7323a6c35b04cb) (w 0x8ea3a7c01b002e 0x47c0a145358a6a 0x11b413e8652823f 0x194e13d84828287))) (q (q (w 0x114a3a8c1e90909 0x8e2106c20d069e 0x17fc31e827b0ea2 0x91c0168374869f) (w 0x15ec2b785030bee 0xcbc17647518192 0x1d5615681b28ea7 0xdca3abc6d301f5)) (q (w 0x10c07d46258c4a 0x1d6e1c284668eb3 0x12321b5c4e306d5 0xf0c24544e389fe) (w 0x57407d475d88da 0x1d8612d82088ebf 0x8e23b1c16907f9 0x1a0a3b2c57b0972)))))) (q (q (q (q (q (w 0x18f438d46838126 0x1da602d81048ecf 0x4323b5c3430819 0x188a3b6c25b00a2) (w 0x1d94233476f81a6 0x145621985148ecb 0x198a36bc4330dad 0x10d4314466383c2)) (q (w 0x1dc604683808c53 0x1554333c40f0ccd 0x151c23445558866 0x22401584fa8a8f) (w 0x8f411c81f504c6 0x12e43328247038a 0x69c116850309be 0x7140f182388ee7))) (q (q (w 0x8b426f84b90ee6 0x12a40e24773834e 0x69c21a86a90402 0x22425644a98c52) (w 0x105c12380150056 0x18f42a985fb047a 0x103c11684db09b2 0x560d38435032e)) (q (w 0x12e43b9800d0479 0xc8416d402b845a 0x155c20b84150022 0x146400a81c70056) (w 0x103c0d3843509d2 0x560cb822d0952 0xda623b836908c1 0xc84292851705b5)))) (q (q (q (w 0xb6c1b4851a85b7 0x105419081e5002a 0x1bac0158557082e 0x109c0e38027038a) (w 0xb6e20781a7086a 0x1d22190c19b0479 0x105a1b4c5fb0bee 0x1092230c23d0e46)) (q (w 0x11de0fb81f50cba 0x1b0a254c0c301ed 0x145e07d80f90112 0x91a28cc0b706e5) (w 0x43228dc0c5046a 0xca403445578316 0xf241e285de80d3 0x16e41e185c08c53))) (q (q (w 0xe1435046298c52 0x8b413a855e8cbb 0x1a863b584088abf 0x1bae15782550495) (w 0x332391c58708cd 0x33612282430052 0x17b4121c61308c9 0x1d2617a868c8c27)) (q (w 0x1dae05e83d30c49 0xf3605e83cd06e5 0x13423b9c51f05d9 0xff23bac3cb079e) (w 0x6ba3bbc3ff0636 0x17323bcc4ad09ae 0xa542f5477b8866 0x144c160477d8792))))) (q (q (q (q (w 0xa543be877f8b26 0x13540d6477d82b6 0x59c37741ad89ca 0xa7c27186648ddf) (w 0xdfa271c1a90896 0x154004478181ca 0x13842a083a88f07 0x32e25280ca89c3)) (q (w 0x15061e083bd0a49 0x17a215bc2b7092d 0x13161468245098a 0x17a617080ab06d9) (w 0xb841b680170609 0x8b406182448f0b 0x42c046810c8f0f 0x1e2e0d386648f13))) (q (q (w 0x11920a9c15301f1 0x522c3c46d0b0e 0x1e2c11c829903d6 0x15642fd863d045a) (w 0x136c2a9841509b2 0x5621a840f032e 0x14c26cc0ab0aad 0x155e055810c89b7)) (q (w 0xdda3c5c0c306d1 0x12bc3b9478d8186 0x91c22f86ca8ee7 0x1e4606283728f1f) (w 0x1e4e06980a30211 0x140c06186af0d95 0x1abe2b785f70af6 0x1e560f381eb0829)))) (q (q (q (w 0x6fc0de803901d9 0x3b623684808073 0x41a0dec39d0d31 0x140429f41bf8152) (w 0x1e5e0cb82388a7f 0x1e6604d80950df9 0x1e3205fc0bf09c9 0x8bc11c478d8786)) (q (w 0xf1c224848a8f37 0x44e0708112878f 0x129a3cec363080d 0x12ba0d2c4e5034a) (w 0x120205bc0b70182 0x17aa3cfc47104de 0x5ac3a342438486 0x13761d284dc8f43))) (q (q (w 0x30c01380250f1d 0x6bc25f84d28f1f 0xa4c14484e88f47 0xd561d183548f4b) (w 0x10923d3c0c9094d 0x4223d4c1f90402 0xc06647ab8156 0x3361a883048007)) (q (w 0x65c207802b038d 0x6fe0bf81be8057 0x2dc25782e906e9 0xe461c8856686eb) (w 0xdc419bc3370ded 0x1d4c1b84567879e 0x1eb622184808ea7 0x71c0e481f30361)))))))) (q (q (q (q (q (q (q (w 0x72613b87ac8363 0x93a0f9c2570e81 0x77a3a0c2570562 0x93c3d6c2a9055a) (w 0x1ec610984e48f5f 0xc42359c4750d65 0x1ac01d47b388e6 0x11d4131848e8077)) (q (w 0x1ede12b81068f6b 0x1e6a3d8c2170f61 0xa44272479b84de 0x31404547b9850e) (w 0x10a634c84288117 0x32a263c0c5098d 0xa2c27440cb8112 0x1ef61ad83168f77))) (q (q (w 0x5be2eb816f0b61 0x178202cc0590609 0x1ca42bd47bf8932 0x1f062c082cc8e53) (w 0x1602317c1750c5d 0xb5616a82cf0552 0x354038811f028d 0x1f0e13a8484823f)) (q (w 0x120c3e2c4590471 0x83610681468f8f 0x5ce0b681730b29 0x5cc2d4817d0b2d) (w 0x1b6036807e82e7 0x16da03fc03f01f1 0x1b820bec62f02da 0x1f020a6c0bd029a)))) (q (q (q (w 0x8941404595822a 0x66411c42818ac2 0x7e40d7462f84e2 0x131e28d84c7035f) (w 0xc5a28dc1b70499 0x1a542ca47c187c6 0x1af635e82be8b2b 0x1a521a8c35107fd)) (q (w 0x87e16a869b043e 0xb5606b8177020d 0xb7e1af82df0609 0x1d3a34dc4a70a81) (w 0x943bc41c18382 0x8de11b84168e9f 0xbf235ec2930d79 0xd06183830b0682))) (q (q (w 0xc423e4c4470859 0x9421347cb816e 0x8ac1f180328f9b 0x165416681450282) (w 0xabc37586410d2a 0x1ae2019c255030a 0xfea115c24703f2 0x55407a42cd8ea6)) (q (w 0x1d4e0f386b88b2b 0x164617482e70b21 0x1f223e7c1ab09f5 0x8840ef47c985ca) (w 0x10ec39d4221844e 0x1cee14287ba844f 0x12ea2cac0bd0b29 0x5a43ac44bb82d2))))) (q (q (q (q (w 0x1eee25c823e8eb3 0x74a3e8c4390b89 0x8a403347d38b02 0x1f56178842c80cf) (w 0x1f22316c62d0cdd 0xa2434c466f8342 0x2023e4c48f0916 0xd4c1ff435d86ba)) (q (w 0x1f6602080f88faf 0x19d23edc22f09a1 0x83615d80d7041a 0x19a20cac1950471) (w 0x4840be42bb8c5a 0x18b621a866682fb 0xf32333c1890f39 0xe2425443cd86ca))) (q (q (w 0x19d61c3878c8953 0x87a045c2350115 0x1c08f421f84aa 0x47e0d48476800f) (w 0x131a0a6c0990299 0x65c16d42358002 0x22e1b3808a85b7 0x532003c315000d)) (q (w 0x128c16d414d8712 0xaec16042db8ab2 0x1be037835c8577 0xd7621c84330b85) (w 0x1cc223bc4370b89 0x10cc2f2435b86b6 0x119c36980f48947 0x170e21985a4898f)))) (q (q (q (w 0xdb2369c0c106e5 0x15e4233401b8036 0x1b5407d47318996 0x17c05681388dab) (w 0x75e0eb82a68f1b 0xe4a153c2950575 0xaee1e5836508e6 0x1e8a239c22f0475)) (q (w 0x7e43c781e704c6 0x1e1c12384a90926 0x140c26684b90bee 0x18d4233857b0ade) (w 0x79e1c480c3045a 0x19d41b4866f0c49 0x12a6052867884c7 0x9c411f81e10589))) (q (q (w 0x17dc30282628cdf 0x193a131c3c30186 0x19e60648247005a 0xdb23cec0c10fb1) (w 0xd941b945338a66 0x27a3eec3cb0fb3 0x1e42250c4a10982 0xd9c1b9479186ce)) (q (w 0x202065c4a10196 0xd1418b408180d6 0x3243584325864a 0x14b4341823e868b) (w 0x15de27585768d07 0x8c611f82310d85 0x132607a84c90925 0x11a2358c29d0f45)))))) (q (q (q (q (q (w 0x1a8c23447298e52 0xb5c20c46a3818e 0x2be04680ae8f47 0xaa3efc35f0809) (w 0x13a2015c4df034e 0x14fc2f747e18532 0xa8406384b5896a 0x17be3c884a08a7f)) (q (w 0x65c3cb82310a59 0x122c100844c8463 0x4940918550889b 0x122e3268108824b) (w 0x1e9a296c5e90152 0xa1425f40c5818a 0x26c04a84ae8f4f 0x135e28e84d68fc7))) (q (q (w 0xdda3c1c04d0f05 0xda62fb8369083e 0x93220fc4330ba9 0x14fa3e9c7d30552) (w 0x31437d453f87a6 0xa1439d84e5095a 0x3041748376818b 0x14661b3851885d3)) (q (w 0x17dc19f848906ed 0x30c235856f0d5e 0xaa4133433f8712 0x1226373856e84cf) (w 0x123a357c0890941 0x188a23ac4750532 0x10ec21746e781be 0xf7435f442f85ea)))) (q (q (q (w 0x1eae02987aa8df7 0x152a3f2c57308c9 0x6923f3c3a504fa 0xe8425041a58346) (w 0x101a250c4a70a4a 0xdc23f4c3d90756 0x1bfe37f833108b6 0xdea320c2550c81)) (q (w 0x1c223f5c3db05de 0x10c0a947ed87b6 0x1fbe387866482a7 0x1cda336c3af0cd9) (w 0x3407a473784fa 0xabc12747f181f2 0x65613d81948fe7 0x32a0b2c1650a99))) (q (q (w 0xe7418840cb8bde 0x9401384268feb 0x24236bc6d701f2 0x1c3c36347f781ca) (w 0x13ea363c2c308ce 0x1fc407c8233004a 0x133436382450492 0x119c2bd85030c6e)) (q (w 0x8ce139877c804b 0x732124c2750ef9 0x9d43b24637833a 0x1c3e19184e08d8f) (w 0x11a21dac3b50e5d 0xec434e4437886e 0x12641ee840a8d3b 0x13cc16d84f68e5f))))) (q (q (q (q (w 0xecc1b642db845a 0x1d961d5840889ef 0x12b41b283cb0da5 0x26c04c80950752) (w 0xeec1a845298a52 0x1bc21a8c37b060a 0x162369c22d04ea 0xf41a8405986c6)) (q (w 0x2c4266854f01f2 0xd461c0857b0af2 0x82232dc0930cb5 0x1c8a3bec25b02fe) (w 0x5dc00347f988b2 0xf6c39547fb87c6 0x1ff61ea872a87b7 0x129230cc18b0c31))) (q (q (w 0x156c10147ff812a 0xf5c1324203884a 0x156e20486a1081a 0x1e5a040c0470101) (w 0x19ee31e85ff0cf6 0x1a8631e85ff0f8d 0x160a00dc01d0035 0x86439d401d84ea)) (q (w 0x1c1e383801a8b07 0x7ae0f581e50b09 0x8fa3e3c73101f1 0x692400c09904fa) (w 0x65404a809b04de 0x12e412386330cc2 0x1b1a0d2c22d0a06 0x1fc10d4633845a)))) (q (q (q (w 0x12fc25684f10182 0xb1416081f509d2 0x13c6322846480ff 0xdfa115c22b0489) (w 0x2a427b464587aa 0x1b1e1d9840689ef 0x8b40af80990cd1 0x18ac19d848c9007)) (q (w 0x25c01486050942 0x1bc41d3850d0026 0x1964160801d0cd2 0x200c236822d0ca2) (w 0x183a250c279051e 0xc541dc455d8aba 0xf0c376462b8626 0x29e05381048cb3))) (q (q (w 0xdb2376c75708cd 0x9d42b643018602 0x1d5e147848c8adb 0x5261a381490c55) (w 0x2ec23384950911 0xffa1a3c2a10716 0x21a244c3c902ae 0x17c03740878452)) (q (w 0xf241a3406f809e 0x1136226848e868f 0x94217dc2fb0701 0xf24388449581ca) (w 0x200e3d4848c8e23 0x1ed426882770545 0x11b424786f70402 0x145213bc4e70a16))))))) (q (q (q (q (q (q (w 0x67400f47b58342 0x1a5409b480583be 0x1f9a09bc2230452 0x1a44311422388da) (w 0x1b5c27d422985c2 0x1ffa27dc40f0d52 0xcbc37f46a98136 0x26c00786348dff)) (q (w 0xd8404047e78cee 0xb8c030832a8fff 0xa4414384aa80c3 0x19f613a867c8523) (w 0xe340fb83230a45 0xafc25887030676 0x143c2c4848f091a 0x13cc31e84b90c0a))) (q (q (w 0x148a403c27508da 0x12340fb833b071a 0x15ec28982bf091e 0x1c0c191856f0c0a) (w 0x17fc13a84b108da 0x96432341f78ae2 0x7d418e84d0857f 0x1b3416282c1090a)) (q (w 0x135c0d7433b8d12 0x2643af448d85da 0x9140d7824689af 0x148e12a8754835f) (w 0x1a262f582010ded 0x1902362c3df0d89 0xec43ef42ad855a 0x1cbe0c5872e8c83)))) (q (q (q (w 0x12323aac0eb0fe5 0xd0c0a4448d805a 0x4de0c181368293 0xaa131c38704c5) (w 0x18f4118402b886a 0x10d621986d68463 0x7fa27dc43309f5 0x10cc2de46d7814a)) (q (w 0x44608882ba8ebf 0x158c18883cb0899 0x7a433042bb8f66 0x15ec25c827b01da) (w 0x120a3d9c5710bfe 0xada1c6c46f071a 0x76e0ed81dd08a6 0x183215bc6c90389))) (q (q (w 0x18c3ff445384fa 0x44006846080c7 0x5433081c705b6 0x65c207822d034e) (w 0x461ee872a801b 0x1b2c1b983c10919 0xcd419b40158186 0xc441ce835685b7)) (q (w 0xcc437b431b8636 0x1ecc23343358666 0xd5e13a8584866f 0x1ef2230c3d90ec9) (w 0x29a246c3270756 0xecc38c40a780a6 0x140c2ac85f88c1b 0xe622fcc57b0ade))))) (q (q (q (q (w 0x189208bc117075a 0x30c19f83c30842 0x1be4062433f870e 0xeb606e873c818b) (w 0x18da210c1b70fa5 0xaa615487ad0b02 0x3b22c0c0a90219 0x17fc2a984430f2a)) (q (w 0x18de1e186888c4b 0x1b2620786991005 0x162c3c480370011 0xb8c1b640378216) (w 0x1b2e147873885c7 0x164219dc33b0801 0xc7423f472b8fe2 0x1caa18ec3a307f6))) (q (q (w 0x55c2f980bd0a32 0xa2c255447f878a 0xf940b886c68957 0xc5618a820a8d8f) (w 0x4ce09981150555 0x68c28184df056d 0xaae13e84928347 0x11a215bc3d70c31)) (q (w 0xc7c27e43d78fde 0x2d605a86fc863f 0xf6e3fe83db062d 0x13f634a813700d9) (w 0x13d2395c16b0b09 0xafc3e844f5875e 0xfb434b42bf8afe 0xbd411483068e73)))) (q (q (q (w 0x1cf602a843b0453 0x223a7c29d0e9d 0xec417142fb85f6 0x197e025865e85c7) (w 0x14c086c6570219 0xc5a029c0d10012 0x992384c3e10e12 0x1fb4204840d07aa)) (q (w 0xc561f3831484cb 0x173c206c7550bb9 0x188424986590b7e 0x2640b0827d074a) (w 0x15d623685748cb3 0x16fc254872d0011 0x1c9c0c2860d0766 0x9a413e85030b62))) (q (q (w 0x177423285510af6 0x1d561c585e10712 0x1ecc28186e90df9 0x25404d80f30af6) (w 0x138c116875508ca 0x179c2f1857f08da 0x2439685dc81e7 0x9bc37e84a906ce)) (q (w 0x18342a3832104d2 0x8b422985b10766 0xc5c1ec81168643 0xc840498655022f) (w 0xecc1ad840f0a42 0xc8611684530b62 0xcdc121831d0c61 0x153c2b885ff08da)))))) (q (q (q (q (q (w 0xdfa1b3c4670af2 0x1bcc31c40e381c6 0x3a407180090e32 0xf0c19f878a81c7) (w 0xc32074c6050bee 0x149c1fd83fd02d2 0x11d41b384e9073a 0x3a42ee80e30776)) (q (w 0xcdc19085e1078e 0x181423684e30ae2 0x16fc2bc854f0ade 0x114c2d885030e4e) (w 0x8b4233857b0972 0x114c2df816f0afe 0x15ec28184b90e4e 0x179c2f1822d08ce))) (q (q (w 0x1b92071c2bd01e6 0x3a61ee83150c82 0x1774079c5e10f7e 0xd42186c3890716) (w 0x1d417b85bf02ae 0x1c6416e86d70012 0xcf203ac5f50c72 0x1c04190c3e70c92)) (q (w 0x18e438c8075062e 0x15ec25c84530b62 0xc342fa80f308ce 0xd8c2cc40f3845a) (w 0x5741dd833f8816 0x151c26483690296 0x26439b827d09e6 0x156a1a8c0c3045a)))) (q (q (q (w 0xd442d881850766 0x124a1a8c5e10f7e 0x142c04d82a504de 0xc74273859108fe) (w 0x193c22b836505ce 0x12e426683730a32 0x15bc2fb85710bfe 0x6a43c385790a9e)) (q (w 0x1d6c2bd8503048e 0x1c8a1b3c22d0186 0xa941d1826f08e2 0x1aa425385050a4a) (w 0x124a1b4c0950136 0xf041b486350ea6 0x6ac1b383c5077a 0x12e43c382470352))) (q (q (w 0xd443ad857b0a06 0xc3407985dd0186 0xaf42f180e3090e 0xd3c35c40e3845a) (w 0xf1407c83f70e46 0x115c3bc86790f1e 0x79c00a80950136 0x15bc2fb84cd0ae2)) (q (w 0x8b4061824703f2 0x119c2bd85030f0e 0x65c0d240158716 0x106c061801501e7) (w 0x561c584670af6 0x114435f80750d2d 0x3cc2e2843b085a 0x16c428182470342))))) (q (q (q (q (w 0x119c2bd84b908a6 0x3ce17a822d0716 0x177407980b10c45 0x38c15e8487002a) (w 0x6141d98408802b 0x52c0ae833e81e7 0x1cdc27c84cb0e2a 0x16c2079c0f30b62)) (q (w 0x52c0c284c904fa 0xec41b685f10126 0x3cc1f0835f05ba 0x1bec2ee80c30712) (w 0x38c00a85e10f7e 0x1c9c27f85ec802b 0xaec16d837681e7 0x15bc27585f70c0a))) (q (q (w 0x119c19b829f0532 0x30c1c484b50632 0xf8c1ec85dd062e 0xeec07985bf07be) (w 0x45e1ad811681e7 0x114c2d883b3076a 0x16fc2bd817b0972 0x17741c4853f08ce)) (q (w 0x106c11680f30d7e 0x188c2ee40f38bce 0x17720d2c0b10186 0x98421d8263085e) (w 0x15bc0788241059e 0x15c42ff814302de 0x91c0d083470b7e 0xaf40d282450506)))) (q (q (q (w 0x119c2bd8503045a 0x1dd433c42618716 0xe8c256841109da 0x3b404a809b073a) (w 0x9a424986610e46 0x7e414c84e904c2 0xcdc0d28247048a 0x17fc2fb849b08da)) (q (w 0x15c42b785030972 0x17841c584670af6 0x38c00a85e701e6 0x4c0654015845a) (w 0x17dc33c86610476 0x15bc1d285030972 0x14fc1e187230af6 0x11b411683850eb6))) (q (q (w 0x17141ae800c8197 0x3631185e30ed2 0x1544025861108ed 0x178c00680930cae) (w 0x38e0ba80d90c46 0x2a429e80b10019 0x164c2d8850302fe 0xa841e485fd0b1e)) (q (w 0x32c2ee80e30b7e 0x19ec2b840cb8b4e 0xe6c079c46501c7 0x1db42f485c50fa2) (w 0x34c06e86570012 0x17141d280f2834b 0x19543b485b10afe 0xf9c17b86c10cae))))))))) (q (q (q (q (q (q (q (q (w 0x694311837f0702 0x19ec38f85c481e7 0x195c2bf84650ae2 0x916311838105ee) (w 0x7c0e681ed00d1 0x1a8412381930342 0x8b42bd85710a06 0x10c4390857e80d3)) (q (w 0x1a433d85c4839b 0x17a40e684650ae2 0x374081800905c2 0x2c408080fd01a6) (w 0x5fc2d883a5048a 0x16c2034c0f3030e 0x5fc05885bf0a72 0x96c104871d02ea))) (q (q (w 0x1c8c22b867b0b8a 0x34e3ad8571070a 0xe942e2877d0b61 0x8ec04980d30f2e) (w 0x17743ad857b0972 0x8b406585e700d2 0xdb2034c0150b4e 0x32e1cd847d0f46)) (q (w 0x14741c283d10599 0x13d4196831681a7 0x17f41df85bf089a 0x11441f9849681e7) (w 0x16fc15a866d062e 0xd9406940fd8bce 0x1772080c22d068a 0xcb426881010bea)))) (q (q (q (w 0x116c069410189d2 0x2420b85dd0042 0xe5c08c82d70d7e 0xc5c2f4836d026a) (w 0x179c07e81010c72 0x115423d844101e6 0xac2b185e30196 0x18142a784e909d6)) (q (w 0x140c0d185f70ab2 0x11942bd856f0af2 0x9a411687d1032e 0x171432a827b04de) (w 0x16c40bf80a90ec2 0x542d3806904fa 0x1d843e8871b0aa6 0x9f42d8817f0152))) (q (q (w 0xae00a85a700d2 0x14f412381f90f9d 0xf9c1bf4069845a 0x178c2bf855c8197) (w 0xd7c18a831681a7 0x3ce2f0872f0f7e 0x99438283b104c9 0x29c05040fd85de)) (q (w 0x11942fc80b10596 0x96c2e2835d034e 0xde2f182e5006e 0x101c17f865706d9) (w 0xbdc0c583d50756 0x195c0d2800c8143 0xd74309400d84fa 0xeec1ef805b0b7e))))) (q (q (q (q (w 0x342d883b5006e 0x179c07e80a10d82 0xbd417782f701e6 0xc5a006c5e10316) (w 0x19541ad82ff0fd2 0xde05483b309ee 0x195c2a882f90afd 0x1fa417f836d0126)) (q (w 0xdc2d8827d0756 0x120c23b87e48143 0x195c1cd85e30ec2 0xdc1ad87fb05e2) (w 0x12c15c40a78316 0xdb404986570aa2 0xc5c1af83b105ba 0x16c413e80a1014e))) (q (q (w 0x11b42a185bf006e 0x186201bc18b0bce 0x1a741f087090756 0x342ee80370f7e) (w 0x1542006c5e10316 0x16c4308827d0fa2 0x195c054804b01aa 0x23c30440378126)) (q (w 0xdc18081050732 0xdec2ee40378bd2 0x101c01b85bf0a86 0xeac15b85e70316) (w 0x16fc2a185dc806f 0x179c01b83d907aa 0xde2d383ab056e 0x17843df869d0e11)))) (q (q (q (w 0x171425c87968143 0x195c24187610b12 0xecc2d8800704fa 0x62c1ad83e30736) (w 0x150c34585dc800f 0x8b423680070b7e 0xdb40258656800f 0xd7c1d882dd060a)) (q (w 0x2842f38007062e 0x17840c5800d006e 0x1e00a85a70056 0x1cca006c3b103fd) (w 0x1efc05083950756 0x15fc232401587ea 0x9f41d287f88057 0x178a01bc38b08a6))) (q (q (w 0x177436186230aaa 0x2c405e80b30172 0x166425d875906aa 0x153c01b85b10306) (w 0x15ec2bc84cd0972 0xe2c2e2814b08d6 0x12e3e885e10b4e 0x1d6c2ee80df0489)) (q (w 0x16c413e83a501c6 0x173c2e2804b02fe 0x15fa025c5e1000e 0xf140b284310842) (w 0x9542f085dd070a 0x142400440a180b6 0x28406f87930f56 0x5fc02d85990b62)))))) (q (q (q (q (q (w 0x34a050c255030e 0xffc1cf852f0666 0x15e42a783fd0eee 0xe041dd82e508ce) (w 0x29e1c5862306fe 0x2439e857f0dc1 0x1e405380b101ca 0x52c0908099031e)) (q (w 0x14242f085a70716 0x201203cc0070b9e 0x4bc098852304ce 0xb8438c80ad0252) (w 0x1b02053c7830012 0x1fdc34786550232 0x1e42d880a7014a 0x4ec00385cf0a12))) (q (q (w 0x1c2e7804b0142 0x9c23f877280f3 0x9e1ff8777065e 0x153c3f883770a32) (w 0x15bc2bc84cd0bee 0x1d6c33587c70af6 0x1e42ee83c5017a 0x12c05085a70716)) (q (w 0x178400385cf0296 0x19ac01385f28097 0x153c2b785f7078a 0xe2c3f880f90af2) (w 0x9e0ab857b099a 0xc5c38c86910195 0x177403a85f50c72 0xe2c07a8095004e)))) (q (q (q (w 0xdc2d884cd02ae 0xa0203cc57b0972 0x126c15880790162 0x1c2e78255043e) (w 0x12e401b85b10096 0x1ce2050c5e10af6 0x189203ac37f00ea 0x1acc1ce8699081e)) (q (w 0x179c1fe87770dee 0x1d42f1835d0776 0x2f42ee862306fe 0x15c40ab838b0162) (w 0x15e42a7856f0c0a 0x1224199831a80eb 0x14c41e486f70e22 0x10425284af0bce))) (q (q (w 0x3e43f88079012a 0x171403a815301ea 0x153c01b85b10142 0x15e426684b90c0a) (w 0x1c2e7857b0ade 0x1062f081570716 0x2403ac6390e31 0xe2c020846680f3)) (q (w 0x1dbc10340418bc2 0xeb43a285650012 0x162c32640a181be 0xe1431085b1037e) (w 0x95c05085dd0bc2 0x95c06d80528143 0x169c05085e70e82 0x12c00385cf0082))))) (q (q (q (q (w 0x1cfc32b87b68083 0x14e0ba80d70097 0x1b7401c849b0409 0xe6157824b0c46) (w 0xb3c26e86950b61 0x179c24d83c3040a 0x153c30f85e10716 0xe42ee875b0af2)) (q (w 0x14c15785e10b4e 0x10c39884d68073 0x5bc0bc80a18b32 0xe2c15e85c50072) (w 0xe62f080530b4e 0x16fc15e865902dd 0xe2c233857b0972 0x173c2df861f0bce))) (q (q (w 0x12e401b85b0814b 0x119c1c1857b0d2a 0x17841c58561044a 0x126c16940a7855a) (w 0x29405387af044a 0x169c15785e10072 0xe62e785bf00a6 0x4cc34a82c900d9)) (q (w 0x1b613f804f00be 0x129c18885410fad 0x1f1c04a803f095e 0x5a41aa866b01ea) (w 0x16c4056806d0b32 0x133425c854f006e 0xabc233857b0af2 0xfe00585a70716)))) (q (q (q (w 0xe2c2338627006d 0x2401f816f006f 0x3ac07380e10bba 0x14c2d380390162) (w 0x16fc2f085cf057a 0x177407586228073 0x15e421b85e30eb6 0x2642cc87590996)) (q (w 0xe2c15e816f02f2 0x16c40898078807f 0x3ac2848725006e 0xe412b85a70bba) (w 0x173c2f080410b7e 0x7c434a4053800e 0x198c2cc821d0f1a 0x1e6c0e381c50086))) (q (q (w 0x1f4412981970342 0x502036c5c5057a 0x18e03580630ce2 0xff4118847d0831) (w 0x145c25385410fa2 0xd543ac80890cee 0x16640b484bb0086 0xe2c2e2802100c6)) (q (w 0x15c42a9857b099a 0x16c43ad85790a9e 0x1b4004406b806e 0x171401f82af00d6) (w 0x15ec25c84df04aa 0x1d6c2b885ff0aa6 0x16c431c85bf0226 0x95c02985a7006e))))))) (q (q (q (q (q (q (w 0x1c2e780410072 0x17c27e406b8bc2 0x242cc878d009e 0x44c05880e70976) (w 0xfc1c5863900d6 0x15ec26682550b8a 0x169c01b85b10eb6 0x173c01c825700a6)) (q (w 0x1042df85e1000e 0xb440f6806680bf 0x1c40a383f30936 0xe4a033c3130012) (w 0xeec1ce846f06ca 0x1cc05b81470622 0x77c0b484bb06aa 0x2c3c680650b32))) (q (q (w 0xe2c087811500ce 0x153c2bd84cd0c86 0xcb42f0875b0af2 0x5141a6814080cb) (w 0xec09b803080cf 0x242cc82f3008e 0x4e404980ad0eb2 0x15ec266838b00ca)) (q (w 0xc603385e10eb6 0x12ec1ce800b0f95 0x166418e87230012 0x83c042846d0376) (w 0xfcc1a583430bce 0xb1c03981470776 0x171409582690d2a 0x15ec266838b04aa)))) (q (q (q (w 0x15e42a785710bfe 0x169c01b85b10eb6 0xabc033832d04ae 0xff4044869a808f) (w 0x12ec1aa87590f3a 0x21c2cc406582d2 0x1d8a005c00b00ca 0x2040a385990776)) (q (w 0x524005800900e2 0x11c018839b025a 0xe2c1578067022a 0x133412a85c5007e) (w 0x1d6c2bc854f0af6 0x169c01b85b10226 0x1662005c5e104ae 0x39c25d800900de))) (q (q (w 0x44c02f800b0162 0x15ec01b84cd0b62 0xe2c01f80530eb6 0x95412b85c50b4e) (w 0x178402085bf0072 0x2002005c0070b9e 0xc62bd84b9032e 0x13c185843108d2)) (q (w 0x16c4170838906c6 0x18342d880a10c1a 0x1dd42f540398712 0x141431682a3063e) (w 0x84c26a84bf0362 0x1e6c27887b1042e 0x166402187d1032e 0x2401080e700c6))))) (q (q (q (q (w 0x4ec157811306b6 0x12e426f81c3057a 0x15c42ff85530af6 0x11b41d9856f0c0a) (w 0x16c40c280150bce 0x129a01fc5cf0062 0x1a64174862d05b2 0xb6c0ca857709ca)) (q (w 0x14641bb85010d12 0xf4c1e6876b0d66 0x179c01f85bf017a 0xc42d88185002a) (w 0x154c2bd84b90712 0x15bc30285f70ae2 0xc61c4803908ce 0x15bc12985590f69))) (q (q (w 0x90c23280398506 0xb942f385e306ba 0x1a3c35586230776 0xc2a01fc0e50f02) (w 0x1e1400b82f5087a 0xb841af83b105c6 0x65c3b388008083 0x18342d881c30fa2)) (q (w 0x70c284803f0012 0xc62e780310bba 0xeec141857f0485 0xbdc0048781049e) (w 0x1a442f386470702 0x1ab201fc2550d26 0xac42df85e70c2a 0x93a021c283055e)))) (q (q (q (w 0x17741c4804304aa 0x6cc34a4047807e 0x9540c283b3026a 0x13c0a685b0809f) (w 0x234047851b0afe 0x17741c4804304aa 0x13e2e28047007e 0x13c00481b50499)) (q (w 0x17741c4804304aa 0x16fa01fc5c5007e 0x1714023803f0e1a 0x57402c8598807f) (w 0xd6c07a822705fa 0x15ec1cd84cd0036 0x9f423684670e46 0x542d885e70132))) (q (q (w 0x17741c4860d05c2 0x1412a80b101d6 0x134200dc17b00aa 0x156430286c90ace) (w 0xe9c22f822f0bee 0x15c42b786250742 0x119c207869f0a8e 0x9f42f3857f08da)) (q (w 0x5ec1c480150132 0x6dc2f180330b62 0x954206801b0dd6 0x684154824c8037) (w 0x15412a82e50a2a 0xc5a019c56f0ab2 0x15434682df0d16 0x178c2bf84650066)))))) (q (q (q (q (q (w 0x95421d84208067 0x16c42bf814c8087 0x10c01985dd0c1a 0xfc02a801b0b7e) (w 0x6e2e780310b8a 0x1cfc02584db0c95 0x169a018c18b04ae 0x173c00580310036)) (q (w 0x1f940764007800e 0x1b0200dc27d0017 0xc6072868f0c8a 0xce06880a30f6d) (w 0x3b401fc1e9047d 0xe8c0de404384f6 0x12fc28282a2808f 0x8ec22c87028097))) (q (q (w 0x65c31e8682809f 0x14c1cd867a80a7 0x16600385d680a7 0xa9a02fc69105f5) (w 0xef43ec406382aa 0x19e336831680cb 0x27a035c2750925 0xc94184406d846a)) (q (w 0x1952037c307085a 0xd403740718152 0x13fc3ab4035805e 0x1b4a037c46d0e6a) (w 0x48c11d4073851a 0x9e411684a10962 0x8b4147866880f3 0x21614284aa8103)))) (q (q (q (w 0x1492043c2e10681 0x2743a884a70882 0x121422b846f012e 0x8b413e87230926) (w 0x15c42ff857b0972 0x1c8c197867e8143 0x15bc2fb827d0142 0x29e0388316814b)) (q (w 0x14643ad80bd004d 0xdfc38c8690804f 0x17dc1c28026815b 0x9da013c75b0ade) (w 0x9a059c5eb0c62 0x1f6c11d4027878a 0xb0416281f50cde 0x11bc1ce854a817b))) (q (q (w 0x2ae05582e28197 0x34e0af80990cdd 0xb1438181e10f89 0x188a06ac27103d6) (w 0x23435540e181ba 0x1ce063807281c7 0xe941c280a108cd 0xf0405283fa8143)) (q (w 0x1d6c2bc854f0142 0x14ea050c385074a 0x17fc02740a58e32 0x1bec2bf404f8c7a) (w 0x185c209801c81cf 0x9d4236828f045a 0xd743a185c2803b 0x6429d40eb8862))))) (q (q (q (q (w 0x10fc1d0832b0b5a 0x3ce049800b0966 0x88407ec1d90dbd 0x76c0208445031a) (w 0x6c2ec83dd080e 0xc2c1958431087e 0x1e1400b801905ea 0xd7c3f586c50156)) (q (w 0x3405285ad05ba 0x68421440ab8a12 0x110c12980f30ab2 0xa0c14d85710ade) (w 0x10cc12184650036 0xb9417a85d90baa 0x1dc404680e30776 0x9f405580090f02))) (q (q (w 0x1b142db80a50b5a 0x341af83190a12 0x1a343a6401b85ba 0x1b142df40ab8f0a) (w 0x18c2e1824281c7 0x18e1dd80e3052a 0x53c23280390ad1 0x16cc2e085e50946)) (q (w 0x24c051827500c6 0xbd4006801b0c7e 0x39401883dd05ca 0x1c36287810d1e) (w 0x88407e84448063 0x76c00b801900c2 0x101c0048041031a 0xf7437d80ad0e16)))) (q (q (q (w 0x1c3f585090d8a 0x5e006835f0062 0x10fc232804f0ae1 0x6417a832b0946) (w 0x9d404980090f0a 0x1274202403985ba 0x9d404985e900c6 0x1c00d80170072)) (q (w 0x1424018835f001a 0x5e28480310012 0xc417a878500bd 0x127200bc01706be) (w 0x102200dc40503b6 0xd8c0ed818d093a 0xf541cc811b0036 0x1b1430685e9062e))) (q (q (w 0x5c01880070fd6 0x6e01885090012 0x5c00d8749062d 0x1d242f140178fd6) (w 0x17ec2b7802a8037 0x16f40bd86808057 0x14f439a82a10baa 0x1c9c07586128063)) (q (w 0xdfc1dd83df0b7a 0x173401580310162 0xae16e835f002e 0x16bc2a882790ba9) (w 0x39c07480a50932 0x24c01585e50022 0x4600b85cd001a 0x6e3f5801b062d)))))))) (q (q (q (q (q (q (q (w 0xbc00440118022 0xbd4055808d060a 0xb7400680110c46 0xe02008c01b06be) (w 0xae17b801b8dea 0x7640f7825f0381 0xcac340844502f6 0x17a400c804101de)) (q (w 0x106c00b808d0012 0xb74015800d0022 0x10cc309401986be 0xf7c2f385cf0b7e) (w 0x64355837f0776 0xc5a00cc011002e 0x1fac1bf813d0732 0x111c307402b8032))) (q (q (w 0x1c24e402f87d6 0x11942b78559005e 0xbe1cc813f0afe 0x3bc018c6450691) (w 0xdf418b403987b6 0xe2020c2f70c16 0xc200bc019002e 0x1022018c019011a)) (q (w 0xb940158317005e 0xf7c3f5837f06f6 0x4420d8031002e 0x37402040118032) (w 0x642f480a30012 0xf6c29940118022 0xe62008c0190022 0xc5c1ea837f011e)))) (q (q (q (w 0x4600c87eb0022 0xeac18b86c10d15 0x15c2008c0110762 0x5e13e84650d42) (w 0x6611682730de1 0xf5a015c6db09a1 0x1c8a017c1fd0402 0x11642404031874a)) (q (w 0x10619383b88073 0x13e1f683e7014d 0xe740f2826d0055 0x5ac35e85850746) (w 0x11b413a84b10e06 0x15bc302857b0a26 0xae23385790a9e 0x17e34382950efd))) (q (q (w 0x11ca016c02d0359 0x11b4391406184d6 0x1994014853c80c7 0x23e22c834e811b) (w 0x1ee03d807d0589 0x1e9a03ec25b0b89 0x6bc29e84d30516 0x611680010112)) (q (w 0xce2044c2970c01 0x17dc19a8449079e 0xa3c0fb40a78c0a 0xa7c19b87e08157) (w 0x15ec289833a815b 0x15e42a785710bfe 0x38e0ea85c481bb 0x197a072c76f0011))))) (q (q (q (q (w 0x1242e240e782ea 0x3a60e885c48093 0x2fe1458285017d 0xb0406981f50a69) (w 0x15ec01185130972 0x119c37684c70b0a 0x1aba011c09904e6 0x23604680d38026)) (q (w 0x5542d140eb8e26 0x16a2077c59d0b76 0x1afa079c16702b6 0x11b435e40fd87da) (w 0x29e17380a68203 0x1712081c40f0869 0x6742e24115844a 0x46e21d85c48233))) (q (q (w 0x1712090c2550b89 0x15c2e241238396 0x16e02d85c480af 0x1712028c0510b89) (w 0x9642e2404d809a 0x4ae0dc85c48253 0x1712096c1b70b89 0x6d42e2405580aa)) (q (w 0x4c60e985c4825f 0x92099c1cf0b89 0x9616182c103c6 0x198209ac05b060d) (w 0x80a09bc57b0972 0x1ea401781fb0352 0x15cc015402f823e 0x10c025402b88ce)))) (q (q (q (w 0x17fc1c680dc8087 0x153c20083310ae2 0x5ac288404b8af2 0x3dc007823c823f) (w 0x16c07440f78136 0x15434841398252 0x93408c87ac8277 0x1eea08cc12101d2)) (q (w 0x8c376857b001e 0x57c04c827308ce 0x1600280868047 0x21e09681210d49) (w 0x42a09ec05109b1 0x2209fc7890afa 0x1da0a0c13f0092 0x14ec1b6407783ba))) (q (q (w 0xebc19041478a12 0x5262fa80750e02 0x10e413a80530e35 0x536146856880a7) (w 0x53e17c812b0859 0x36e06d812f03e5 0x4320a9c11b0451 0x4640cf40e781ce)) (q (w 0x4b409880e9022a 0x155c09f40e98236 0x4561378472821b 0x94208cc0d10e81) (w 0x112c303412f825e 0x66420a415b8526 0xf0c174415d8886 0x4dc234415f870e)))))) (q (q (q (q (q (w 0x95c09e8140826f 0x1f02019c18b0066 0x1234204413d88c2 0x14400441418816) (w 0x2ec01240498092 0x19bc05a4025851a 0x2d61c7839080a3 0x920b7c3e50419)) (q (w 0x5dc0b7402582aa 0x1a6058806882df 0x131c00780b90089 0x15ec25c86d5047e) (w 0x26c27d400f88ca 0x1ee425e800f012a 0x15642bd84cd050e 0x4fa007c4650ade))) (q (q (w 0x60402d81290b16 0x2e622087c2808b 0x1d2a09fc4ef0435 0x40e207810305d6) (w 0x1c0407e863b062d 0x3f617a811b00b6 0x13602680550011 0x27c07580850981)) (q (w 0x4c233857b0a06 0x1d3a000c1990002 0x55c2d04085812a 0x9bc35d409f8d9e) (w 0x3ae075863282f3 0x20a0bdc5f50415 0x48c08e819100ee 0xde43c9809104ba)))) (q (q (q (w 0xc14185833d05ee 0xdb41948041003e 0x154409b80930326 0x19f403882dd00b6) (w 0xc5c2e7817b00e2 0x17d42bf849f062a 0x14438b401f8c06 0x1060b5822d0df2)) (q (w 0x1b62028c0eb00d5 0x144c2e7817b004a 0x127c2d384670af6 0x82a00fc01f0bae) (w 0xcf2012c5f5093e 0x16c3d583810f26 0x51a03bc12901be 0x1632041c39b0e32))) (q (q (w 0x47c1c085a9001e 0x2c403d80370f42 0x19bc07a80fb04ea 0xe6c1b68093014a) (w 0x12e42a783ff07fa 0x15ec2bc8513099a 0x3bc16e850908d6 0x20c2d6400f80ee)) (q (w 0x3c04f803707fa 0x15fc23585790a9e 0xeec03b85a7090e 0xc5418b82dd004a) (w 0x7c36e85f5093e 0xe94025400f8bc2 0x15e42a782790dde 0x124c1358040803f))))) (q (q (q (q (w 0x92020c16b0fce 0x9635f80070022 0x178200fc167003d 0x18fc360404b8716) (w 0x17d403a8149067a 0x9d4079814c80eb 0x1ee2d685ab0b52 0x16c2018c27d0061)) (q (w 0x14c2d64083806e 0xdc02985a08123 0xa4409f40918122 0x13e0278024813f) (w 0x9d404985510b3d 0x168432a80a50a12 0xf9c18b83b7009e 0x173a027c02507da))) (q (q (w 0xfc403b807b0ada 0x13c2d385d7004a 0x169c07e857e809f 0x941f885bf009e) (w 0xe9400b404f800e 0x1c402985ad032e 0x941f683e7062e 0x1c02785a70872)) (q (w 0x2c4311800e802f 0xe6c1b680930dc2 0x11ac2bc854f07fa 0xf7400b804b0776) (w 0xfb41f3831705ba 0x294057400f804a 0xd402a83270602 0xbd431183070606)))) (q (q (q (w 0x10c42bf803585ba 0xfb41f38317001e 0x3e00b80f1004a 0x2c41c080750121) (w 0xe6c1b680930dc2 0x11ac2bc854f07fa 0xf7402580f10776 0xc5c00782dd002e)) (q (w 0x10e401283ed07ce 0x6a007c007001e 0x1d432a80a506c2 0x16a42cb82dd076e) (w 0xfc40b0816902ae 0x3c1f683e7062e 0xf742f08025002e 0x4b430e400f804a))) (q (q (w 0x16bc05485a4802f 0x9600885e08037 0x12e137827b09c9 0x122027c4030615) (w 0x27400140558146 0x1b2a001c22d012e 0x134074407584e6 0x1d34363407b8242)) (q (w 0x12c438784808123 0x160c162409d88da 0x195a051c2750e8e 0x1f52052c109025e) (w 0x15408640af88a2 0x37e094817705aa 0x5ba024c0d10091 0x5e09480d7002e))))))) (q (q (q (q (q (q (w 0x15e0c480570219 0x19d407b80650b21 0xe1c28c822d0186 0xef406540c38786) (w 0x45432d81788197 0x15c42ff857b0972 0x108c016842481a3 0xe601c823a805b)) (q (w 0x35e2e4800f0ba1 0x3a62f2800f0bb5 0x3b2075c36b0821 0x1702077c27b0886) (w 0x174a079c5b9001e 0x1e6207ac5d9001e 0xe7407540f7845a 0x8bc3cd879f02f2))) (q (q (w 0x9ec01f803881d7 0x1ac04686608073 0x9d4147873500f2 0x1e622e8236807f) (w 0x179a03dc49500f5 0x3ee2ee808d801e 0xfbc1f48035062d 0x19b404840358d7e)) (q (w 0x188c09d81528123 0xbe116802e81fb 0x40e20786d10205 0x1be4138826b01ed) (w 0xa1407b4109845a 0x1614160866103c2 0x133428980410212 0x8b437c816b0972)))) (q (q (q (w 0xe2c233857b0a06 0x50434e813c8083 0xd2084c49d01ef 0x45402140358236) (w 0xe2c01580588087 0x3a401a85dc823b 0x3e201ac11d01e6 0x1ad43f384c7010a)) (q (w 0xd40ab80bb0dc6 0x119c2bd8503099a 0x1ea01ac38b045a 0x177a03dc121025a) (w 0xd406b807b010e 0xd608e80e901ea 0x1e843f380bf01f1 0x38c28984cd007a))) (q (q (w 0x64c2bd821103c2 0x18cc233825f0e56 0x9d415e838b0482 0x3f42ee403d82d6) (w 0x46c01a803d01ae 0x1fa01ac11d01d2 0x79c3f38285012a 0x3543d08275099a)) (q (w 0x12e42b885ff02d6 0xe2c3ad857b0a26 0x44c0268132807b 0x16cc2e085d1025a) (w 0x10ac033404d8236 0x13404186550b7e 0x24c0c985e30236 0xf40eb81150f36))))) (q (q (q (q (w 0x3540fa80270422 0x9d40b587a10e56 0x144c25c85ff00b2 0xd43ad857b0ae2) (w 0xd61c58037023a 0x10cc20786d101d5 0x4540bc80950746 0x15c42ff857b0972)) (q (w 0x15e42a7856f0ab2 0x40a01bc38b08ce 0x12fc28e84d30866 0x1040fa803709d2) (w 0x5ac3d0872b01aa 0x1334289805904ea 0x15c42ff857b0972 0x15e42a7856f0ab2))) (q (q (w 0xde1c5803508ce 0xc44025839d00c5 0x10c04d87e3094e 0x14642f5831d0186) (w 0x18dc1e1802b004e 0x1334236815f078e 0x15c42ff857b0972 0x153c2b786050bee)) (q (w 0xae1c584670af2 0xffa01ec3a30fe9 0xe2021c3c10dfe 0x15c42ff857b0972) (w 0x116c3e680f88073 0x16443f18375016e 0x13341d1839d007a 0x10c04a809b0af6)))) (q (q (q (w 0x17dc2ac85790a9e 0x10e1c584670ade 0x12e2ff808f0ca5 0x5e40b584330085) (w 0x1040fa81d7022a 0x1e8439580d5004e 0xac02c827502d6 0x144c25c85ff006e)) (q (w 0xd4233857b0ae2 0x3408b40278716 0x304176400d8766 0xf2c1b287dd06e2) (w 0x5c4006402b861e 0x14a40e487a4801b 0x11b42b785f703ee 0x15c42ff80ed0646))) (q (q (w 0xe2413a806308ce 0x151401583a8806b 0x18401c84eb0a3e 0x4042fb84b9006a) (w 0x15ec289856f0c0a 0x15c42ff80ed0646 0xe2413a806308ce 0x1fa015c3890046)) (q (w 0x9d40aa847901aa 0x15ec25c84cd0a26 0xe2423385710bfe 0x16fa01ac0950136) (w 0xd4006c5b1001a 0x16fa01ac0930132 0x8c2d885e70122 0x15ec26680350b2a)))))) (q (q (q (q (q (w 0x8e2f0838908ce 0xae01380590056 0x103c21980790169 0x9d41b682d7013a) (w 0x29c2a980930736 0x119c2b885ff0ade 0x2641c4827500c6 0xf2c1748534806b)) (q (w 0x15bc2fb857b0972 0x66c268838908ce 0x12e40308039047e 0x29c2bd860502b6) (w 0x17fc07683230ade 0x9d403184670ae2 0xac01180350712 0x1772011c059004e))) (q (q (w 0x9c2f080230022 0x4402980588023 0x1b9c2ee40118b4e 0x9e01285dc8047) (w 0x16642df815900bd 0x4a402b80df04ea 0x4401385e10b9e 0x173c01985d68057)) (q (w 0xae01580110bc2 0x5dc24382bd0211 0x150c2df80590022 0xae01580270bc2) (w 0x2bc09c87070c99 0x4b40088431057e 0x15a4141824c806b 0x16fc2cc8159006a)))) (q (q (q (w 0x4a4096801700ae 0x442f385cf04ea 0x28c02e84ac802f 0x43c0b1808b024e) (w 0x12dc28781450b32 0x13e431e84910076 0x84095814f05f2 0x24c32b80ff0926)) (q (w 0x86008805b04ea 0xd62f482e1009d 0x33c08580210209 0x24407b85b1006a) (w 0x9c2f0817707ca 0x86008805b0bce 0x1c42cc83e10ccd 0x1cc2d881590766))) (q (q (w 0x8435385bf098a 0x5c11682410862 0x178401582750bce 0x8201ac0270022) (w 0x140c2b585bf0236 0x90401a84650af6 0x9c2f0802b002e 0x24c13a8550802f)) (q (w 0x9e0c580148043 0x42a00bc01700b1 0xae008810700aa 0x24c05482ab0b59) (w 0x5c2f140358022 0x4401185c8802f 0x4d417080e48047 0x8c08d82f501c2))))) (w 0x238022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509653860342156533523444747819221013),(1,6287759921559154397829724157157382),(2,1044961571749560453),(3,193),(5,69826236973116),(6,123704990482460),(7,2089175),(8,152),(10,140202833617056),(11,6845890600),(12,2398355982997856165910),(13,1035909834756816920),(14,572014881399037984),(15,1697910391738736669),(16,81920596123703),(17,126999364812840),(18,1761376),(19,140202833617049),(21,101165808402472),(22,59485184133954048623229250940814327848),(23,886458763716739102563994361903),(24,67076719575069),(25,1013416031312617512),(26,1387214248346124343),(30,224306882388046),(31,114859391231893980100091928),(34,1013410532009648168),(35,38387490413872933992087596),(36,824242854582886440),(37,27985149997),(40,767615914891965821921121239064),(41,532521),(43,8301863596116317184040),(44,64),(45,10268778536),(47,4685864843627962040351),(50,12618009845614873600022),(52,767568465106916740890880000004),(53,169329153204244),(54,421998989709006407024954881336051130081284),(55,572017630178107414),(58,11806488217657465561117),(59,118209782161448),(62,106115288473640),(64,4685765761687045275668),(68,1396163717200535583),(70,1761406),(79,160951247496746475144723292176),(80,53332152868893),(82,6789226061979630764072),(85,1697926885352677431),(86,1819524074352140343),(89,7748194933777994114737284164452382),(92,208913383923777),(94,6491133671436443305626423227842580),(98,51509674140275880401838574466934915076),(101,3579078226250094313504),(102,108864805601361),(103,87421443301508),(104,25301647419),(105,1365185175439756402694),(106,114859760166754013814300704),(109,9408708772935536533544),(110,7646708608752915775030835427115040),(111,1013410532143865896),(115,7121271962754924880008),(119,25502408749),(125,1032278),(132,1144038013296443551),(134,828762947488784520),(136,69790189732680891728546416555546869778),(140,1148524020133732499),(141,15638257704),(146,468425492228481053),(148,101717107744808),(150,127005875298344),(152,8560118009300832550952),(161,208915732897821),(168,3837359668178394013725),(174,195720049868845),(178,3837359668178393997329),(185,725163654659670032),(188,25502122043),(190,725165861937610782),(251,1697926885352677438),(273,4685909895569033396253),(277,6287858957366981611589452087672854),(281,572010483352330269),(289,69825968455742),(292,69825498456095),(302,7084369467407848358036),(345,55616233081574212350754844),(392,224306412503116),(398,114860939920710150283526221),(411,69824894394413),(427,48382874091552),(428,1720444882952659003),(483,14093884496543895789647),(527,126456722956352),(570,1720444882952609847),(572,1441187618846146591),(581,6789226061979496546436),(593,139653412798569),(604,3547445),(609,3252501),(615,3318043),(616,3320765255823988736044),(618,3252519),(624,3542193746400837730332),(627,222657145061452),(629,224854020571180),(641,3547447),(649,3547457),(661,468410099401359392),(662,8117396155379490168968),(667,1396163717603188767),(670,170428463505430),(672,1783478785128718412),(673,69824827285535),(676,3137845),(678,3837359668178394021917),(679,3514721),(680,57178631626772),(681,3416421),(684,3383655),(687,572010483352526886),(692,468410099535675424),(698,572016532612694076),(703,1884265),(704,828750302903738504),(707,69825968439356),(741,1008923976489705526),(756,14765203589),(759,56826403584211639903729111528567259140),(763,3383639),(765,3383607),(766,1720444883153903647),(767,3416445),(768,1396163717401862175),(770,3383679),(771,210015244632126),(781,12986944728738264907808),(788,1144031963700273247),(789,123160135065756),(791,169329153163309),(793,48382874148900),(801,3449209),(806,100615582834820),(808,38385793119740276106379296),(814,3837359668178327322646),(816,169328817659940),(825,170427993604118),(828,846844682201311978289113743367),(830,12886179901),(834,175926222913568),(849,31435539694230816600547359),(856,2068961777548874065597864459100166),(859,38083524784860919274766366),(870,208913383825467),(892,11437445232199360462895),(916,3837319131931712348191),(925,1819489987813892140),(931,175926223028256),(941,25233727575),(942,1720444884026662999),(943,126454441254942),(954,38386900045993434027507756),(957,126456051867702),(968,12617996333166656675859),(996,7748194942240954539450896461865004),(1027,1391682110691483710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500764,get4 s2500764 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500764 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x4c40a582110d09 0x173c094812d021a 0x8c3ad857b0a26 0x4402d841b002e) (w 0x403540238236 0x4407886330142 0x15ec25c8503070a 0x8ea000c0170eb6)) (q (w 0x44078823901a6 0x104c1fc8574806f 0x2ac233401d803a 0x201cc0230836) (w 0xee07d80230836 0x143401485fb0005 0x1d400c86510102 0x3c40b382730466))) (q (q (w 0xe147822d0022 0x201c11c801d08c9 0x5c01c827503ee 0xec147822d0836) (w 0x135403640198046 0x32401b401d8986 0x19e42f74023845a 0x17dc281801101e2)) (q (w 0x8ec11c80130ade 0x119c2bd84b9045a 0xe8c0bc4029870a 0xa41e28541054a) (w 0x8c29e867303f2 0x8ec009801d0a0e 0x8b400880f10472 0x17fc2bd84b90a06)))) (q (q (q (w 0x2841c284670ae2 0x1ac4339401d802e 0x15ec28180c70c02 0x19e400b838508ce) (w 0x15ec281822d078a 0xe14233856f0bee 0x2c412e4023802e 0xd4011822b02fa)) (q (w 0x140c11682410b5a 0xe14233857b0972 0x9ec00b80a10022 0xaca01cc01d04de) (w 0x44011822b0162 0x119c2bd8503045a 0x1602011c017070a 0x1f4011403b82fe))) (q (q (w 0x7413d826f0072 0x4402d80170142 0x1c00c85d6803b 0x8e0ba80e68033) (w 0x13ac273803d0171 0xa1439d83c1077a 0x18bc13a80510052 0x8b400880f10df2)) (q (w 0x17fc2bd84b90a06 0xe605084670ae2 0x175201ec3c50d45 0x1ada000c0190002) (w 0x33c29e82e101a2 0x16dc0be825d0162 0xd428180110482 0xc72020c57b0972))))) (q (q (q (q (w 0x194173831108ae 0x31c01e84eb0cba 0x5740208089078a 0x107c2d6840f005e) (w 0x154c2bd8503070a 0x153c2b785590bee 0x1d6c2b885ff0af2 0x641c280a10072)) (q (w 0x1b34034402f8002 0x52c092825d0096 0x25c2ff82410022 0x31201cc2750aa2) (w 0xe4295874703c2 0x1984009800d012e 0x144c28184b90a6e 0x842a8857b0ae2))) (q (q (w 0x175c13a822d08ca 0xbc2f0857f0002 0xc74268400d8032 0xa5c173815d08ae) (w 0x17dc2a7865d00ca 0xf414e85530bfe 0x103c1e280c70e52 0x15c42b785790866)) (q (w 0xe14050875b0b52 0x62c00a85e68027 0x4c00680110bc2 0x1f4011803b003a) (w 0x4402d800d057a 0x124015400d81f6 0x14b2009c011021a 0x15341fe85ad0736)))) (q (q (q (w 0x118c2bc854f078a 0x44086814b070a 0x7600685ce802b 0x17a405e80930915) (w 0x4406e839b0746 0x15ec25c851304ea 0xd4c04f81728043 0x7d401083c10c36)) (q (w 0x17fc2a782c101aa 0x15c42bc85130972 0x7c06583570af6 0x9d402d83850eb6) (w 0x4409480130296 0x109c0d0824c803f 0x13ac2b1844f05ce 0x11e410c840f005a))) (q (q (w 0x15640a585bf0b32 0x15bc14181f50a26 0x11942b4852b0af6 0x4c0a58275001a) (w 0x37c0948057002e 0x742eb801f0bc2 0x7600c857f0022 0x16c002864d0149)) (q (w 0xf140a840058252 0x16ac01385e10b96 0x442e8877b0b6a 0x100417e80cc8043) (w 0xb842f4839b0c56 0x6406d81190012 0xcc2f0805b0076 0x4403e80130296)))))) (q (q (q (q (w 0x16cc0b2859a8013 0x15e42a780090c52 0xe14009818708c6 0xec01080330bc2) (w 0x3402d807d0046 0x26008801d0032 0x8400484310009 0xec011800d0032)) (q (w 0x4400e807d00b6 0x494270400581f6 0x15a419183cf0796 0x9d400585870486) (w 0x133c0884009851e 0x2b41e380470166 0xcdc3c8802908ea 0x1d741c280010a86))) (q (q (w 0x61e1846d091e 0xd6407780470b0d 0x17342e3877b04ea 0x153c3ae831d0002) (w 0x190c2ff85f70c0a 0x1d6c2b8856f0af2 0x641c283c30062 0x5dc084400188da)) (q (w 0x424380090b6e 0x17842bf85430022 0x173c00c80050002 0x540be4001800e) (w 0xf0c111841f0b5a 0x16c00c8385003e 0x4409480130296 0x1dd430287c88013)))) (q (q (q (w 0xa242b784410742 0x2c2c382150432 0x11b4295856908ca 0x17c2d485970ebe) (w 0x15c06f867d0bae 0x2400b85e1008a 0x1400c80130296 0x1c00880010252)) (q (w 0x1604680018bba 0x16dc0be80d904b9 0xd40a185fd0b5a 0x17fc2bd84b90022) (w 0x171c2b786050ae2 0x26002800108ca 0x140c078803f0b9d 0x15c42ff857b0972))) (q (q (w 0x1423280090022 0x2002c001004a 0x152401b4009804a 0x6ac20e806f0c0e) (w 0x2e147822d04ea 0x3640b6825d0021 0x2c2de85af0036 0x3c42af82490006)) (q (w 0x64000836f0022 0x643bd8009000a 0x1400c841f000a 0x3c00c80050946) (w 0x42001c0070002 0x14c000800300ee 0xb2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h100 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u106 := (R (R (R Z4120 u42 42) u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u26 := (R (R (R Z4046 u56 56) u90 90) u120 120)
  have u50 := (R (R (R Z4144 u56 56) u114 114) u120 120)
  have u60 := (R (R (R Z4162 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have good : Claims4 f s2500764 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1144 21),(R Z2461 u64 64),(R u1 Z9 1)⟩,⟨Z401,Z1540,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z401⟩,⟨Z596,(R u100 Z1857 100),Z3578,Z596⟩,⟨Z816,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3873,Z816⟩⟩,⟨⟨Z88,Z1214,Z2613,Z88⟩,⟨Z486,Z1572,Z3317,Z486⟩,⟨Z671,(R u37 Z1911 37),Z3661,Z671⟩,⟨Z936,(R u62 Z2339 62),Z3925,Z936⟩⟩,⟨⟨Z149,Z1341,(R u62 (R u50 Z2770 50) 62),Z149⟩,⟨Z521,(R (R Z1629 u28 28) u64 64),Z3412,Z521⟩,⟨Z771,(R u101 Z1985 101),Z3742,Z771⟩,⟨(R Z988 u81 81),Z2387,Z3980,(R Z988 u81 81)⟩⟩,⟨⟨Z286,(R (R Z1444 u90 90) u124 124),(R (R (R u57 Z2929 57) u58 58) u59 59),Z286⟩,⟨Z550,(R u106 (R u100 Z1753 100) 106),Z3517,Z550⟩,⟨Z790,(R u100 Z2050 100),Z3823,Z790⟩,⟨(R u21 Z1077 21),Z2416,(R (R Z4137 u56 56) u120 120),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1167 85),(R Z2484 u108 108),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u1 Z408 1),Z1557,Z3231,(R u1 Z408 1)⟩,⟨(R Z615 u108 108),(R (R u100 Z1869 100) u108 108),Z3610,(R Z615 u108 108)⟩,⟨Z821,(R u60 Z2233 60),Z3879,Z821⟩⟩,⟨⟨(R u1 Z102 1),Z1222,(R Z2619 u59 59),(R u1 Z102 1)⟩,⟨(R u106 Z498 106),Z1580,Z3322,(R u106 Z498 106)⟩,⟨Z701,(R u101 Z1940 101),Z3668,Z701⟩,⟨Z954,(R Z2351 u42 42),Z3940,Z954⟩⟩,⟨⟨Z175,(R (R Z1366 u28 28) u59 59),Z2823,Z175⟩,⟨Z532,Z1647,Z3433,Z532⟩,⟨Z776,(R u101 Z1995 101),Z3758,Z776⟩,⟨(R Z1015 u28 28),Z2392,Z4055,(R Z1015 u28 28)⟩⟩,⟨⟨(R Z297 u69 69),Z1500,(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60),(R Z297 u69 69)⟩,⟨Z556,Z1785,Z3524,Z556⟩,⟨Z795,(R u57 Z2083 57),Z3835,Z795⟩,⟨(R u21 Z1083 21),Z2421,(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,(R u50 Z2548 50),(R u1 Z39 1)⟩,⟨(R (R Z455 u89 89) u105 105),Z1561,Z3246,(R (R Z455 u89 89) u105 105)⟩,⟨(R Z639 u5 5),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3616,(R Z639 u5 5)⟩,⟨Z827,(R u37 Z2284 37),Z3883,Z827⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u26 Z1245 26) 57),Z2647,(R u65 Z117 65)⟩,⟨Z512,Z1586,Z3328,Z512⟩,⟨Z713,(R u37 Z1960 37),Z3690,Z713⟩,⟨(R Z962 u17 17),(R u106 Z2366 106),(R (R Z3957 u56 56) u120 120),(R Z962 u17 17)⟩⟩,⟨⟨Z181,(R (R Z1391 u89 89) u123 123),Z2849,Z181⟩,⟨Z541,Z1656,Z3456,Z541⟩,⟨Z781,Z2011,Z3763,Z781⟩,⟨Z1039,Z2400,Z4064,Z1039⟩⟩,⟨⟨Z344,(R u26 Z1511 26),(R u62 (R u57 Z3112 57) 62),Z344⟩,⟨Z565,(R u100 Z1797 100),Z3546,Z565⟩,⟨Z807,(R Z2191 u59 59),Z3859,Z807⟩,⟨Z1129,Z2427,Z1129,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1196,(R (R u50 Z2567 50) u58 58),(R u65 Z66 65)⟩,⟨(R u26 Z471 26),Z1566,Z3300,(R u26 Z471 26)⟩,⟨Z651,Z1905,Z3639,Z651⟩,⟨(R u50 (R u26 Z901 26) 50),(R (R Z2325 u105 105) u125 125),(R (R Z3914 u56 56) u120 120),(R u50 (R u26 Z901 26) 50)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u26 Z1310 26) u28 28) u58 58),(R u60 (R u50 Z2662 50) 60),(R u65 Z130 65)⟩,⟨Z517,Z1597,Z3339,Z517⟩,⟨Z723,(R u37 Z1971 37),Z3716,Z723⟩,⟨Z972,(R Z2379 u126 126),Z3971,Z972⟩⟩,⟨⟨(R u100 Z186 100),Z1428,(R u57 Z2925 57),(R u100 Z186 100)⟩,⟨Z545,(R u50 Z1731 50),Z3508,Z545⟩,⟨Z785,(R (R Z2034 u36 36) u56 56),Z3784,Z785⟩,⟨(R u85 Z1060 85),Z2412,Z4078,(R u85 Z1060 85)⟩⟩,⟨⟨Z353,(R u62 Z1516 62),(R u62 Z3166 62),Z353⟩,⟨(R Z590 u28 28),(R u100 Z1801 100),Z3569,(R Z590 u28 28)⟩,⟨Z811,Z2214,Z3863,Z811⟩,⟨(R u21 Z1140 21),Z2442,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1154,Z2475,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z402,Z1553,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z402⟩,⟨Z597,(R (R u100 Z1865 100) u108 108),Z3579,Z597⟩,⟨Z817,(R (R Z2221 u108 108) u123 123),Z3874,Z817⟩⟩,⟨⟨(R u1 Z90 1),Z1216,(R Z2615 u59 59),(R u1 Z90 1)⟩,⟨(R u106 Z489 106),Z1574,Z3318,(R u106 Z489 106)⟩,⟨Z684,(R u37 Z1913 37),Z3663,Z684⟩,⟨Z941,(R u62 Z2343 62),Z3931,Z941⟩⟩,⟨⟨Z158,(R (R Z1363 u28 28) u59 59),(R u62 (R u50 Z2771 50) 62),Z158⟩,⟨Z522,(R (R Z1631 u28 28) u64 64),Z3415,Z522⟩,⟨Z772,(R u101 Z1986 101),Z3747,Z772⟩,⟨Z989,Z2388,Z4027,Z989⟩⟩,⟨⟨Z288,(R u21 Z1449 21),(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64),Z288⟩,⟨Z551,(R u106 Z1756 106),Z3519,Z551⟩,⟨Z791,(R u100 Z2055 100),Z3825,Z791⟩,⟨(R u21 Z1078 21),Z2417,(R (R Z4150 u56 56) u120 120),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1170 85),(R Z2486 u108 108),Z35⟩,⟨Z429,Z1558,(R (R Z3232 u59 59) u64 64),Z429⟩,⟨(R Z616 u108 108),(R (R u100 Z1870 100) u108 108),Z3611,(R Z616 u108 108)⟩,⟨Z822,(R u60 Z2242 60),Z3880,Z822⟩⟩,⟨⟨(R u1 Z103 1),Z1225,(R (R Z2641 u113 113) u123 123),(R u1 Z103 1)⟩,⟨(R u106 Z500 106),Z1582,Z3323,(R u106 Z500 106)⟩,⟨Z705,Z1957,Z3670,Z705⟩,⟨Z956,(R u106 Z2356 106),Z3945,Z956⟩⟩,⟨⟨(R u100 Z176 100),(R Z1388 u89 89),Z2824,(R u100 Z176 100)⟩,⟨Z533,Z1651,Z3437,Z533⟩,⟨Z777,(R u101 Z1998 101),Z3759,Z777⟩,⟨Z1033,Z2394,Z4056,Z1033⟩⟩,⟨⟨Z331,(R u26 Z1501 26),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z331⟩,⟨Z557,(R (R Z1787 u33 33) u36 36),Z3525,Z557⟩,⟨Z796,(R (R Z2086 u33 33) u42 42),Z3841,Z796⟩,⟨(R u21 Z1085 21),Z2424,(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1188,(R u50 Z2554 50),(R u1 Z43 1)⟩,⟨Z459,Z1562,(R (R Z3258 u123 123) u125 125),Z459⟩,⟨Z645,(R u101 Z1889 101),Z3619,Z645⟩,⟨Z883,Z2299,Z3886,Z883⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1248 57),(R u60 (R u50 Z2649 50) 60),(R u65 Z126 65)⟩,⟨Z513,Z1587,Z3331,Z513⟩,⟨Z718,(R u37 Z1961 37),Z3694,Z718⟩,⟨Z967,(R u106 Z2368 106),Z3960,Z967⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1393 u89 89) u123 123),(R (R Z2855 u117 117) u120 120),(R u100 Z182 100)⟩,⟨Z542,Z1657,Z3500,Z542⟩,⟨Z782,Z2020,Z3776,Z782⟩,⟨Z1040,Z2401,Z4069,Z1040⟩⟩,⟨⟨Z346,(R u26 Z1512 26),(R u57 Z3117 57),Z346⟩,⟨Z569,(R u100 Z1798 100),Z3563,Z569⟩,⟨Z808,(R Z2193 u59 59),Z3860,Z808⟩,⟨(R u21 Z1130 21),Z2428,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1205 u56 56),Z2594,(R u65 Z69 65)⟩,⟨(R u26 Z473 26),Z1569,(R (R (R Z3311 u120 120) u124 124) u126 126),(R u26 Z473 26)⟩,⟨(R Z665 u69 69),(R u37 Z1907 37),Z3641,(R Z665 u69 69)⟩,⟨(R u50 (R u26 Z903 26) 50),Z2329,Z3917,(R u50 (R u26 Z903 26) 50)⟩⟩,⟨⟨Z139,(R (R (R u26 Z1311 26) u28 28) u58 58),(R u100 Z2683 100),Z139⟩,⟨Z518,Z1598,Z3341,Z518⟩,⟨Z724,(R u37 Z1972 37),Z3719,Z724⟩,⟨Z979,Z2382,Z3972,Z979⟩⟩,⟨⟨(R u100 Z187 100),Z1437,(R u57 Z2926 57),(R u100 Z187 100)⟩,⟨Z546,(R (R (R Z1734 u33 33) u36 36) u42 42),Z3509,Z546⟩,⟨Z787,(R u100 Z2042 100),Z3787,Z787⟩,⟨(R u85 Z1062 85),Z2413,Z4126,(R u85 Z1062 85)⟩⟩,⟨⟨Z371,(R u62 (R u26 Z1518 26) 62),(R u62 Z3167 62),Z371⟩,⟨(R Z591 u28 28),Z1811,Z3570,(R Z591 u28 28)⟩,⟨Z813,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3864,Z813⟩,⟨(R u21 Z1141 21),(R Z2456 u64 64),(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),(R Z2482 u108 108),(R u65 Z19 65)⟩,⟨Z403,Z1554,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z403⟩,⟨(R Z613 u108 108),(R (R u100 Z1866 100) u108 108),Z3608,(R Z613 u108 108)⟩,⟨Z819,(R u60 Z2229 60),Z3875,Z819⟩⟩,⟨⟨(R u1 Z91 1),Z1219,(R Z2616 u59 59),(R u1 Z91 1)⟩,⟨(R u106 Z492 106),Z1577,Z3319,(R u106 Z492 106)⟩,⟨Z687,(R u101 Z1932 101),Z3665,Z687⟩,⟨Z944,(R u62 Z2345 62),Z3933,Z944⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1364 u28 28) u59 59),(R (R (R (R Z2801 u114 114) u117 117) u120 120) u126 126),(R Z164 u36 36)⟩,⟨Z528,(R (R Z1632 u28 28) u64 64),Z3424,Z528⟩,⟨Z773,(R u101 Z1987 101),Z3749,Z773⟩,⟨(R Z1011 u28 28),Z2389,(R (R Z4030 u56 56) u120 120),(R Z1011 u28 28)⟩⟩,⟨⟨Z290,(R u85 Z1487 85),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z290⟩,⟨Z554,Z1765,Z3521,Z554⟩,⟨Z792,(R u57 Z2076 57),Z3830,Z792⟩,⟨(R u21 Z1080 21),Z2418,Z4153,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1171 85),(R Z2487 u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z434 65),Z1559,(R (R Z3233 u59 59) u64 64),(R u65 Z434 65)⟩,⟨(R Z617 u108 108),(R u37 Z1875 37),Z3614,(R Z617 u108 108)⟩,⟨Z824,(R u37 Z2278 37),Z3881,Z824⟩⟩,⟨⟨(R u1 Z104 1),(R u57 (R u26 Z1239 26) 57),(R Z2643 u113 113),(R u1 Z104 1)⟩,⟨(R u106 Z503 106),Z1584,Z3325,(R u106 Z503 106)⟩,⟨Z706,Z1958,Z3680,Z706⟩,⟨(R Z957 u17 17),Z2359,Z3946,(R Z957 u17 17)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1389 u89 89) u123 123),(R (R Z2829 u53 53) u56 56),(R u100 Z177 100)⟩,⟨Z534,Z1653,Z3439,Z534⟩,⟨Z778,(R u101 Z1999 101),Z3760,Z778⟩,⟨Z1036,Z2395,Z4058,Z1036⟩⟩,⟨⟨Z334,(R u62 Z1504 62),(R u62 (R u57 Z3106 57) 62),Z334⟩,⟨Z558,(R (R Z1788 u33 33) u36 36),Z3539,Z558⟩,⟨Z804,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3854,Z804⟩,⟨(R u85 Z1105 85),Z2425,(R u85 Z1105 85),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1190,(R (R u50 Z2563 50) u58 58),(R u1 Z44 1)⟩,⟨(R u26 Z462 26),Z1563,(R (R Z3260 u123 123) u125 125),(R u26 Z462 26)⟩,⟨Z647,(R u101 Z1895 101),Z3620,Z647⟩,⟨(R u26 Z894 26),(R u101 Z2311 101),Z3896,(R u26 Z894 26)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1251 57),(R u50 Z2651 50),(R u65 Z128 65)⟩,⟨Z515,Z1589,Z3333,Z515⟩,⟨Z720,(R u37 Z1969 37),Z3703,Z720⟩,⟨Z970,Z2370,Z3965,Z970⟩⟩,⟨⟨(R u100 Z183 100),Z1425,(R u57 Z2923 57),(R u100 Z183 100)⟩,⟨Z543,Z1658,Z3501,Z543⟩,⟨Z783,Z2026,Z3780,Z783⟩,⟨Z1041,Z2409,Z4072,Z1041⟩⟩,⟨⟨(R Z349 u69 69),(R u62 (R u26 Z1513 26) 62),(R u57 Z3118 57),(R Z349 u69 69)⟩,⟨(R Z588 u28 28),(R u100 Z1799 100),Z3564,(R Z588 u28 28)⟩,⟨Z809,(R Z2194 u59 59),Z3861,Z809⟩,⟨(R u21 Z1131 21),Z2435,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1206 u56 56),Z2601,(R u65 Z71 65)⟩,⟨(R u26 Z476 26),Z1570,(R (R (R Z3312 u120 120) u124 124) u126 126),(R u26 Z476 26)⟩,⟨(R Z668 u69 69),(R u37 Z1908 37),Z3649,(R Z668 u69 69)⟩,⟨Z921,(R u62 Z2332 62),Z3919,Z921⟩⟩,⟨⟨Z141,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z2695 u114 114) u120 120) u124 124),Z141⟩,⟨Z519,Z1606,Z3353,Z519⟩,⟨Z751,(R u37 Z1974 37),Z3722,Z751⟩,⟨(R Z984 u81 81),Z2383,Z3974,(R Z984 u81 81)⟩⟩,⟨⟨Z258,(R (R Z1442 u90 90) u124 124),(R u57 Z2927 57),Z258⟩,⟨Z547,(R u106 (R u100 Z1749 100) 106),Z3512,Z547⟩,⟨Z788,(R u100 Z2044 100),Z3789,Z788⟩,⟨(R u85 Z1066 85),Z2414,(R (R Z4129 u56 56) u120 120),(R u85 Z1066 85)⟩⟩,⟨⟨Z372,(R u62 (R u26 Z1519 26) 62),(R u62 Z3178 62),Z372⟩,⟨Z592,(R Z1817 u97 97),Z3572,Z592⟩,⟨Z814,(R (R Z2218 u105 105) u108 108),Z3866,Z814⟩,⟨(R u21 Z1142 21),(R Z2458 u64 64),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1166 85),(R Z2483 u108 108),(R u65 Z25 65)⟩,⟨Z405,Z1556,Z3211,Z405⟩,⟨(R Z614 u108 108),(R (R u100 Z1868 100) u108 108),Z3609,(R Z614 u108 108)⟩,⟨Z820,Z2230,Z3876,Z820⟩⟩,⟨⟨(R u1 Z92 1),Z1220,(R Z2618 u59 59),(R u1 Z92 1)⟩,⟨Z496,Z1579,Z3321,Z496⟩,⟨Z692,(R u101 Z1933 101),Z3666,Z692⟩,⟨Z945,(R u62 Z2349 62),(R (R Z3936 u56 56) u120 120),Z945⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1365 u28 28) u59 59),Z2806,(R u100 Z174 100)⟩,⟨Z531,Z1643,Z3427,Z531⟩,⟨Z775,(R u101 Z1988 101),Z3756,Z775⟩,⟨(R Z1013 u28 28),Z2390,Z4050,(R Z1013 u28 28)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1496 u89 89) u125 125),(R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64),(R Z296 u69 69)⟩,⟨Z555,Z1782,Z3522,Z555⟩,⟨Z793,(R u57 Z2080 57),Z3833,Z793⟩,⟨(R u21 Z1081 21),Z2420,(R (R Z4164 u56 56) u120 120),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1180,(R u57 (R u50 Z2490 50) 57),(R u1 Z38 1)⟩,⟨(R u65 Z443 65),Z1560,(R (R Z3234 u59 59) u64 64),(R u65 Z443 65)⟩,⟨Z618,(R u37 Z1879 37),Z3615,Z618⟩,⟨Z825,(R u37 Z2281 37),Z3882,Z825⟩⟩,⟨⟨(R u65 Z116 65),(R u57 (R u26 Z1242 26) 57),(R (R Z2644 u113 113) u123 123),(R u65 Z116 65)⟩,⟨(R Z506 u90 90),Z1585,Z3327,(R Z506 u90 90)⟩,⟨Z712,(R u37 Z1959 37),Z3689,Z712⟩,⟨(R Z959 u17 17),(R u106 Z2362 106),Z3954,(R Z959 u17 17)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1390 u89 89) u123 123),(R (R Z2830 u53 53) u56 56),(R u100 Z180 100)⟩,⟨Z539,Z1655,Z3447,Z539⟩,⟨Z780,(R u101 Z2000 101),Z3762,Z780⟩,⟨Z1038,Z2399,(R (R Z4061 u56 56) u120 120),Z1038⟩⟩,⟨⟨Z335,(R u62 (R u26 Z1507 26) 62),(R u62 (R u57 Z3111 57) 62),Z335⟩,⟨Z559,(R u100 Z1796 100),Z3545,Z559⟩,⟨Z806,Z2170,Z3858,Z806⟩,⟨(R u85 Z1106 85),Z2426,(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1194,(R (R u50 Z2565 50) u58 58),(R u65 Z63 65)⟩,⟨(R u26 Z465 26),Z1565,(R (R Z3263 u123 123) u125 125),(R u26 Z465 26)⟩,⟨Z648,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3635,Z648⟩,⟨(R u50 (R u26 Z898 26) 50),(R u101 Z2317 101),Z3897,(R u50 (R u26 Z898 26) 50)⟩⟩,⟨⟨(R u65 Z129 65),(R u26 Z1296 26),(R u60 Z2656 60),(R u65 Z129 65)⟩,⟨Z516,Z1592,Z3337,Z516⟩,⟨Z721,(R u37 Z1970 37),Z3704,Z721⟩,⟨Z971,(R u106 Z2373 106),Z3966,Z971⟩⟩,⟨⟨Z184,Z1426,(R u57 Z2924 57),Z184⟩,⟨Z544,Z1712,Z3505,Z544⟩,⟨Z784,(R Z2033 u36 36),Z3783,Z784⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2411,(R (R Z4075 u56 56) u120 120),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z352 u69 69),(R u62 Z1515 62),(R u57 Z3124 57),(R Z352 u69 69)⟩,⟨(R Z589 u28 28),(R u100 Z1800 100),Z3568,(R Z589 u28 28)⟩,⟨Z810,(R Z2195 u59 59),Z3862,Z810⟩,⟨(R u21 Z1133 21),Z2439,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨Z87,Z1213,Z2604,Z87⟩,⟨(R Z481 u42 42),Z1571,(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z481 u42 42)⟩,⟨(R Z669 u69 69),(R u37 Z1910 37),Z3651,(R Z669 u69 69)⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),Z2333,Z3924,(R (R (R Z934 u81 81) u90 90) u114 114)⟩⟩,⟨⟨Z146,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2753,Z146⟩,⟨Z520,(R (R Z1628 u28 28) u64 64),Z3408,Z520⟩,⟨Z762,Z1983,Z3737,Z762⟩,⟨(R Z985 u81 81),Z2385,(R (R Z3977 u56 56) u120 120),(R Z985 u81 81)⟩⟩,⟨⟨Z284,(R (R Z1443 u90 90) u124 124),(R u57 Z2928 57),Z284⟩,⟨Z548,(R u100 Z1751 100),Z3515,Z548⟩,⟨Z789,(R u100 Z2048 100),Z3820,Z789⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2415,Z4132,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z400,Z1529,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z400⟩,⟨Z594,(R u100 Z1845 100),Z3575,Z594⟩,⟨Z815,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3868,Z815⟩,⟨(R u21 Z1143 21),(R Z2460 u64 64),(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
