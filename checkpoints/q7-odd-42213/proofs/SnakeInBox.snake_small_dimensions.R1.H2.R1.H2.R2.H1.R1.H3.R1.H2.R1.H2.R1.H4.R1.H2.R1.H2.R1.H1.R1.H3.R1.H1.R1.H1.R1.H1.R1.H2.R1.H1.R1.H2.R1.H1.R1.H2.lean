import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2728368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 57349) (lf 57349)) (node (lf 53328528793617) (lf 98967321215016) (lf 53328528793617) (lf 53328528793617)) (lf 8254906427) (lf 68725987057741)) (node (node (lf 11342520453) (lf 3424565) (lf 11342520453) (lf 11342520453)) (node (lf 88859811084653856798556166) (lf 876611) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819292335) (lf 1044961022799544484)) (node (node (lf 99516071190675) (lf 3375461) (lf 99516071190675) (lf 99516071190675)) (lf 15906250925) (lf 15637979273) (lf 139104127590573)) (node (node (lf 101715631349909) (lf 92369177608216) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 15101206733) (lf 8121147447))) (node (node (node (lf 4630585349) (lf 3457297) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454623) (lf 105565196386356) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311901) (lf 15101321431)) (node (node (lf 918828892453707908) (lf 3277119) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26940786663461) (lf 1966292) (lf 26940786663461) (lf 26940786663461)) (lf 106115557105825) (lf 9076870068535266164902)) (node (node (lf 1237015) (lf 3211631) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 1695949) (lf 16040714415)) (node (node (lf 87421711769747) (lf 86871887822876) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 14698602707) (lf 13872496543863466164312))) (node (node (node (lf 1105927) (lf 3490077) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 14228570166) (lf 417827) (lf 417827)) (lf 139101174472877) (lf 6510338129)) (node (node (lf 82209907356971112272592904) (lf 3260743) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8560118009301034123428) (lf 136354475212896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 15638257833)) (node (node (lf 84023517546408279781031942) (lf 3506553) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416572945) (lf 14027432133) (lf 958515)) (node (node (lf 88521223397525) (lf 138548935098396) (lf 88521223397525) (lf 88521223397525)) (lf 9076653869361651826838) (lf 103367511432038939215151174) (lf 8389615725))) (node (node (node (lf 13355901063) (lf 3522857) (lf 13355901063) (lf 13355901063)) (node (lf 125906229469349) (lf 126456722931776) (lf 125906229469349) (lf 125906229469349)) (lf 11732417495893935570974) (lf 1053968771944571074)) (node (node (lf 10403111059) (lf 3391835) (lf 10403111059) (lf 10403111059)) (node (lf 1532079) (lf 16644923512) (lf 1532079) (lf 1532079)) (lf 56630687883271) (lf 1941739)) (node (node (lf 118209782145159) (lf 9663963152) (lf 118209782145159) (lf 118209782145159)) (lf 7084346957107568115856) (lf 14966989007) (lf 2056419)) (node (node (lf 86441664369572614550765582) (lf 138549069316126) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614280873) (lf 53332287348761) (lf 137454927200446)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 13087604776) (lf 53328528777241) (lf 53328528777241)) (lf 12685107379) (lf 1826911)) (node (node (lf 1155085) (lf 3359031) (lf 1155085) (lf 1155085)) (node (lf 127005338443943) (lf 1966147) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 57731273252903)) (node (node (lf 117110136283283) (lf 3359079) (lf 117110136283283) (lf 117110136283283)) (lf 15906349229) (lf 127556637982856) (lf 9298240007368015970476)) (node (node (lf 828750302635278484) (lf 10201096216) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363716799950764785684) (lf 16175079633) (lf 2040055))) (node (node (node (lf 2483200005) (lf 3293461) (lf 2483200005) (lf 2483200005)) (node (lf 123705863938193) (lf 117659824472116) (lf 123705863938193) (lf 123705863938193)) (lf 95509714830349899919687724) (lf 15101321375)) (node (node (lf 43432789794823) (lf 3408193) (lf 43432789794823) (lf 43432789794823)) (node (lf 10920940892388331929636) (lf 125358687682646) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 869299194305052832) (lf 57731273498665)) (node (node (lf 17044108140551) (lf 3342703) (lf 17044108140551) (lf 17044108140551)) (lf 12819226791) (lf 1794255) (lf 132507192107185)) (node (node (lf 120409073901723) (lf 105563585773596) (lf 120409073901723) (lf 120409073901723)) (lf 34638307581975) (lf 117112149942421) (lf 136905708339384))) (node (node (node (lf 4764852231) (lf 3522847) (lf 4764852231) (lf 4764852231)) (node (lf 55528357437477) (lf 126456051843126) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 6510288929)) (node (node (lf 7674638256168252850316) (lf 3244363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8560118009301034107016) (lf 15772450916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15369609413) (lf 16712016101)) (node (node (lf 87421443301511) (lf 3219847) (lf 87421443301511) (lf 87421443301511)) (lf 106114751783057) (lf 13758931085) (lf 974899)) (node (node (lf 720662262378037388) (lf 100066161770526) (lf 720662262378037388) (lf 720662262378037388)) (lf 101717107974297) (lf 103367511432038939215052822) (lf 114852565098911132447113276))) (node (node (node (lf 22541666164741) (lf 3260715) (lf 22541666164741) (lf 22541666164741)) (node (lf 125906229436549) (lf 136352327729216) (lf 125906229436549) (lf 125906229436549)) (lf 106115691405471) (lf 107598678076773038304280612)) (node (node (lf 7748434236364146507923) (lf 3162463) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417261) (lf 16913399932) (lf 1417261) (lf 1417261)) (lf 15503843527) (lf 1941613)) (node (node (lf 1253401) (lf 13087408144) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 16040845519) (lf 1859763)) (node (node (lf 7010483411371519295630) (lf 12885426211) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 136902151184537) (lf 6241869851) (lf 8389599297)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 125355600674856) (lf 53330676293657) (lf 53330676293657)) (lf 9224227824150620029082) (lf 53332690001951)) (node (node (lf 42333143932933) (lf 3522871) (lf 42333143932933) (lf 42333143932933)) (node (lf 100617059360903) (lf 16912449603) (lf 100617059360903) (lf 100617059360903)) (lf 106115691421881) (lf 108202919607636519910162470)) (node (node (lf 117108257235077) (lf 3539303) (lf 117108257235077) (lf 117108257235077)) (lf 3288719399) (lf 630851) (lf 16175194343)) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 8855446076609906966672) (lf 2023655))) (node (node (node (lf 10000343173) (lf 3375385) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454617) (lf 12080472116) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472891) (lf 14967038159)) (node (node (lf 96216999387271) (lf 3195205) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318121824421) (lf 16107880534) (lf 97318121824421) (lf 97318121824421)) (lf 565315) (lf 136904835916005)) (node (node (lf 47830433718279) (lf 3506547) (lf 47830433718279) (lf 47830433718279)) (lf 16040583343) (lf 1679437) (lf 1085498367919587504)) (node (node (lf 981886983818403986) (lf 117658213859356) (lf 981886983818403986) (lf 981886983818403986)) (lf 11437512780695877238806) (lf 117112082825364) (lf 13946297033705294348346))) (node (node (node (lf 79187223900077411688054791) (lf 3309861) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 55528894341157) (lf 136351656640566) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 123709957996704)) (node (node (lf 1812111379) (lf 3211601) (lf 1812111379) (lf 1812111379)) (node (lf 385059) (lf 15435915366) (lf 385059) (lf 385059)) (lf 15369543813) (lf 136905372803241)) (node (node (lf 118207768879239) (lf 3383707) (lf 118207768879239) (lf 118207768879239)) (lf 132503030833321) (lf 5436465223) (lf 811091)) (node (node (lf 1302559) (lf 14228373534) (lf 1302559) (lf 1302559)) (lf 136902151184567) (lf 135804653068439) (lf 16980476092))) (node (node (node (lf 9731907719) (lf 3178801) (lf 9731907719) (lf 9731907719)) (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (lf 12953575607) (lf 107598678076773038304034852)) (node (node (lf 29139004465171) (lf 3318163) (lf 29139004465171) (lf 29139004465171)) (lf 7315267629) (lf 15503777927) (lf 13429788191944845393964)) (node (node (lf 10330573015638421454868) (lf 126453501706256) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3691405331) (lf 1712209) (lf 8121131109)) (node (node (lf 1318945) (lf 14362001443) (lf 1318945) (lf 1318945)) (lf 9150449853405433594008) (lf 14967070931) (lf 211114554818624)))) (node (node (node (node (lf 106662426886276) (lf 3244303) (lf 106662426886276) (lf 106662426886276)) (node (lf 106113677910169) (lf 16107503656) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 123710025195735)) (node (node (lf 95118293082253) (lf 3326269) (lf 95118293082253) (lf 95118293082253)) (node (lf 819750800968704134) (lf 15302557796) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115691389089) (lf 131407143297191)) (node (node (lf 117110136283269) (lf 3260781) (lf 117110136283269) (lf 117110136283269)) (lf 4228243495) (lf 876623) (lf 16175194287)) (node (node (lf 32437673615379) (lf 15771828248) (lf 32437673615379) (lf 32437673615379)) (lf 846777897163571364) (lf 6107586579) (lf 16577781943))) (node (node (node (lf 13221601413) (lf 3490073) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671624773784) (lf 138550545711156) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115557138605) (lf 8265145767599913156766)) (node (node (lf 927828394321764486) (lf 3342661) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318121808009) (lf 126458870415456) (lf 97318121808009) (lf 97318121808009)) (lf 1614019) (lf 16175145191)) (node (node (lf 30238650327047) (lf 3408249) (lf 30238650327047) (lf 30238650327047)) (lf 35737416622121) (lf 6241755205) (lf 1085497268139327664)) (node (node (lf 33537050976269) (lf 10469859356) (lf 33537050976269) (lf 33537050976269)) (lf 7010591510958326464662) (lf 48934106488855) (lf 2056411))) (node (node (node (lf 10134610055) (lf 3375401) (lf 10134610055) (lf 10134610055)) (node (lf 99517413531813) (lf 14228652096) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211743) (lf 15101198496)) (node (node (lf 10134659219) (lf 3473751) (lf 10134659219) (lf 10134659219)) (node (lf 10994736881380318609442) (lf 138553901154406) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 8412670172895966150788) (lf 893035)) (node (node (lf 118209782145171) (lf 3342721) (lf 118209782145171) (lf 118209782145171)) (lf 106114751733905) (lf 5302181903) (lf 2056439)) (node (node (lf 86440483642843358226989070) (lf 126454441230366) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115288703145) (lf 1108003719927611542) (lf 16040845503))) (node (node (node (lf 92918464454789) (lf 3309873) (lf 92918464454789) (lf 92918464454789)) (node (lf 56628540153895) (lf 15301640259) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309471) (lf 128108474179749)) (node (node (lf 29139004465157) (lf 3440993) (lf 29139004465157) (lf 29139004465157)) (lf 7315234829) (lf 13356277897) (lf 139104396091597)) (node (node (lf 88520954929301) (lf 138548129792016) (lf 88520954929301) (lf 88520954929301)) (lf 12148170899) (lf 15101206735) (lf 7852564533)) (node (node (lf 53328528793629) (lf 1925155) (lf 53328528793629) (lf 53328528793629)) (lf 1531963) (lf 1126021967331868826) (lf 3227907))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 286725) (lf 286725)) (node (lf 53330676293663) (lf 100066832859176) (lf 53330676293663) (lf 53330676293663)) (lf 8254873627) (lf 53332555702301)) (node (node (lf 11342585993) (lf 3473717) (lf 11342585993) (lf 11342585993)) (node (lf 88859811120685952352403462) (lf 1925187) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819292319) (lf 1062975421309026468)) (node (node (lf 117108257235091) (lf 3391845) (lf 117108257235091) (lf 117108257235091)) (lf 12684992677) (lf 127557309087940) (lf 130307497500845)) (node (node (lf 101715094446217) (lf 98966247473176) (lf 101715094446217) (lf 101715094446217)) (lf 33538661720085) (lf 16174948557) (lf 7986798679))) (node (node (node (lf 1409392645) (lf 3522833) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893785) (lf 12080144436) (lf 106113677893785) (lf 106113677893785)) (lf 33538661785629) (lf 123710025162911)) (node (node (lf 17043571204103) (lf 3309887) (lf 17043571204103) (lf 17043571204103)) (node (lf 22542605918217) (lf 16644735096) (lf 22542605918217) (lf 22542605918217)) (lf 7121298999747529801888) (lf 9076870067985174806694)) (node (node (lf 17044108140563) (lf 3244399) (lf 17044108140563) (lf 17044108140563)) (lf 12819243183) (lf 1679555) (lf 8855513644349823500462)) (node (node (lf 102815008792731) (lf 10469269532) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 14430134419) (lf 16712122600))) (node (node (node (lf 1543577607) (lf 3522845) (lf 1543577607) (lf 1543577607)) (node (lf 811043) (lf 117659958689846) (lf 811043) (lf 811043)) (lf 139101174472861) (lf 6510338081)) (node (node (lf 82209907429036952849072136) (lf 3342663) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8560081976655523119240) (lf 138553498501216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505150469) (lf 136905372803301)) (node (node (lf 87421443301523) (lf 3539321) (lf 87421443301523) (lf 87421443301523)) (lf 11215908654132681342992) (lf 15906513101) (lf 1007735)) (node (node (lf 103914654638235) (lf 10603487262) (lf 103914654638235) (lf 103914654638235)) (lf 9076653868811560468630) (lf 103366625961301253300994070) (lf 8389615677))) (node (node (node (lf 13356032135) (lf 3162411) (lf 13356032135) (lf 13356032135)) (node (lf 125905424130181) (lf 12885778496) (lf 125905424130181) (lf 125905424130181)) (lf 11732417495893935505438) (lf 1876069)) (node (node (lf 14161207443) (lf 3490139) (lf 14161207443) (lf 14161207443)) (node (lf 1925295) (lf 16912449643) (lf 1925295) (lf 1925295)) (lf 12027664488512300269574) (lf 1958123)) (node (node (lf 6715326495144419672198) (lf 98965710602256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8855234388183685070992) (lf 16040730831) (lf 2056403)) (node (node (lf 88521357615255) (lf 11274616867) (lf 88521357615255) (lf 88521357615255)) (lf 136901614280857) (lf 66526426882073) (lf 135255903944894)))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528777233) (lf 14228455464) (lf 53328528777233) (lf 53328528777233)) (lf 12685107355) (lf 53332690034775)) (node (node (lf 15944059559941) (lf 3408183) (lf 15944059559941) (lf 15944059559941)) (node (lf 100616656707719) (lf 1966275) (lf 100616656707719) (lf 100616656707719)) (lf 4362592305) (lf 56631493189671)) (node (node (lf 99516339658901) (lf 3408231) (lf 99516339658901) (lf 99516339658901)) (lf 15906218125) (lf 127557309087880) (lf 9298226494919463764140)) (node (node (lf 828746454143238280) (lf 13087473688) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363716796102272647188) (lf 15101206673) (lf 16712130791))) (node (node (node (lf 4630683653) (lf 3211543) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454621) (lf 123157382692916) (lf 123708011454621) (lf 123708011454621)) (lf 95509714830349899516968988) (lf 14967070935)) (node (node (lf 9961593105863934074886) (lf 3440961) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 10920940888539839889416) (lf 126458199326806) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 869299194036617376) (lf 66527500754985)) (node (node (lf 30238650343447) (lf 3482023) (lf 30238650343447) (lf 30238650343447)) (lf 11745419407) (lf 1925327) (lf 132507192074449)) (node (node (lf 837756402579759250) (lf 10469531676) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579116744491030) (lf 14295908548) (lf 16712007864))) (node (node (node (lf 2617434119) (lf 3178789) (lf 2617434119) (lf 2617434119)) (node (lf 29139809902597) (lf 12214689846) (lf 29139809902597) (lf 29139809902597)) (lf 139100905906333) (lf 106389051217826615441096736)) (node (node (lf 7674638256168252850312) (lf 3293515) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 385069) (lf 16107995236) (lf 385069) (lf 385069)) (lf 13758931077) (lf 136904835899561)) (node (node (lf 100615985504407) (lf 3277179) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607919) (lf 15906480269) (lf 1007715)) (node (node (lf 846764701413228692) (lf 105563719991326) (lf 846764701413228692) (lf 846764701413228692)) (lf 136901614297269) (lf 103367511432038389123694614) (lf 16980590828))) (node (node (node (lf 22541666230281) (lf 3309867) (lf 22541666230281) (lf 22541666230281)) (node (lf 810742502202318980) (lf 138551351017536) (lf 810742502202318980) (lf 810742502202318980)) (lf 12953575611) (lf 107598382910851810972958756)) (node (node (lf 1220629) (lf 3211615) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 138555109113976) (lf 3288703013) (lf 3288703013)) (lf 13893165191) (lf 68726792429645)) (node (node (lf 13745439023113) (lf 14228258832) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 14966972559) (lf 1728691)) (node (node (lf 8191210140627843104918) (lf 548899) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 8255168603) (lf 8389402689)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 88521357631633) (lf 126455112319016) (lf 88521357631633) (lf 88521357631633)) (lf 1548349) (lf 53332689936415)) (node (node (lf 9887797121270329483268) (lf 3440955) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 127005875364007) (lf 16913031292) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421873) (lf 108203214755541699262988326)) (node (node (lf 117110136316053) (lf 3178861) (lf 117110136316053) (lf 117110136316053)) (lf 4228259887) (lf 745549) (lf 132507192058063)) (node (node (lf 17044376608787) (lf 125354526933016) (lf 17044376608787) (lf 17044376608787)) (lf 103916265447573) (lf 1728595) (lf 2023639))) (node (node (node (lf 11074084997) (lf 3408153) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454609) (lf 15772057652) (lf 123708011454609) (lf 123708011454609)) (lf 103916399665309) (lf 122609976598687)) (node (node (lf 113809185431687) (lf 3227973) (lf 113809185431687) (lf 113809185431687)) (node (lf 92919941079177) (lf 136353804124246) (lf 92919941079177) (lf 92919941079177)) (lf 581699) (lf 15638257893)) (node (node (lf 47832447000599) (lf 3539315) (lf 47832447000599) (lf 47832447000599)) (lf 16040452239) (lf 5436448837) (lf 8892402629997261095088)) (node (node (lf 981886983952621714) (lf 123155772080156) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512784544503480342) (lf 14295793812) (lf 2072827))) (node (node (node (lf 10134560903) (lf 3162407) (lf 10134560903) (lf 10134560903)) (node (lf 55528894275589) (lf 138550679928886) (lf 55528894275589) (lf 55528894275589)) (lf 1564735) (lf 15101313184)) (node (node (lf 5570207763) (lf 3244369) (lf 5570207763) (lf 5570207763)) (node (lf 483375) (lf 15772467302) (lf 483375) (lf 483375)) (lf 125908377247941) (lf 16175145129)) (node (node (lf 118209782161559) (lf 3178881) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766673) (lf 5436465167) (lf 811059)) (node (node (lf 17044242358287) (lf 117658348077086) (lf 17044242358287) (lf 17044242358287)) (lf 101717107875993) (lf 1108007568553951430) (lf 16846282943))) (node (node (node (lf 92919001325703) (lf 3211569) (lf 92919001325703) (lf 92919001325703)) (node (lf 30239724216359) (lf 14362894422) (lf 30239724216359) (lf 30239724216359)) (lf 106115691307167) (lf 130307766132963)) (node (node (lf 15944596496389) (lf 3342687) (lf 15944596496389) (lf 15944596496389)) (lf 4094009381) (lf 127008023109831) (lf 139104396091621)) (node (node (lf 10330573011789929414664) (lf 15771762704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959840787) (lf 53331750412305) (lf 8121131061)) (node (node (lf 18144022470681) (lf 15033172003) (lf 18144022470681) (lf 18144022470681)) (lf 9150418326558640242840) (lf 14967070875) (lf 3162371)))) (node (node (node (node (lf 872488965) (lf 3260687) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 136350717116456) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 15101321435)) (node (node (lf 112710479126669) (lf 3162431) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035923583082487942) (lf 15436775526) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691323553) (lf 9076870068535266394310)) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468967) (lf 745539) (lf 132507191861423)) (node (node (lf 50029859659795) (lf 16107372568) (lf 50029859659795) (lf 50029859659795)) (lf 846777897163571348) (lf 14430150867) (lf 16577650871))) (node (node (node (lf 11074183301) (lf 3522841) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624773776) (lf 105565330604086) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 1843297)) (node (node (lf 927837190414786694) (lf 3162439) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128104984289445) (lf 15033262176) (lf 128104984289445) (lf 128104984289445)) (lf 1630403) (lf 132506789404841)) (node (node (lf 47832447049751) (lf 3424633) (lf 47832447049751) (lf 47832447049751)) (lf 26941189333009) (lf 7315497029) (lf 974965)) (node (node (lf 85835946946058649289785356) (lf 15771861020) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9076653869361651925158) (lf 52232641470535) (lf 2056379))) (node (node (node (lf 11208351879) (lf 3408169) (lf 11208351879) (lf 11208351879)) (node (lf 95119098552453) (lf 117660629778496) (lf 95119098552453) (lf 95119098552453)) (lf 34638576148511) (lf 1859683)) (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (node (lf 1433773) (lf 1966187) (lf 1433773) (lf 1433773)) (lf 1630279) (lf 909419)) (node (node (lf 100615985488007) (lf 83572547584016) (lf 100615985488007) (lf 100615985488007)) (lf 132504104607913) (lf 7449862223) (lf 2023651)) (node (node (lf 86441664234464075638292494) (lf 15771877406) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115288703129) (lf 1108007568553853078) (lf 137455464202462))) (node (node (node (lf 9731907717) (lf 3326257) (lf 9731907717) (lf 9731907717)) (node (lf 56627600613383) (lf 15302418532) (lf 56627600613383) (lf 56627600613383)) (lf 12819325111) (lf 130307497435301)) (node (node (lf 10182728842672787832836) (lf 3490145) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 90673421238059478307602444) (lf 15637995657) (lf 139104396091565)) (node (node (lf 88520954929289) (lf 85772107743256) (lf 88520954929289) (lf 88520954929289)) (lf 12550856883) (lf 16174948559) (lf 2023543)) (node (node (lf 18144022437905) (lf 1966115) (lf 18144022437905) (lf 18144022437905)) (lf 4228358203) (lf 68725987057755) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 18143888220177) (lf 105564391079976) (lf 18143888220177) (lf 18143888220177)) (lf 94905178124558541550665754) (lf 68725987057693)) (node (node (lf 11342651529) (lf 3506485) (lf 11342651529) (lf 11342651529)) (node (lf 100617059377319) (lf 1597547) (lf 100617059377319) (lf 100617059377319)) (lf 12819226783) (lf 1062977070777794724)) (node (node (lf 99516339626131) (lf 3457381) (lf 99516339626131) (lf 99516339626131)) (lf 11611185293) (lf 114362498449544) (lf 139104127393965)) (node (node (lf 101715631349897) (lf 100065759117336) (lf 101715631349897) (lf 101715631349897)) (lf 11363464594523139899412) (lf 132506252353741) (lf 7986798647))) (node (node (node (lf 2483134469) (lf 3391763) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938201) (lf 13087703092) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 15101321423)) (node (node (lf 25840603766799) (lf 3350935) (lf 25840603766799) (lf 25840603766799)) (node (lf 26940786663433) (lf 16913170556) (lf 26940786663433) (lf 26940786663433)) (lf 869299194305118384) (lf 1908841)) (node (node (lf 30238247673875) (lf 3260783) (lf 30238247673875) (lf 30238247673875)) (lf 11879702671) (lf 1794253) (lf 132507192107241)) (node (node (lf 120407194837147) (lf 92369446043676) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680295) (lf 14698569875) (lf 136905708339384))) (node (node (node (lf 2617319431) (lf 3359007) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (lf 103915996946589) (lf 6510321745)) (node (node (lf 6493974569610265067656) (lf 3162443) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8560118005452542083208) (lf 126459138850916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1459208065340948484) (lf 16175145189)) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783081) (lf 14027432077) (lf 974947)) (node (node (lf 103914654638229) (lf 92369580261406) (lf 103914654638229) (lf 103914654638229)) (lf 106115288719541) (lf 103367511432038939215151126) (lf 8389501021))) (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 15772155968) (lf 99517413499013) (lf 99517413499013)) (lf 11732417495893667069982) (lf 59930162274341)) (node (node (lf 12013756563) (lf 3539291) (lf 12013756563) (lf 12013756563)) (node (lf 1925307) (lf 16913358972) (lf 1925307) (lf 1925307)) (lf 12027736546106338197510) (lf 1925347)) (node (node (lf 7895918115861830975622) (lf 100065222246416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8855301943827497320592) (lf 14966972615) (lf 2056371)) (node (node (lf 122606352326807) (lf 12080021539) (lf 122606352326807) (lf 122606352326807)) (lf 106115288604825) (lf 66526963769369) (lf 1126035162746568894)))) (node (node (node (node (lf 1106053) (lf 3490055) (lf 1106053) (lf 1106053)) (node (lf 53330676293661) (lf 117659019165736) (lf 53330676293661) (lf 53330676293661)) (lf 12819325083) (lf 53332690034719)) (node (node (lf 24740957921293) (lf 3473719) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875314855) (lf 16643981379) (lf 127005875314855) (lf 127005875314855)) (lf 4362575905) (lf 108203214782563847118798918)) (node (node (lf 117108525703317) (lf 3457383) (lf 117108525703317) (lf 117108525703317)) (lf 8707709976289488437388) (lf 127557309071496) (lf 1957999)) (node (node (lf 828750302635278472) (lf 14228324376) (lf 828750302635278472) (lf 828750302635278472)) (lf 93091568025196665124454420) (lf 16174948497) (lf 16712130775))) (node (node (node (lf 4630814725) (lf 3227927) (lf 4630814725) (lf 4630814725)) (node (lf 106113677861009) (lf 125356405981236) (lf 106113677861009) (lf 106113677861009)) (lf 106115557187765) (lf 122610245099679)) (node (node (lf 9961593105864873598982) (lf 3547567) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 10920940892388331929608) (lf 14362173526) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 869298094524989600) (lf 66527500738601)) (node (node (lf 47830836387863) (lf 3359091) (lf 47830836387863) (lf 47830836387863)) (lf 16040452263) (lf 1925339) (lf 132507057660081)) (node (node (lf 981871590655615122) (lf 13087506460) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512784544503578662) (lf 14295908500) (lf 8389615707))) (node (node (node (lf 4764917767) (lf 3195173) (lf 4764917767) (lf 4764917767)) (node (lf 55528894308389) (lf 15772074038) (lf 55528894308389) (lf 55528894308389)) (lf 7084401006900703232156) (lf 123710025113761)) (node (node (lf 7674638256168252833928) (lf 3342667) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 483373) (lf 136354743648356) (lf 483373) (lf 483373)) (lf 15369674949) (lf 15638241449)) (node (node (lf 118208171548823) (lf 3391869) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849681) (lf 1062963875027648652) (lf 1007699)) (node (node (lf 846763051944411276) (lf 10603749406) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115288719529) (lf 122609976631447) (lf 139105000063164))) (node (node (node (lf 9740061023700435124228) (lf 3326251) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1026915284316102788) (lf 1736771) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115691372719) (lf 107598678058756990325784612)) (node (node (lf 15944596496403) (lf 3244383) (lf 15944596496403) (lf 15944596496403)) (lf 4094042157) (lf 15503909063) (lf 68726792429613)) (node (node (lf 10330320810210796666888) (lf 117657408552976) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187603) (lf 16040714383) (lf 1126035161941164210)) (node (node (lf 8191210140627843072142) (lf 1597475) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7084382990303170461848) (lf 6376087579) (lf 8120967233)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 106113677910173) (lf 11275165736) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 52232909938719)) (node (node (lf 9887797121271134789636) (lf 3506491) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 127005338427527) (lf 14363033686) (lf 127005338427527) (lf 127005338427527)) (lf 106115691421857) (lf 108203214782563847118569510)) (node (node (lf 117108525670533) (lf 3195245) (lf 117108525670533) (lf 117108525670533)) (lf 3288719375) (lf 647235) (lf 132507192058031)) (node (node (lf 32437673631771) (lf 126454038577176) (lf 32437673631771) (lf 32437673631771)) (lf 101716973625493) (lf 6107619411) (lf 2023607))) (node (node (node (lf 13221568645) (lf 3424537) (lf 13221568645) (lf 13221568645)) (node (lf 7084274890716363292816) (lf 16107601972) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021045) (lf 14967038111)) (node (node (lf 96217938927759) (lf 3260741) (lf 96217938927759) (lf 96217938927759)) (node (lf 128104447402149) (lf 138552827412566) (lf 128104447402149) (lf 128104447402149)) (lf 680003) (lf 128108608659625)) (node (node (lf 30238650327059) (lf 3252619) (lf 30238650327059) (lf 30238650327059)) (lf 8781505959783715618958) (lf 7315529805) (lf 1085498367919390896)) (node (node (lf 1286173) (lf 125354795368476) (lf 1286173) (lf 1286173)) (lf 105015777091751) (lf 1761367) (lf 16980599003))) (node (node (node (lf 11208302727) (lf 3211559) (lf 11208302727) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 12885450816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244535) (lf 123709957996704)) (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (node (lf 876591) (lf 16108011622) (lf 876591) (lf 876591)) (lf 117111747289221) (lf 16712016041)) (node (node (lf 100615985488019) (lf 3211649) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607917) (lf 6375989319) (lf 679987)) (node (node (lf 34636696870935) (lf 123155906297886) (lf 34636696870935) (lf 34636696870935)) (lf 136901614297257) (lf 999917328870719638) (lf 16577847487))) (node (node (node (lf 10268778631) (lf 3244337) (lf 10268778631) (lf 10268778631)) (node (lf 56628003282983) (lf 15033172035) (lf 56628003282983) (lf 56628003282983)) (lf 12953575599) (lf 130307766132933)) (node (node (lf 29139004497941) (lf 3375457) (lf 29139004497941) (lf 29139004497941)) (lf 7315234853) (lf 8486466157489704943750) (lf 132507057823949)) (node (node (lf 10330573015638421454856) (lf 16107307024) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12282405043) (lf 53331750395921) (lf 8389566565)) (node (node (lf 18144022470673) (lf 15301640227) (lf 18144022470673) (lf 18144022470673)) (lf 9150449853405433495704) (lf 14698569883) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 3293455) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910161) (lf 138549740404776) (lf 106113677910161) (lf 106113677910161)) (lf 68723839311925) (lf 123710025195679)) (node (node (lf 112711552835717) (lf 3211583) (lf 112711552835717) (lf 112711552835717)) (node (lf 1035927981531652230) (lf 1736811) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115557171377) (lf 9076870068535266394278)) (node (node (lf 7822122132367603810436) (lf 3342701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449600047) (lf 876635) (lf 16040911055)) (node (node (lf 50031738740763) (lf 136349643374616) (lf 50031738740763) (lf 50031738740763)) (lf 828761849185206420) (lf 14698586323) (lf 2039929))) (node (node (node (lf 13221666949) (lf 3244315) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 12214362166) (lf 303139) (lf 303139)) (lf 139101174472885) (lf 6510338141)) (node (node (lf 927837191354310790) (lf 3211591) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 128104447385737) (lf 15772418144) (lf 128104447385737) (lf 128104447385737)) (lf 1728707) (lf 16712016103)) (node (node (lf 47832446984199) (lf 3449251) (lf 47832446984199) (lf 47832446984199)) (lf 35737416605737) (lf 7315628109) (lf 958563)) (node (node (lf 85837127663781805736280084) (lf 16107405340) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9076653869361651925142) (lf 52232641470487) (lf 16846119099))) (node (node (node (lf 13355835527) (lf 3457321) (lf 13355835527) (lf 13355835527)) (node (lf 125905692598437) (lf 123158187999296) (lf 125905692598437) (lf 125905692598437)) (lf 34638307647519) (lf 6913040483)) (node (node (lf 12013707411) (lf 3539287) (lf 12013707411) (lf 12013707411)) (node (lf 1532077) (lf 1966315) (lf 1532077) (lf 1532077)) (lf 56630687948871) (lf 876643)) (node (node (lf 118208171532423) (lf 85771570872336) (lf 118208171532423) (lf 118208171532423)) (lf 132503030800529) (lf 6375989263) (lf 2023635)) (node (node (lf 86441664369572614550798358) (lf 16107421726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184565) (lf 9076798001593970114710) (lf 137455464202430))) (node (node (node (lf 92919001325701) (lf 3375413) (lf 92919001325701) (lf 92919001325701)) (node (lf 56628540203047) (lf 15435874371) (lf 56628540203047) (lf 56628540203047)) (lf 12819325087) (lf 1062977070778040516)) (node (node (lf 10182836931262867980292) (lf 3514795) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879686309) (lf 15638077637) (lf 132507057627309)) (node (node (lf 101715631349911) (lf 86871619387416) (lf 101715631349911) (lf 101715631349911)) (lf 12282388627) (lf 132506252353743) (lf 8121147495)) (node (node (lf 35736342749209) (lf 16643981347) (lf 35736342749209) (lf 35736342749209)) (lf 4094124083) (lf 53332555816989) (lf 3260675))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 35736342732825) (lf 11274838056) (lf 35736342732825) (lf 35736342732825)) (lf 12819341499) (lf 12839492372788972978204)) (node (node (lf 6198790635083801870468) (lf 3522869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196615) (lf 1925315) (lf 96218610196615) (lf 96218610196615)) (lf 7084410014100092207262) (lf 1892455)) (node (node (lf 117108525670547) (lf 3539301) (lf 117108525670547) (lf 117108525670547)) (lf 15906218149) (lf 1044949476048404616) (lf 8855504637150434525356)) (node (node (lf 720660063086346376) (lf 105563317338136) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363716799950764785700) (lf 123709085556881) (lf 7986667575))) (node (node (node (lf 4630618117) (lf 3277077) (lf 4630618117) (lf 4630618117)) (node (lf 106113677893777) (lf 14228553780) (lf 106113677893777) (lf 106113677893777)) (lf 68723570810909) (lf 123710025097375)) (node (node (lf 43432789811215) (lf 3375425) (lf 43432789811215) (lf 43432789811215)) (node (lf 26940786647049) (lf 123159664394326) (lf 26940786647049) (lf 26940786647049)) (lf 869299194305118368) (lf 66527500755045)) (node (node (lf 47830433718291) (lf 3285391) (lf 47830433718291) (lf 47830433718291)) (lf 16040468655) (lf 1925325) (lf 132507192107217)) (node (node (lf 120407060603027) (lf 100066027552796) (lf 120407060603027) (lf 120407060603027)) (lf 30239992635415) (lf 8043744303020015894674) (lf 16712122552))) (node (node (node (lf 4764803079) (lf 3490079) (lf 4764803079) (lf 4764803079)) (node (lf 29140078370853) (lf 125356540198966) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 6510288977)) (node (node (lf 7674638247921714299016) (lf 3195211) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8560118009301034123400) (lf 15301697636) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14295867589) (lf 132506789388457)) (node (node (lf 118207768879251) (lf 3195259) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849705) (lf 15906480325) (lf 974931)) (node (node (lf 103914654638221) (lf 98966650126366) (lf 103914654638221) (lf 103914654638221)) (lf 101717107974313) (lf 103367511405016791359471638) (lf 8389500989))) (node (node (node (lf 22541666164743) (lf 3244331) (lf 22541666164743) (lf 22541666164743)) (node (lf 125906229502117) (lf 16107700288) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405495) (lf 107598678076773038304280644)) (node (node (lf 14161240211) (lf 3277149) (lf 14161240211) (lf 14161240211)) (node (lf 128655344124076) (lf 16644964472) (lf 128655344124076) (lf 128655344124076)) (lf 14430101703) (lf 2056427)) (node (node (lf 7896026205551422750854) (lf 105562780467216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1466419) (lf 16040714439) (lf 1859795)) (node (node (lf 122606218076311) (lf 12214255651) (lf 122606218076311) (lf 122606218076311)) (lf 136902151184553) (lf 8255152219) (lf 8389599329)))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1204357) (lf 1204357)) (node (lf 53328528744465) (lf 123156577386536) (lf 53328528744465) (lf 53328528744465)) (lf 16845856923) (lf 53332690001999)) (node (node (lf 42333143965709) (lf 3506487) (lf 42333143965709) (lf 42333143965709)) (node (lf 127004935774343) (lf 16644595832) (lf 127004935774343) (lf 127004935774343)) (lf 11806208975238779502624) (lf 108203214782563847118798886)) (node (node (lf 99516071190661) (lf 3506535) (lf 99516071190661) (lf 99516071190661)) (lf 1433647) (lf 647245) (lf 1648378493627121710)) (node (node (lf 828750302635262088) (lf 117657945423896) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363716799950764670996) (lf 132506252353681) (lf 16712130743))) (node (node (node (lf 9463472261) (lf 3277079) (lf 9463472261) (lf 9463472261)) (node (lf 123705863905425) (lf 126455917625396) (lf 123705863905425) (lf 123705863905425)) (lf 106115557187741) (lf 14967070879)) (node (node (lf 87420906365063) (lf 3178821) (lf 87420906365063) (lf 87420906365063)) (node (lf 10920940892388331913224) (lf 15772336214) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1597507) (lf 132506789404901)) (node (node (lf 30238247673863) (lf 3391859) (lf 30238247673863) (lf 30238247673863)) (lf 12819226767) (lf 1053962173398220994) (lf 1085498367919587536)) (node (node (lf 981886983952629915) (lf 14228357148) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437512784544503578646) (lf 117112082825364) (lf 8255135803))) (node (node (node (lf 4765048839) (lf 3227941) (lf 4765048839) (lf 4765048839)) (node (lf 55528088969221) (lf 16107618358) (lf 55528088969221) (lf 55528088969221)) (lf 9298023808194401632412) (lf 15101313232)) (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (node (lf 876589) (lf 138553766936676) (lf 876589) (lf 876589)) (lf 14295801989) (lf 16712081641)) (node (node (lf 100615582834823) (lf 3416479) (lf 100615582834823) (lf 100615582834823)) (lf 106114751766697) (lf 1695823) (lf 1007667)) (node (node (lf 846764701413179532) (lf 13087522846) (lf 846764701413179532) (lf 846764701413179532)) (lf 106115288719513) (lf 122609976533143) (lf 16980590780))) (node (node (node (lf 92918464454791) (lf 3391789) (lf 92918464454791) (lf 92918464454791)) (node (lf 1026919682631049348) (lf 1736899) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691372703) (lf 107598678076771388835266596)) (node (node (lf 29138736029715) (lf 3277151) (lf 29138736029715) (lf 29138736029715)) (lf 3288702989) (lf 14430036103) (lf 59930162339885)) (node (node (lf 84628054144109948558278664) (lf 123154966773776) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3959873587) (lf 8781650092566125265038) (lf 8389599349)) (node (node (lf 8191210140077751713934) (lf 1736739) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9150449853405433594024) (lf 104576584825608357357961242) (lf 211114555015232)))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 123705863954589) (lf 15771959336) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 12913148743045081579550)) (node (node (lf 86321394720901) (lf 3244349) (lf 86321394720901) (lf 86321394720901)) (node (lf 127005875298439) (lf 15034122336) (lf 127005875298439) (lf 127005875298439)) (lf 106115691389105) (lf 108203214782563297027211302)) (node (node (lf 117110136348821) (lf 3244397) (lf 117110136348821) (lf 117110136348821)) (lf 7449485359) (lf 745551) (lf 16175194319)) (node (node (lf 50029859676187) (lf 10201423896) (lf 50029859676187) (lf 50029859676187)) (lf 103915996881045) (lf 5839151123) (lf 16577781975))) (node (node (node (lf 11074117765) (lf 3473689) (lf 11074117765) (lf 11074117765)) (node (lf 8264866511433774596240) (lf 136351522422836) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100906021021) (lf 14966972575)) (node (node (lf 113811198697607) (lf 3293509) (lf 113811198697607) (lf 113811198697607)) (node (lf 97318121824393) (lf 125359358771296) (lf 97318121824393) (lf 97318121824393)) (lf 811075) (lf 136905372803303)) (node (node (lf 47832446984211) (lf 3375481) (lf 47832446984211) (lf 47832446984211)) (lf 1450033) (lf 5436448781) (lf 1085498367650955440)) (node (node (lf 51129237069845) (lf 126454307012636) (lf 51129237069845) (lf 51129237069845)) (lf 105015642742935) (lf 52232775721031) (lf 16980598971))) (node (node (node (lf 13355786375) (lf 3309863) (lf 13355786375) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 13087801408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211759) (lf 123709957996704)) (node (node (lf 82814444134824463330082835) (lf 3408215) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 876603) (lf 136354877866086) (lf 876603) (lf 876603)) (lf 125908377182341) (lf 9150666052579048063144)) (node (node (lf 118208171532435) (lf 3309953) (lf 118208171532435) (lf 118208171532435)) (lf 132503030833297) (lf 7449731143) (lf 111830139851395718072385586)) (node (node (lf 52228882882575) (lf 125354929586206) (lf 52228882882575) (lf 52228882882575)) (lf 136901614297241) (lf 1108007568553951382) (lf 16577716415))) (node (node (node (lf 11342520455) (lf 3260721) (lf 11342520455) (lf 11342520455)) (node (lf 30239321546759) (lf 15033983072) (lf 30239321546759) (lf 30239321546759)) (lf 12953575583) (lf 130307766132901)) (node (node (lf 29138736029701) (lf 3408225) (lf 29138736029701) (lf 29138736029701)) (lf 7315365933) (lf 15637995717) (lf 132507057823917)) (node (node (lf 10330573015638421438472) (lf 136349106503696) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12550840499) (lf 1513254010252525584) (lf 8389566517)) (node (node (lf 35736342749213) (lf 15435874339) (lf 35736342749213) (lf 35736342749213)) (lf 9150449853405299277976) (lf 16846119067) (lf 3195139)))) (node (node (node (node (lf 2483101701) (lf 3326223) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954577) (lf 100067638165556) (lf 123705863954577) (lf 123705863954577)) (lf 35738221912093) (lf 123710025162959)) (node (node (lf 112711552966797) (lf 3244351) (lf 112711552966797) (lf 112711552966797)) (node (lf 1384489) (lf 1925332) (lf 1384489) (lf 1384489)) (lf 106115557171361) (lf 9076843046387410583718)) (node (node (lf 7822230220957683957892) (lf 3162479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449468943) (lf 12175328519692063703106) (lf 16040911023)) (node (node (lf 10404369013426366930962) (lf 138548666662936) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 846776247694688404) (lf 14295916691) (lf 8121032793))) (node (node (node (lf 13221798021) (lf 3391773) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 13087719478) (lf 319523) (lf 319523)) (lf 106115557073053) (lf 6510338137)) (node (node (lf 44533509398543) (lf 3227975) (lf 44533509398543) (lf 44533509398543)) (node (lf 6789194545579406164104) (lf 16107962464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1859779) (lf 136904835915945)) (node (node (lf 84023517438318590189256710) (lf 3473785) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 26941055115281) (lf 7315496973) (lf 958547)) (node (node (lf 85837127663781805736230924) (lf 136349911810076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9076626847213796245654) (lf 47834326425623) (lf 2072701))) (node (node (node (lf 11208417415) (lf 3506473) (lf 11208417415) (lf 11208417415)) (node (lf 99517145063557) (lf 125357211287616) (lf 99517145063557) (lf 99517145063557)) (lf 11732417495893935570990) (lf 15504023779)) (node (node (lf 14161191059) (lf 3359067) (lf 14161191059) (lf 14161191059)) (node (lf 1925293) (lf 16643981419) (lf 1925293) (lf 1925293)) (lf 56630151012359) (lf 1007723)) (node (node (lf 118209782210711) (lf 86871082516496) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607889) (lf 14027448519) (lf 2023603)) (node (node (lf 86441664369572614550798350) (lf 136350046027806) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 101716973658265) (lf 66526963769431) (lf 137455464071358))) (node (node (node (lf 10268778629) (lf 3391797) (lf 10268778629) (lf 10268778629)) (node (lf 56628540137479) (lf 15436636262) (lf 56628540137479) (lf 56628540137479)) (lf 105015642808479) (lf 1062977070778040484)) (node (node (lf 86321931657363) (lf 3539297) (lf 86321931657363) (lf 86321931657363)) (lf 12685025453) (lf 14027366537) (lf 139104127590605)) (node (node (lf 88520954912905) (lf 10200834072) (lf 88520954912905) (lf 88520954912905)) (lf 837769598330101906) (lf 132505178595473) (lf 8121147479)) (node (node (lf 53328528793625) (lf 16912449571) (lf 53328528793625) (lf 53328528793625)) (lf 4228341787) (lf 68725718605853) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5a3d8c6df0f61 0xf02576ca950bbe 0xef21dcc3b90ebe 0x11d417343c186ea) (w 0x253c4814aef88d6 0x17243a385c29207 0x172630885e10b87 0x174a578c3db0735)) (q (w 0x2352579c7930c62 0x1d4c1d848d592a2 0x25444444af58d26 0xebc57cc83115ef) (w 0x253257dc36902e2 0x15240e6494d929e 0x1d7c3b4869c95fb 0x28405980c695ff))) (q (q (w 0x1d8c3ed40b38a5e 0x36c0d54b018eba 0x235441841c18382 0x1712582c5c51607) (w 0x16b2583c7490eaa 0x2c2e3e58b098ec6 0x4ec586c369075d 0x2c463d987ca961f)) (q (w 0x534589c7930bad 0x2c5609d85c6829b 0x17562ea875d0bb5 0x16ba58bc61f09ce) (w 0x1d8c58cc119099e 0x2c7607a83889637 0x2c7e3aa873f0836 0x28122e4c12d0b91)))) (q (q (q (w 0x2a62590ca6907d6 0x2c8e5508aa50de6 0x2b0c535822113c1 0x2c9e10d818c964b) (w 0x11a6234847305cd 0x28e2594c2190319 0x253c41f4b2b9622 0x2cb63d987ce907f)) (q (w 0x29a2597c1130b59 0x2cc656089df0442 0x2c82599c94f1151 0x1e243d34b3587d2) (w 0x2ce638c8334966f 0x2c4259dcb350f55 0x299c52f8b3d8de6 0x2cf45084b3f94d6))) (q (q (w 0x231a5a0ca19143a 0xf9450d4b439292 0x2462590cb21166a 0x2752473c8e7124e) (w 0x193a48cc2310432 0x11dc0f44b358b12 0x2d1e21e8b2c968b 0x24b6405892d0ead)) (q (w 0x2d261ef83e31435 0x2d2e3d984470f9d 0x2c4a440c93d1101 0x1f7a5a6c59b0c6a) (w 0x24ac46c4b4f88ee 0x2bdc43e4b51921a 0x1f725aac3ad16a7 0x2d5e3d984710e22))))) (q (q (q (q (w 0x27844ee8b598f32 0x1eaa5adc9c913b2 0x120c1de4b5d8daa 0x1a943474b5f8f2a) (w 0x2d8e266850896c3 0x28ea5b2c6cd0cf9 0x280a5b3ca0507a6 0x2d9e5b383cf07ca)) (q (w 0x26144c083cd130d 0x23f447d4b6796ce 0x123c599887e91f7 0x2aca5b4c3851667) (w 0x17625a6caa3169a 0xf9c4ce4b6b89da 0x2db65908981130e 0x16aa5a2c2191689))) (q (q (w 0xfac51b4b6f898e 0x1f325a4cb491402 0x13bc2ed4b718f66 0x17522edc7930c6a) (w 0x1ffc40d4b7389de 0x206e1f08b5c8fff 0x2ada5bac62116e5 0x16242854b778d4e)) (q (w 0x2dee57b88a696f3 0x1d044558881071d 0x1eaa440cb69091e 0x17a432548ab8d9e) (w 0x1d7c1cd4b698bda 0x2dfe1a782e696fb 0x12b25c0c4c70b65 0x22241d64b8386b6)))) (q (q (q (w 0x2e1e2c48658970b 0xe125c4c3690715 0x2a8a1c2c38f0e82 0x1f421c7ca370226) (w 0x44c0c54b8b8de6 0x201e4038840971b 0x2cac420c43d0fa1 0x28d40898aa09657)) (q (w 0x21ac47888ca971f 0xb9a465c2d90a3e 0x10c422086e30e32 0x2e4e3e687311723) (w 0xefa5cac78d0f4d 0x1e3c3d34b978516 0x4241bc839a9733 0x2e7636a87a89737))) (q (q (w 0x625cfc35b0949 0x9641d04ba189de 0x2e9638c87309747 0x12aa5d3c43d0f9d) (w 0x21b25d4c21908ee 0x2e22436c2d9100a 0x4340c34b5596aa 0x13bc3c985d89757)) (q (w 0x21fc4a78938975b 0x2ec62cd85ac975f 0x2d561b4878116a9 0x19b25d9c7950779) (w 0x11243e74bb58ea6 0x120437d82e68893 0x1edc1734bb788f6 0x53631a814c9773)))))) (q (q (q (q (q (w 0x142a416c9351059 0xb9a5ddc5090a82 0x253c43f4bbd85fa 0x2a3e5478018977f) (w 0x22125e0c6f90fa1 0x1ecc2244bc391fa 0x2f1e14283b8978b 0x1e8a5e4c47b05cd)) (q (w 0x1e243d24bcb8f12 0x28ac1188a20979b 0x2e8625d8ba0979f 0x2f46553823114b5) (w 0x29725e9c35b0591 0x1f425eac2250446 0x24f449d4bd78dd2 0x2f6610d86529277))) (q (q (w 0x24045edc9511211 0x1d743b583be97bb 0x2f863da85f897bf 0xb625f1c6f30e61) (w 0x18a432b486b90d6 0xa3c1634be58436 0x151c3974be78d82 0x16940d385f897d3)) (q (w 0x2fae1ad8736834f 0x2fb61a782590591 0x2fbe37d83510e71 0x42e111810b031d) (w 0x6fa4e7c9cf0031 0x177c2e14bf18c0a 0x1b4c1ad82c697e7 0x2fde3c587a297eb)))) (q (q (q (w 0x2fe64c683e3144d 0x2fee43f894f10b5 0x22442e5880911b9 0x2ffe266868097fb) (w 0x1fe2600c7b30fb5 0x2c4338c03926a 0x1a041838708980b 0x111c1734c078cfa)) (q (w 0x300c4644c09886a 0xe72601c51f0016 0xda41c3426584ca 0x30361ba839c9817) (w 0xeb2607c6ff0cf9 0x112c1734c1186d2 0x20144014c13886e 0x20161bd876c9007))) (q (q (w 0x223c46dc8fd11b5 0x305e12682a8982b 0x129a60cc37b05cd 0x1bf42974c1b88ce) (w 0x12ec39b87310abe 0x1cdc180872e983b 0x2c3e3c38b0e983f 0x30863978c1f0e15)) (q (w 0xec2611c7bb05cd 0x3ac0e64c25982a 0x20ee404883a984f 0x12b4255843f08d1) (w 0x1fe40054c29842a 0x202c5c247f98ff6 0xca419084a48ff7 0xca419084a8970b))))) (q (q (q (q (w 0x1cdc2a1870a9857 0x1ac0ba4c2d8e62 0x30c64368928985f 0xef2619c12102e1) (w 0xe6261ac2931832 0x20244304c3786ea 0x2246404889090c3 0x221a61cc28905cd)) (q (w 0x301416c48099012 0x219e43382d8910f 0xb9a464c8c90a3d 0x10cc1734c05885a) (w 0x6942fc4433888a 0x20ca0d2c7b90c5e 0x216a222c87f129e 0xc0c1cd487f9206))) (q (q (w 0x30f61b3839e9877 0x26a261fc7010cfd 0x2a620c2110412 0x21723f9c7f50fe6) (w 0x217641b87f59256 0x1f72621cc250b8d 0x1b9c6114c4588e2 0x311e09781749847)) (q (w 0x20d2624c21d0945 0x11641d94835927a 0x1ecc3ee493d8f0e 0xecc3a483aa9897) (w 0xece09689c88757 0x26f2626c3090899 0xda41d84c4f81ea 0x314e263850c98a3)))) (q (q (q (w 0x31562e387550761 0x5da62bc4d70d01 0x22241d84c5981ee 0x2f0c1c4480b9016) (w 0x2f0e39d88899072 0x16ca62dc3670779 0xdf43b64c5d89ae 0x6840744c5f8b3e)) (q (w 0x254442c4c61820e 0x310e3c38c4298c7 0x175a632c3eb0f51 0x2d0c4754c678b36) (w 0x2ea5a1c6170a3e 0x2140c74c698656 0x31b621c8c0498d7 0xe22637c303089d))) (q (q (w 0x13042d94c7196a6 0xaa263ac66718e7 0x166c2d74c7790c2 0x31ee3a9866898f3) (w 0xfa43d44c7d8716 0x1cdc2a1873098ff 0x320e19580bc9903 0x9961cd82651809)) (q (w 0x1a32602c6cf1469 0x31b2642c5c70ea2 0x321e25584a70692 0x1f343b282fd0731) (w 0x2d40654c898602 0x32362c585049917 0x323e0ca81971195 0x3246007800d02c9))))))) (q (q (q (q (q (q (w 0x732649c71f05cd 0xb7404e81b3087e 0x168430c85d2839b 0x5642d185d8992b) (w 0x5645474c978f36 0xe8264dc05f1933 0x1f7a64ec4ad05fa 0x327e3cd84710c42)) (q (w 0x328621e8ae518d9 0xb9a651c12d13a1 0x1f7a217c42f087e 0x25244584ca58c52) (w 0x329e13683989163 0x12b2654c2dd06ee 0x18c1df4cab8456 0x1d443494cad80c2))) (q (q (w 0x32c601f826c995f 0x1ea2659c65f0d39 0xca414d4cb58d7a 0x32de3b58bdf077a) (w 0x10ba65cc34b0955 0x32ee25584ad08da 0xd2c173842f1835 0x196260dccbb06aa)) (q (w 0x1b3c56e4cbd8b02 0x12b41aa8468997f 0x24ac4864cc1894e 0x330e2be8656921b) (w 0x2422662c6230cad 0x1b3c550490998c6 0xc840a7829a98c7 0xefa663c3bb077a)))) (q (q (q (w 0x2412664c2710242 0xc40c449059256 0x101c6374ccb831a 0x12aa637c39d0736) (w 0xd4c2564ccd8642 0x321c23a8aef18da 0x1d941cd4ccf8466 0x11b41aa82e699a3)) (q (w 0x334e25384ad08ce 0x171a66ac2930775 0x119c1734caf995e 0x33660d1841099af) (w 0x336e3ca84710775 0x337611983530195 0x72a66fc4c10cd9 0x1dbc5524ce18346))) (q (q (w 0x339602f829899c7 0x1f32673c329076e 0x1f345724ce98de6 0x33b607583a099d7) (w 0x1a7a5dec3231779 0x10e464e4cef80ae 0xe841bb8bbc993b 0x16ba678c4ad0736)) (q (w 0xd43404cf38226 0x33de3b087dc99eb 0xe7267cc7690731 0x166c6794cfb8ed2) (w 0x33fe19387dc99fb 0x340636285890e6d 0x1752401c8030015 0x18842ea4d038c32))))) (q (q (q (q (w 0x341e1a58c6c9a0b 0x34262368ccd0775 0x31b2685c6ad1595 0x343625684ab08da) (w 0x2772687c113153d 0x32a688ca4f0276 0x1c4414d4d13815e 0x1e543ee83bb0e32)) (q (w 0x2f262408bc89a2b 0xe7268bc2e1089d 0x1c343ee4d1984d2 0x347619683ba9a37) (w 0x1ecc2408d1f8fba 0xca41df4d218f2a 0x1a3a691c3750782 0x1e6466a4d258cba))) (q (q (w 0x349e3cc83c099ab 0xe72694c4f10a15 0x18845894c3b9876 0x3c00681669a57) (w 0x34be1a089749a5b 0xf02698c3210771 0x19743494d339792 0x34ce3ca8d329a6b)) (q (w 0xf0623887950781 0x34de1ba8d211811 0x9b269ccc230fb9 0xe742d78d3b899a) (w 0x34fe5ee866c9a7b 0x35062c486b90a15 0x350e11084690955 0x3516009800d0239)))) (q (q (q (w 0x351e220843105cd 0x352616d82e108a1 0x352e6a383271895 0x12aa6a6c7650fb9) (w 0x16ba698c46d1a62 0x1d74088818f006a 0x212645688489a9f 0x308a6a8c4f11a81)) (q (w 0x354e3f187df0e32 0xe726aac7e915d1 0x1dac37d86f31962 0x44c59785b31616) (w 0x30ec33d87069963 0x2c2c3b58547073a 0x355e0898b2f0b66 0x44c6ab86e11615))) (q (q (w 0x4ec5294cb19962 0x341c6694d5793c2 0xd542564d079a1a 0x1d843414d0d8872) (w 0x11f43ef4d598f96 0x1f326adcc2305ce 0xe6c67887650dc2 0x1f8a678c43d094e)) (q (w 0x29223f0c7e10eb2 0x9b23f1c9d90276 0x320a6aec037060a 0x16c6344c8380b6) (w 0x13d625d84f498d3 0x1982391c6e30e45 0x12f42d34661897e 0x136625c84d88b4f)))))) (q (q (q (q (q (w 0x1c22383c6e10e0d 0x1b8438547098dc2 0x357e3c687a28e17 0x1bc21e0c3c50781) (w 0x8fc14146f18db2 0xa0611f82808507 0x1392271c4b309c5 0x8f412a44e58966)) (q (w 0x1c3e36d870e84ab 0x95a262c4b10989 0x1dcc5c44257847a 0x176e0ae85da9713) (w 0x2f9a085c3db0215 0xf645f64be780ee 0x32d63c58cb497db 0x2d5259dc79d1675))) (q (q (w 0x4ec49e4b558ee6 0x32262238c88927b 0x307261ac7991869 0x1d7465b4c1d85be) (w 0x2cae3df8b2a996f 0x2ca0e6c5250399 0x200400540b3802a 0x1fde3fb800a9003)) (q (w 0x142005c7fd0015 0x209406b4051901a 0x1ff643182d881af 0xb62406c86505b1) (w 0x21bc17d42d990d2 0x2096449840485f7 0x147a202c8950809 0x231c28f4863918a)))) (q (q (q (w 0x147e466851e90cb 0x17ba434c8df0bdd 0x238c2f7486f91c2 0x17be47285ee9127) (w 0x1d5a44ac92f0ead 0x24c43ab48c59266 0x231e4a587b08eaf 0x21123d8c9470f61)) (q (w 0x2544434484592a2 0x35e4a780d690d3 0x21ba17dc94f05f5 0x253c44a486f929e) (w 0x20864958820912b 0x211a41cc8fd1071 0x23f4028484791fa 0x224e47e889280a3))) (q (q (w 0x208a421c8ad1085 0x251444d4823915a 0x205e4a288169137 0x22ea429c94510a5) (w 0x251447448ad928a 0x23364a2891e9177 0x218a3fec9450ff9 0x25244264863928a)) (q (w 0x237e4a48914909b 0x20323fbc9490fed 0x2524432480d9292 0x1ec64a487b090cb) (w 0x22ca427c935109d 0x24d445f48b3926a 0x23864938924917f 0x21da45ac9271169))))) (q (q (q (q (w 0x249c4604877924e 0x2e493800a9183 0x207216cc92705b1 0x23c4414481d91e2) (w 0x22de47888b69053 0x207a400c8f11001 0x229444c481f914a 0x205645288149133)) (q (w 0x6243dc8a510f5 0x12f400c48a5950e 0x12e625c8018897b 0x62471c9ed0031) (w 0x12bc00c48e5950a 0x12ee25d8018895f 0x6225fc4bf0031 0x282400c45238a46))) (q (q (w 0x23c653d801891d3 0x6247eca6f0031 0x2a4c00c491594ae 0x24965458018923f) (w 0x62493ca730031 0x29fc00c492b947e 0x24c64c58018925f 0x62499ca770031)) (q (w 0x25a400c4935944a 0x664d68018928b 0x14ba00bc0170a5d 0x5429740118022) (w 0x14be61a83b8802b 0x352a0e6c00f0399 0x3405949478926 0x25261268c7c8167)))) (q (q (q (w 0x252e00a80110979 0x253e2cf8b010e2e 0x11645878b7b091d 0x9345da838692a3) (w 0x253c312894a92d3 0x167c2ce86e10df2 0x35424a5c5ad1616 0x133c25e494f80ea)) (q (w 0x16b42d9898b8b3e 0x106c20e89c0935b 0xdb41b5888693db 0x28261c283890496) (w 0x162436284cd0a19 0x30ec019826c944b 0x240c4b44a3f873a 0x2a3a4b4c779177e))) (q (q (w 0x2b840088015002e 0x53c0a284b894af 0x53c0a28a8e94df 0x116409d83ae94e7) (w 0x29ee3cc869e94ef 0x1bdc2274a7f851a 0xe841ce867f06ee 0x2a16363826119f6)) (q (w 0x2a1e37a85850e5d 0x2a2e30d86250029 0x1c1c549c3090f9d 0x16cc2a3876316f7) (w 0x9ba5dacb0b0b5a 0x1b045f382c505fa 0x2ebc1c44c35851e 0x9841bc839c98fb)))))))) (q (q (q (q (q (q (q (w 0x35865e48bb29a97 0x358e2c486d30a15 0x1cc26b2c7711531 0x35a635d8d678e22) (w 0x30043ef8331090d 0xda453b4d6b8f66 0x12ec2844d6d949e 0x35be0a2814f14de)) (q (w 0x2b526b8c25f0739 0x2dec3e54d738d4e 0x1dbc3b88ace96f7 0x18942be864e9aeb) (w 0x2cbc2cf84b89aef 0x1dcc5164d798b66 0x151c5bd4d7b8ee2 0x2c443d98d7d8b56))) (q (q (w 0xeec23d8bbc9aff 0x1aec57f82c7058a 0x2bfe14687950e22 0x2c3a4a8c41b12a1) (w 0x31c622c836918e2 0x1a7437b82891845 0x1e443888d690fba 0x1a726c0c6c70cbe)) (q (w 0x11d42554d83851a 0x251e6a389471b0b 0x129c1a4835319ad 0x11b42554cd7895a) (w 0x335c6a383491b0f 0x251e4a384a699af 0x3626191832f0189 0xddc6c5c03b0731)))) (q (q (q (w 0xc8c1738ca99952 0x33c425684a71912 0x33c63ac87ce9913 0x1f443e783011771) (w 0x9d413d88869773 0x36363d987de84eb 0x9b2644c43d1911 0xe641cd803b060e)) (q (w 0x363e3e887cf0eca 0xeec12282710551 0xe6a6c8c375186e 0xb9a654c3771952) (w 0x1fe21a4c3530692 0x3cc0bb4353824a 0x365613c8d249b27 0xaa26cbc1251805))) (q (q (w 0x3a26ccc23f047a 0x6841bc85a302ae 0x1e6c6c840e9820a 0x504005882e820b) (w 0x1e6c1e28d908343 0x366e1b883ae9b23 0x11bc1de4d9d824a 0x1e6c1ba83c502be)) (q (w 0x36863fa893e9b3f 0x5c2619c1f11865 0x3632664c2a91992 0x36326d1c7930c6a) (w 0x2f5c3334da58f26 0x369e25884b714f2 0x118623082d308c9 0x119623884771391))))) (q (q (q (q (w 0x295a6d4c3c5186d 0x1d541d74dab8c56 0x3ac122839e9b5b 0x36c63db87ce9b5f) (w 0x36926d9c0af0971 0x209a6dac63508ee 0x15240504db78016 0x13bc08484b89b73)) (q (w 0x19a412784c49b77 0x33226dec7710cce 0x30dc1cd824501d6 0x33263cd8375078a) (w 0x166c6dfc1170b59 0x370e08c89149b83 0x19746e2c2790d25 0x42408c84ae9b8f))) (q (q (w 0x372e27585049b93 0x20026e6c4e715e5 0x5c48a4dcf81da 0xec26e8c011002a) (w 0x1ec0664dd384ee 0x1c46894097812e 0x375e23b84a89bab 0x269a6ecc3c50779)) (q (w 0x376e1048c411b3e 0x3776033812902e9 0x8f4121866913e9 0xd4e09783529bbf) (w 0x2dca6f0c12b075d 0x4245478b7382ba 0x166c2d585ad099e 0x7fc6ed89a09bc7)))) (q (q (q (w 0xb644504ddb8412 0xa0a6f2c3fb08c6 0x3ac2d64de78cba 0x37ae22984a89bd3) (w 0x37b62cd8dbf1351 0x375604b8dd5151d 0x2d342ed8157151d 0x58464c41579566)) (q (w 0x2d3637d8b708bb7 0x1c3439a4c9995de 0xb3c16a83429bdf 0xb560948c02859f) (w 0x2dc437d8aef1b49 0x37c607581769807 0x19c0ba804b0555 0x2bba6f9c8611076))) (q (q (w 0x120c6d24df58df6 0x37e66cf89e09bef 0x21ca6fdc2151bad 0x37f61a186f111be) (w 0x1bc26ffc2f10a6a 0x14d4700c8631226 0xaaa701c6d905e2 0x13141888e0580d2)) (q (w 0x246c43d88b70686 0x199429d86f1123a 0x1b64700466585e2 0x38066e089d090f7) (w 0x21c2703c2f110f5 0x19c2704c3430ffa 0x218c4674e0b8056 0x12dc6de48638aee)))))) (q (q (q (q (q (w 0x15dc46888b110ca 0x1d4c15083ac919f 0x250c44886670ce2 0x174a706c9391206) (w 0x1bc2707c79709da 0x200c45c4e1185e2 0x12c40158e13898a 0xdd41e2839a9c2b)) (q (w 0x386621e8bd69c2f 0x384446786dd1b79 0x15dc46888b111be 0x1e5c3888c009c37) (w 0x363270eca4f1492 0xa941d84e1f8906 0x388641d889102ea 0x19c4711c02b02ed))) (q (q (w 0x4bc3fb824f00d2 0x1d4c7108e25824a 0x237c7088ddf1b7a 0x386c468851b1162) (w 0x250c41d87710aee 0x23463c089391206 0x2d0c4778877059d 0x1b7433442cf8c2e)) (q (w 0x1db438886609c37 0x1ecc3c98c0106ea 0x299c5328a3b0b36 0x36545304e2794b2) (w 0x1e4c600870d0e22 0x10e46a94e2994ce 0x38ae1e28471094a 0x2b6415287530d25)))) (q (q (q (w 0x136c27681751c42 0x20ec63385d30242 0x166c49b8bdb1286 0x17947158a530f02) (w 0x247a716c793066e 0x2d0a717c16102b2 0x375c4e442d585aa 0x119421d84a3078a)) (q (w 0xc4c18883aa9687 0x38ce18983ac9c63 0x38d611f823d0555 0x1cd271bc21d1bad) (w 0x199c53e86e90e22 0x12c425b8a890d22 0x2f6c49c89030966 0x22dc43c4691926e))) (q (q (w 0x3f243cc343098a 0x379c3364db79b6e 0x18d44e54de78556 0x387670e8a529c73) (w 0x1a4a6cfcd9f16b5 0x37dc4e5404d809a 0x37de70e8d9f14d6 0x38ee18b83111a49)) (q (w 0xdbc3fb812f1c41 0x38f61a18e0910e6 0x1f84574871115b1 0x38a45354e3f9b4a) (w 0x3906482893e9c53 0x1df432e87a10cd2 0x1e4c7154e438ee2 0x298c56d8a4b1c8b))))) (q (q (q (q (w 0xf1465083a09497 0x27a421e8c029c8f 0x300e4fc89ff13f6 0x349470882a11c85) (w 0x38ec30b870f0a26 0x1dc43d0893717b6 0x156c3464e498efa 0x2334725ce490aaa)) (q (w 0x21cc43888df1176 0x24dc5ed8e3b0686 0x1dc43be865d0f42 0x93c261866c9177) (w 0x185c47682cf0ff2 0x39367088e0c859f 0x1d4c16784b10a22 0x36741d583ad025e))) (q (q (w 0x21dc1a183130622 0x185c47588ef11be 0x24e448189431122 0x38847088e24859f) (w 0x3824439836f11be 0x146c43bc83b0686 0x38446de4e258a26 0x93c40188b9123a)) (q (w 0x19a4332866c9c9f 0x4bc3a98e4f0ccb 0xc446ce83ab075a 0x250c43088910626) (w 0x1e043d089391206 0x14747124e518ee2 0xb3c28d85131ca2 0x1e8449c89031286)))) (q (q (q (w 0x3932167c7710f02 0x5dc4018e15123a 0x367441d82a7049e 0x1d4c33289431122) (w 0xc441d583ad025e 0x145428c88770626 0x218448182cf0a1e 0x1e844a189391122)) (q (w 0x1dc445d8df70f02 0x1312167c6091806 0x1a471145199172 0x21dc2898e1290ef) (w 0x185c2878e129177 0x21dc40188f31176 0x1d4c25b8e21024a 0x37cc48186690ce2))) (q (q (w 0x1e844a189391076 0xbac7218df70f02 0x300c3b882cf05e2 0x33c40142cf8c12) (w 0xa9c127817702ea 0x23ce43b84c49177 0x147c45988bb0ce2 0x29aa6cec87b1192)) (q (w 0x391c70e4e239c4e 0x21d41a1830f1c76 0x5d407580cf0ff2 0x914153824f02ee) (w 0x10f421d89c09c4b 0x38741e284a51c4f 0x1c3c0ec869508a6 0x34407680ab09c6))))))) (q (q (q (q (q (q (w 0x1fdc40b88ad119a 0xcdc1a1887310e2 0x10f470b41d99806 0x39367158ae8915b) (w 0x38ec70e879b115a 0x3ac03482a503b2 0x377419b817102ea 0x1a42618de683b3)) (q (w 0x21cc43887f710a6 0xf0470e44c38686 0x48409184c31c76 0x37746ce8e2503b2) (w 0x2184424890317b6 0x250c49c89371076 0x292c60187710f42 0xc1c59541d9866e))) (q (q (w 0x22b41cc803b04da 0xdd41e28e4d087a 0xe043bd877d1c3a 0x2a247228a3c8987) (w 0xe6401d826c9b3b 0xf14726843d115a 0x390c70e879b06ea 0x76417482f105d6)) (q (w 0xa7c71184c31b3a 0xa9c33241d9866e 0x388448181750ea6 0x250c49c883b10c2) (w 0x7643c0812b0f42 0x1794167860d0c26 0x1f9c30486430ee2 0x12c02641d98fda)))) (q (q (q (w 0x23844768e4a859f 0x20ac417882d11be 0x5dc06782cf0282 0x24dc41d8bdb02ea) (w 0x1df432e87a11286 0x199630487711bee 0x1ffc01180ad0181 0x20ae47588ef0fee)) (q (w 0x2094416c4531c7d 0x39241b780c10372 0x245c4918867015a 0x18243fc8db71032) (w 0x17b428e893b067e 0x208c41586170bd6 0x1dc43c087a11286 0x207c48e41b98676))) (q (q (w 0x19c406086f1015a 0x6e4127802b0046 0xcfc41586170a26 0x240c4a188230676) (w 0x1dc43c087a11272 0x2a4470c8666815b 0x38320dcc4b1096e 0x1fe448b8e11105a)) (q (w 0x36540608e150046 0x2b4287855b0aba 0x38a409781250372 0x240c5ed817502ee) (w 0x24e449b883b1046 0x19943c087a11286 0x182460187710702 0x367452a40ad80d6))))) (q (q (q (q (w 0x36dc04782d48a3b 0x75c09180c10046 0x208c6ee817502ee 0x130c3d089431076) (w 0xe04525851d1c46 0x300c3b88337053e 0x8e056806b0c12 0x5d4047c83b1285)) (q (w 0x1e0409581d78f42 0x2b430686130046 0x190c32081d900d6 0x1f9c3f687710bca) (w 0x1e4c31a87de8047 0x272c51d87b30906 0x2d0c6ed40ad94d6 0x1340ba41d983e2))) (q (q (w 0xbac15382a11c4a 0x38ec3258dff0cd2 0x20ec4818bdb11f6 0x250c49c89371282) (w 0x14743be865d0f42 0x1dc42f28c031bee 0x13619b80ad03b2 0x68216ac63516b5)) (q (w 0x5d40bb82cf019e 0x19a42588877054e 0x192c6ff8ddf0cce 0x240c5ed88fb1c76) (w 0x24e449b89411076 0x1df432e87a11286 0x1dc42f2804d05aa 0x13619b80ad03b2)))) (q (q (q (w 0x684127802b0cd9 0x5d40bb82cf019e 0x24dc41d890317b6 0x19743d089431272) (w 0x300c6fb851d0efa 0x138c34641a18ee2 0x20bc47088c10e1e 0xb3c06785730282)) (q (w 0x23ec0ba81770c96 0x24dc4a0883b17b6 0x1df432e87a11286 0x1ac19d81a105aa) (w 0x179405681d9009a 0x2682026c771066e 0x12a423b81419c02 0x2f1462041a19c4e))) (q (q (w 0x8240f881a114d6 0x19a20ecc3370343 0x38c415387531bfe 0x20ec44881751c42) (w 0x130e3888c4a85ab 0x27744ed89d915de 0x156e31a89e08a3b 0x38422aec5330989)) (q (w 0x157433885eb8a6a 0x1fe440189171172 0x145428888d08bdb 0x1a415385ed0c2f) (w 0x1e043d089391206 0x38b455246418ee2 0xeb2321c7e715d2 0x21d41a18313187a)))))) (q (q (q (q (q (w 0xbac150824f0ff2 0x14cc70a4665848a 0xaac1888dff0ce2 0x38a4321843d0cca) (w 0x24dc5ed88611122 0x240c16a8125025e 0x3ac3f687e71272 0x1e844a1883b02ee)) (q (w 0x207e3b885e50f02 0xba43c986350a39 0x19a443b86dd1c7a 0xc4413c8dff0ce2) (w 0x156c21e86650556 0x2184448881f1c72 0x240c16a8125025e 0x3ac3f687e71272))) (q (q (w 0x1e844a1883b02ee 0x185c3b885e50f02 0xb54092812f0c82 0x250c49c890303b2) (w 0x1fb43f387810f42 0x377a28ec5e50ee2 0x1474168c2d11bfe 0x24e448187e70fda)) (q (w 0x1dc42f287810f42 0x1b846fa89dc8a3b 0x185e6d28b7108ee 0x1ae4320c7110e6d) (w 0x207e32e86668ccb 0x38a4321843d0c2d 0x24dc5ed87e70fda 0x17943b887810f42)))) (q (q (q (w 0x219c1ff886e8c2f 0x1d4436e87f90a3e 0x199c12788bb0e96 0x6e470c86711c1a) (w 0x385430b8e390ab6 0x5dc71a812f024a 0xcec2b9857502ea 0x192c28e806b067e)) (q (w 0x218448188fb03b2 0x250c49c89411076 0x179402687810f42 0x1363f387ed0ee2) (w 0x19a20dcc7f9122d 0x1a415385ed096e 0x37740b881770246 0xd0c17585ec83b3))) (q (q (w 0x14763b887f910ea 0x218a2f6c24f1c15 0x1d2c36e853310d2 0xa9c2a986690ce2) (w 0x344091817503b6 0x17b46ee851d01a6 0x14763b88dff03b2 0x2a04288851b119d)) (q (w 0x14466ff851d0a2a 0x24743f988bb1c09 0x199452445159226 0x30241cf451b949e) (w 0xdd47238a6b14ca 0xaac122851b0a3b 0x17ac0ec80eb02d6 0x1a440f081230a2a))))) (q (q (q (q (w 0xc5c18883151c76 0xb44288830f0626 0x23ec6ee864b0ae2 0x2184424890317b6) (w 0x24e449b89411076 0xcdc2f287a11286 0x1fda0ecc1ff0ee2 0xc5e0ba82d18246)) (q (w 0x14ec33682a7049e 0xd0c43988df1c22 0x377447b890305e2 0x21ca288c8ff1076) (w 0x93c1a1817505a2 0x144433482eb054e 0x20ec6ee88f71206 0x10f46d342d191fe))) (q (q (w 0x28ea288ca9114aa 0x3ac28e8a531082 0x19b412282a702ee 0x20ec3748e110a76) (w 0x146e47b890311fe 0x1c445b88df51895 0x29345278a49087a 0x147230bca531476)) (q (w 0x91415386439be2 0x48c28a851b0cd2 0xc4c188831503c2 0x212443082d1061e) (w 0x20ec6ee88f71206 0x38646ef42d191fe 0x144416889ff13d2 0xc5a168c8f71206)))) (q (q (q (w 0x22c42ae43179bba 0xf1421e8c368a37 0x1a465718a630ccb 0x93c1a1851b10e5) (w 0x37fc334866705d6 0x1d2e6ee88ba8a37 0x78409181290ff1 0x93c3a58831108a)) (q (w 0x1fe23a5c917123a 0xaac091812900d2 0x20dc42287f503c2 0x1d2c33688f31062) (w 0x17ac48d8917116e 0x37b452c45358a6a 0x6fc411c3c10e97 0x204c44b80930852))) (q (q (w 0x4a428e87f901d6 0x21140f081210246 0x190c4198831107e 0x914153824f0a66) (w 0xc5429a86690cce 0xb4c16583130622 0xe04288851b061e 0x146e0ff82d10c96)) (q (w 0xc5c18788730685 0xbac153824f0c86 0x154c0554317848a 0xb3422f81e10a67) (w 0x227c40c88750686 0xd0c166845e8c87 0x205c3ff88711142 0x7740ed85530156))))))))) (q (q (q (q (q (q (q (q (w 0x1a432187f901a2 0x3466ee817502e2 0x144e28b85130aed 0x144c0cf853303bd) (w 0xaac22f816b037e 0xa0c16682ef05da 0x21d446988570686 0x200444f8819107a)) (q (w 0x26a2299c1230ff2 0xefc1e28a6b178a 0xaac0bb827101e6 0x344090853300d2) (w 0x3466ee861706ea 0x67c0df85370125 0x225c46984290a26 0x48c3fc8813107a))) (q (q (w 0x7840ef806902d6 0xc4c18883150556 0xc5c06882d30596 0x3466ee86170702) (w 0x2a2452a8b5714f9 0x210c068416b9522 0x241c41d88611092 0x7fc168864b0a36)) (q (w 0x27da068c61702d6 0x27fc4fd89e916ae 0x1d143be861701a2 0x1dc42f281d90ef6) (w 0x1c642408c4a81a3 0x14741e08a6b14ce 0xa0c400885682d7 0x91433682ab10ee)))) (q (q (q (w 0x1d143be861702d6 0x48409180eb0ef6 0x5d40bb85110f42 0x2184481893b1bba) (w 0x23fc47b88f91076 0x2d1c51d419f8ee2 0x2edc5b841d994a6 0xe445358a6714ca)) (q (w 0xdd41e183bf078a 0x14d40ea85ee83bf 0x19a428881d59c06 0x1e843a187450e8e) (w 0x1fd44308903127e 0x77c13882ab10b6 0x484075816b048a 0x1e6c3b8817502ee))) (q (q (w 0x228422f42cb83b2 0x7840ed83ff05b2 0x199c457855c83b7 0x48c09481d50fe6) (w 0xa84127869103b6 0x1ff20eac1d9048a 0x380c48985ef033a 0x75433486d90bd6)) (q (w 0x1e843a187450e8e 0x240c42289410a22 0x20cc41888391076 0x192c05f85730596) (w 0x7fc3b885e5033e 0x34419d833f00d6 0x34623884a4817f 0x27fc4f4843d078a))))) (q (q (q (q (w 0x2fe19b81d9017e 0x5d4325806b05a9 0x250441d890311f6 0x4ac3d089431272) (w 0x1340ff80bf0f02 0x17943f687e70046 0x14f433840238ee2 0xbc46fe404d8a72)) (q (w 0x21dc6cb8e20817f 0x19a433887530dba 0x37cc0268e071bbe 0x1d943e7419d9076) (w 0x24720cfc43d073e 0x75636c8e1110da 0x2a92150c5fd01f9 0x2d1c53142cb9762))) (q (q (w 0x7fc0d042d195c6 0x389c1d041a1866e 0x3ac3a582d3878a 0x11840518e4f01ae) (w 0x10ac04a84050182 0x17a444d8899102a 0x2fc489891d0bfa 0xe0470881d51c0e)) (q (w 0x93c15382eb048a 0x2b204ac90303b2 0x232a060c1d91b3e 0x29820cccb690332) (w 0xb4c5358a670986 0x35c22980eb01da 0x28c727819903ba 0x199c06081db10f2)))) (q (q (q (w 0x1d143a3877d012a 0x25043d087490e86 0x240c422882111f2 0x20c441b88351072) (w 0x1dc42f281751066 0xa9c175824505a2 0x2560ec879b049e 0x1ecc3e783931a6d)) (q (w 0x5ac1e08a6b14ca 0x78206bc1d90f36 0x199a0b5c313062a 0x5ac04a85390a7a) (w 0x1e843a2877d0182 0x20e448188451282 0x4840ba88331062 0x9143b885e501ae))) (q (q (w 0x180c6db4095854e 0x2c41382a10a3e 0x5dc092812f1006 0x1e844a1883b02ea) (w 0x2520ccc5e50f02 0x1dc41c081990c8a 0x25612782a705a2 0xd0c43988b11b79)) (q (w 0x5ac0ed80a7017e 0x1e843a2877d0182 0x20e448188451282 0x4840ba88331062) (w 0xb443b885e501ae 0x1c443f040a78a1e 0x2ba456c855b0543 0xb5671c8e2885a7)))))) (q (q (q (q (q (w 0xb4c3f0870d1b29 0x67c4f0855b08ee 0x5dc09580eb05aa 0x24dc41d8bdb02ea) (w 0x29c3c087a11286 0x91417582a7012a 0xaaa04ac7710bca 0x214c03580a30506)) (q (w 0x5ac48981db017e 0x19a406082f11c22 0x1343d087450efa 0x240c42287f51282) (w 0x20cc41888371072 0x37e2053c2d10ee2 0x296205fc0ad115a 0x3ac16588ad1762))) (q (q (w 0x7642f280a702e2 0x19b443b8e12814f 0x1343d08ddd0e8a 0x33c481893f017e) (w 0x5dc42d87f501d6 0x2fe3b885e50556 0x1e6c05684651bb1 0x17f441140ad86ea)) (q (w 0x147c30188228183 0x2fc03488030182 0x2b46ee812305a2 0x384205fc5e50242) (w 0x19b433488770372 0x240c49f87a10e8a 0x3063b8885b0fea 0x299c4b3858d018d)))) (q (q (q (w 0xaac032806b0782 0x153c2878c830182 0xcdc2f28ddd017e 0x1e6c06b81df04e2) (w 0x484056812303a2 0x245c70840bf83b2 0x1a43a287f90cd2 0x250402682ab0f42)) (q (w 0x20dc41c89030fea 0x48c05f81291066 0x35740ef8271015a 0x1e6c053812101ae) (w 0x1dc42f2829f03b2 0x19b2053c63d012a 0x5c43a983711c2a 0x1346f9883b1c42))) (q (q (w 0x209444c842a815b 0xbc470881d5123a 0x17b407985e90bce 0x13449d8199033a) (w 0xea4188883b02ee 0x2b443082ab074e 0x1e844a189391206 0x2fe2f287710f02)) (q (w 0x245c7088e150ce1 0x4940268df30ff2 0x30641d8177015a 0x3cc70888e70c0d) (w 0x2fc28b80c10bda 0x20ec168838102ee 0x250c49c8903009a 0x1e043b885e50f42))))) (q (q (q (q (w 0x118c1668e3c817f 0x19a43a983ad0626 0x2c28a88a11c22 0x2fc034806b054a) (w 0x13405681250256 0x20ec4308df31206 0x1e844a189391122 0x68404a80a70f02)) (q (w 0x18f416887710bca 0x2d1c4f440238046 0x2d1c52a409593fe 0x8e04a80231522) (w 0x1c4435c858d0e65 0x256574897915b2 0x1ae4053c4ed0d35 0x197416740ad8e22))) (q (q (w 0x163428340bf8efa 0x35e32d86688183 0x8a0b5c77d1a69 0x1b6470d40238fda) (w 0x6761ba8dd88333 0x12e20cfc0cf1b6d 0x2ec452041a1807e 0x8e3f380228373)) (q (w 0xaaa0edc067188d 0x5447841df8052 0x2b3a141c011002e 0x297c152c7e7168e) (w 0xaba011c0230fda 0x3492168c24f00d2 0x12c0cf42d38efa 0x3664156817502ee)))) (q (q (q (w 0x290408b81b88097 0x20e40b8419f934e 0x67442f80eb0242 0x1e6c1e281051c2e) (w 0x4163a5819f1c4e 0x16b42d58dbb0bb1 0x28ec2cd879b1632 0x1e6c0ce42d594b2)) (q (w 0x1bec3da80b28623 0x2dbc3e887cf1256 0x166c21e81190212 0x294c0dc835f0b1a) (w 0x293452789651482 0x31e2188c2d50622 0x245452c8315899e 0xb2c0b08159115a))) (q (q (w 0x370c52c41b98372 0xd0e08c891e862f 0x10f46c843a7954a 0x58418b83a70fea) (w 0x3640b8883703b2 0xc4409081b901d6 0xc462f2806500d6 0x5840ac83170371)) (q (w 0xab20dcca3b05aa 0x332218bc8370fea 0x10164a1883b10c2 0x17943a584710209) (w 0x2cac04a4105833e 0xc1c20287a10efa 0x30dc01d826d05fa 0xc442368ca11c2e))))))) (q (q (q (q (q (q (w 0x179414f838100d6 0x1c443504095878a 0x152426c43118f26 0x13b40e780970a0e) (w 0x89c2c6835f0d72 0x2ec4550896b1536 0x36dc1b883b104f2 0x76c1c0817101d6)) (q (w 0x2bc47e44058876 0x874689442981d2 0xe9c4f0858d06be 0xe9e21e8ae912f2) (w 0x32a215cb471549 0x16341af80970852 0x25e6e08aa112d6 0x16ac06581091b65))) (q (q (w 0xd7c2cd8b190b5a 0x26f44ae89af0b1a 0x1940a08097812e 0x1c403d88fc8853) (w 0x117e6e080e912d6 0x166c2d681090031 0x25744d7807b00e2 0x25e0a0809708be)) (q (w 0x1754319862d0029 0x131c25c84ef02ba 0x2c642d685ab0212 0x5062cd87ed14ca) (w 0xb56090812b05a9 0x1e843f387810371 0xb540b888391282 0x1fb44e585ad01d6)))) (q (q (q (w 0x166c3b885e50282 0x5043f68a588283 0x6e65328dd08283 0xb2e4e081170595) (w 0xb563f38e27165a 0x1014113812b0851 0x1e04032806b12d6 0x3324168819f0096)) (q (w 0xe04448883b10c2 0x26bc21d8a6d13de 0x1f9c3c081048097 0x12a082c5e50f42) (w 0x1794082894305aa 0x247a025c4890ee2 0x762082cb2d175a 0x2563f38489012a))) (q (q (w 0x4ac1d3859b0209 0x250c41d81710242 0x1ac04a87810f42 0x46407585e500ca) (w 0x2563f38bb10212 0x4161ba83c519b5 0x1e84138878103b2 0x20e43fa8941055a)) (q (w 0x3ac04a8177106e 0x1dc42f287e71762 0x10aa04ac1b50912 0x8c02580950fce) (w 0x1f9c53540238282 0x156c5a7404b8fda 0x25c3a5409593c2 0x7fc108820903e2))))) (q (q (q (q (w 0xec2011c023041e 0x1c5c60040978256 0x67e486893e8283 0x111c5a641b58f42) (w 0xb5665482e683b3 0x297a1d3c0170975 0x10a601184058fda 0x8546a983550951)) (q (w 0xa94214442b88ee 0x1ab420240238046 0x8c35682a50046 0xa9638c8c088047) (w 0x101619c833d10d5 0x10a638a82930d39 0x111e01187ed14b5 0x11c471583551aa5))) (q (q (w 0x54493445f8f2a 0x118655780170022 0x130e3f38b471569 0x111a287c46d0949) (w 0x3752011c0230986 0x1d9c34d42138426 0x1ae427687110bba 0x339c3b087e4888f)) (q (w 0x1c4418884470d36 0x34f2223c4ed0f2e 0x2c641bc81091876 0x13bc0b085d88987) (w 0x4242d645118f36 0x145626385048a27 0x18ac0298a570b06 0x1e4c6e685d30bb2)))) (q (q (q (w 0x29a228bc4ef0b36 0x177228dc0230fd6 0xa94596451d8b36 0x2b840ec8bc91896) (w 0xaaa152c79b15d6 0x302416a453384e2 0x14d637c87ca85ab 0x3004315863114ae)) (q (w 0x1ecc0ec82d50e32 0xfd45758ae10f26 0x211c0f042a5854a 0x5a428d82a48a6f) (w 0x8c5738ab3053e 0x146e3c28d94854b 0x34e229ccaef1aa5 0x14f61aa834b15de))) (q (q (w 0xaaa2a4c4770fc1 0x197413c866d10fe 0x10ec08b8e168a9f 0x182422f8a508aa7) (w 0x111e35c84468ae7 0x179e22d845d1c11 0x19a46ca86e91bdd 0x222c4468903121a)) (q (w 0x197415385e70756 0x295a2f3c2790f0a 0x232c38b87b90a62 0x116c22e87e10fbe) (w 0x2a3456f89fd08a6 0xe6424c80cc8bd3 0x1f8439a87650616 0x3654122870d0fb6)))))) (q (q (q (q (q (w 0x22343fa890d0552 0x179c2f483ab0bd7 0x277c095860d0c26 0x1ac4bb858d1c6e) (w 0x122456f89fd00ca 0x1dd41aa843905d2 0x182429c81d915d6 0x9e43c28ae715c2)) (q (w 0xc3404e81568bdb 0x1bf443082ab048a 0x1ee46ca8a571222 0x1f843ef870d0e2e) (w 0x14e41aa843908ee 0x9e43c28ae10f26 0xa7c304844715ae 0x174a04ecab30ae6))) (q (q (w 0x1a4c38684db1602 0x223448681579b2a 0x183430985e90756 0x17b404e89df0256) (w 0x2b843c9853905d2 0x2b5c13c87850cba 0x15cc14f8609088e 0x2b5c3548ab315ce)) (q (w 0x2b9c559829f088e 0x378c551409d8c12 0x274566457393be 0x28fa04ec2a50046) (w 0x132c2c185050062 0x18c42e78c9b14ae 0x117c1e08cdb0c56 0x1a4a2f4c375078a)))) (q (q (q (w 0x19743548d950aae 0x221a2f6c2790f0a 0xeac1b7837108ba 0x17ac2f7c12b012e) (w 0x1ac4bb858d0bce 0x27f4032806900ce 0xba42448a8d15be 0x1e1435483550872)) (q (w 0x764575877504f2 0x4ac5738ae10a72 0xaac1b38dae8bcf 0x20ec430809702da) (w 0x55a2f5c12b1122 0x10e42f385eb1222 0x1aa457087930a72 0x2b5c13c87850cba))) (q (q (w 0x15cc14f8ae7088e 0x1ae43888c8082af 0xaa417886688ae7 0x25c2f787410492) (w 0x242c44888611206 0x224c3ab45e79222 0x1eb42fd819b0eea 0x219457583710b32)) (q (w 0x1cd445e86f90fee 0x1a4c2f6870d09c6 0x2b7c4fe85e71b2a 0x1e1432e8531151a) (w 0x2b5c0cdc6a904f2 0x1ac4bb835f0ae6 0x138e2c1806900ce 0x179e388853d0ae5))))) (q (q (q (q (w 0x66c05484df00a1 0xab41558337049e 0x17b4488890f10c2 0x30c2028c2790256) (w 0xdbc22e870f0492 0x25c1d58d950556 0x20dc57b8bdb0fea 0x9e43c2812b1062)) (q (w 0x66e26385ae8153 0x5b40758aa30b36 0x1aa402880a889bf 0x138c2f38ad709be) (w 0x277c52b812b0b06 0x55c31586350c62 0xa7c3c985e914a2 0x2b345708adf13fa))) (q (q (w 0xa940118ae71566 0x166c7074051813a 0x1ae4276850a813b 0x15ec2c18a568153) (w 0xa962cd8b6e82af 0x3a41af858d1ba9 0x26fc53489df12ee 0x82410881ff041e)) (q (w 0x2acc573805103e2 0x1edc3e640238046 0x3a638a86a080a3 0x302426fc6fb0f99) (w 0x540d044e385ce 0x17ae3b0869c8bd3 0xeb42f7c8911221 0x17f62428d528bf7)))) (q (q (q (w 0x181e0ba8af90755 0x19b2306c7fb10b1 0x8f41218e3510fe 0x185e35b87a28c27) (w 0x5b2319c6351399 0x191644786439072 0x1f3a32dc85d02e9 0xd2c17346718726)) (q (w 0x1b9c3ed469186aa 0x76457746b78dc6 0x1b763b2839c8db3 0x17723a1c6910949) (w 0x23dc325474589b6 0x1d2e1af84ac8e8f 0xe9e27384ef074d 0x24923abc7851b89))) (q (q (w 0x1eb656e8017002a 0x2c623fdc1090975 0x1c428547ff8b36 0x2eec26c8508902b) (w 0x1a6c1968298902f 0x1b9433048198d3e 0x142c01a85028cc3 0x209608485ae9047)) (q (w 0x2dea415cd8b0735 0x1b3c6bf482d96de 0x209425d48358f46 0x1ffc2cd84ef09ee) (w 0x21063f58ae8907b 0x166c41a884594ce 0x20d63c687a30d9e 0x3004429c3310e45)))))))) (q (q (q (q (q (q (q (w 0x318c3d1485d9b4a 0x20d601188350f1a 0x1e3441a83dd0f4d 0x1c5c61048358046) (w 0x21a638c87dc90c7 0x1f72438c6f91621 0xe6a439c719090a 0x2ac2219c1170866)) (q (w 0xe4c2d648758d9e 0x1d643ae88778f9e 0x8a43cc7a30f56 0x20d401188751796) (w 0x21d61ee87aa906b 0x1d0a43fc12b13a5 0x1d742d647439952 0x166c41e85d29127))) (q (q (w 0x225e3758666907b 0x22660958459075d 0xeb244fc2450585 0x22863c2845704fa) (w 0x20041a9827f0761 0x1c3a1a9c86b10ce 0x12041dd48b19242 0x10cc45ec2851177)) (q (w 0xa141dd443386ea 0x13b414683109183 0x18ac2e943118da6 0x234617a8254919f) (w 0xeaa056c7930159 0xd4a470c12b08b2 0xbc05043538f0a 0x195a017c0c90196)))) (q (q (q (w 0x239e31380c98af2 0x325a475c56509e9 0x43c0c748ed89da 0x327457748ef80fe) (w 0x23ce3ca8c4a91e3 0x251a47bc6f30f95 0x361a47cc4710f2a 0x334c2188d470d22)) (q (w 0x245e0a98188922b 0x246e3c887110a79 0x1ce2493c05519dd 0x20241c6493b8dea) (w 0xefc02a818a928f 0x12943948b7092cf 0x28fe62587191a8e 0x18c19686990535))) (q (q (w 0x54c5ef85d89497 0x2cae03a84bc94c7 0x129a5a1c1490319 0x9b25a7cd0d15de) (w 0x63a33cc03f0cf2 0x34ea5abc18900a6 0x33ec3404b5b899e 0x2eb661d826c96d3)) (q (w 0x16742d84bb7873a 0x30c632f867e9807 0x1e9261bc8d50b89 0xcc468e4c3d8d86) (w 0x326e2cd85d8988f 0x8da5adcb5b0b65 0x1b6451f4cc9818e 0x33be02f829a99cf))))) (q (q (q (q (w 0x21ea689c4431659 0xc04252487b85ea 0x2d465a886929a3b 0x363269ac59b0b55) (w 0x311c6114d398f12 0x34ee5e487e10fbe 0x31233ccc3b0cf1 0x13342d540c5806e)) (q (w 0x2d6e5ad839c9a7b 0x321646a8bdb1909 0x1ce26aec3210535 0x8cc66b4d8b8b12) (w 0x7940f381c899af 0x36462bc864e83cf 0x162432b4d958c3e 0x8fc12083ac9b2f))) (q (q (w 0x367e09985c69b3b 0x2ef25c1c3d91705 0x369e25684a7081a 0x1db26d7caf7126d) (w 0x133c2d54db38cbe 0x36ee2d68a6c9b6f 0x6826dec83b02e1 0x37061d0839b06f2)) (q (w 0x12ba6e1c0f502e1 0x36dc2d68dd181b6 0x1f826eaca6d0bea 0x2a2423a8dd98e32) (w 0x1f8419981ec9bb7 0x37460888dd09bbb 0x1e826f1c5f30ca5 0x16ca6f3c8d5126e)))) (q (q (q (w 0x26aa6f6c115099e 0xda43b983890836 0x37242578a23022a 0x199a6f7c0eb01b6) (w 0x2cd26f8c7a11c82 0x2a326f9ca890be6 0x12cc58a4df58fd2 0x13a434d4b15896a)) (q (w 0x37e63c8871d1bef 0x1f6a6fec6ad0cd9 0x29f46ffc7910e22 0x38063d986ab1512) (w 0x29d2701c7ed14a9 0x532702ca550fda 0x187c064414d8b36 0x29e3cb80a69c0f))) (q (q (w 0x38263f48b2d1521 0x38226facdf51521 0x89410d81af0816 0x62404283ee9c13) (w 0x12bc6bc80e1030e 0x1e746e885b3099e 0x375452a8e051c12 0x18943f043ef94da)) (q (w 0x12ba704c7171c0b 0x15f4705c0170022 0x102c21d81b09c1b 0x385e3b58cf29c1f) (w 0x28fa70cc39b1b82 0x2a445448e1b8f26 0x2a4270eca830fce 0x63a710ca750fce)))))) (q (q (q (q (q (w 0x8640d64e2380fe 0x9346fe4e258446 0x37f63b984b70962 0x9aa714c4cd0b5d) (w 0x110c3e84e2b860e 0x38c6042818a9c5b 0x37125b5c79716d5 0x1f3a6e2c4b70966)) (q (w 0x15847054e398886 0x196432985b30a82 0x5a71eca830462 0x6c40d78ddb0c6e) (w 0x344c37c840b1a8e 0x2a445448b11165a 0x2a0c71e8a750fce 0x16147064dd19ba2))) (q (q (w 0x37546e88a6c9c1b 0x2d1c54843ef87de 0x369c1d04dd18fce 0x6bc1a28d429b4f) (w 0x102c21d843918da 0x2a226a1ca831b4e 0x19ec2d84da79716 0x9a425780e70fa2)) (q (w 0x2a4421e8a6d1b92 0x19ee3b88a790ede 0xde425784d70b61 0x372433d839f0ed6) (w 0x2a4453c8a6d087a 0x6c233dc76f0ee2 0x1d941bb83790892 0x38f621e8dd5073e)))) (q (q (q (w 0x6860d085b314d9 0xf6413683070fa1 0x68400780e50736 0x38a453641a1887a) (w 0x38f46d381a09c7f 0x39c71f41a1887a 0x6ba71ec269095e 0xe6c110822b0816)) (q (w 0x29c26a1c3d91a86 0x1e8453e85e316d6 0x240c5ed89391b8a 0x12c4356866d1202) (w 0x29d271fc781096e 0x38fc5038d430fce 0x29e407380e101ca 0x29b43ff8a7081cb))) (q (q (w 0x240c49c87a10bc6 0x97c50386ad0cda 0x38f453c80e5095e 0x1e0425b84b1048a) (w 0x37541f789890cf6 0x3960d08a91147a 0x6bc38c86290fc1 0x102c248843b18da)) (q (w 0x6be541839d073e 0x6cc3488e0f1bf5 0x6bc1bb83790362 0x3943f38a8914ea) (w 0x375454181a11522 0x3946e48a6c81cb 0x68608a8a6c81cb 0x375c253835b07e5))))) (q (q (q (q (w 0x1f9c5448a750442 0x18dc3f041af8f3a 0x1f3c548467b8e2e 0x102c207840d035e) (w 0x36c0d081b1035a 0xfbc6ea80db095e 0x2c243e740e581ca 0x6be5778c4a8343)) (q (w 0x39653680e51359 0x10363d984410f99 0x104c3e7440f8e02 0x375620587ce9a87) (w 0x36ea707c40b1659 0x36da6ddc0e701b6 0x29b45388e3d8b36 0x37bc4d64e3f8bc6))) (q (q (w 0x29c46cf88dd1012 0x12d42598db70b36 0x29b42578e3f0f02 0x295451e83ef1312) (w 0x6c2072cdbb01ca 0xfac5ce43ef9baa 0x36ee63b8906973b 0x20aa439c7b310e5)) (q (w 0x20244834dd587ba 0x367c58181709bdf 0x38fe27385d89607 0x2f2a720c3e30735) (w 0x21f41c44e458d9e 0xda46f04e47925a 0x392e4488b0e9c93 0x2c0a726c6bd17ed)))) (q (q (q (w 0x12d425982090bc2 0x3832581c1330f0e 0x1e1c5fe4e0d9506 0x29c422c813b161e) (w 0x12cc3148621139a 0x185a5fec609096a 0x13b453846178f16 0x39461ee88aa9c9f)) (q (w 0x394e0728bcb1519 0x394c72ac6cf1511 0x195a072c0e5151a 0x1842eb421f843e) (w 0x151c3834e538ba6 0x39662b080149caf 0x1e8a72dc57d1511 0x85c32946bd8d7a))) (q (q (w 0x1d7433a87a29cbb 0x5272fcb0b0b66 0x19642f985610b0a 0x214c3ef4e618ca6) (w 0x398e3c488538fb6 0x39563c48e550f45 0xe22732c4cd0cf9 0xe22733c3690eee)) (q (w 0xf941634e6981d6 0x17dc0d84e6b80e6 0x4342d645f78f6e 0x1432737c59b1cdb) (w 0x2eac0d64e718af6 0x2c4c02b85f31c4a 0x29b42cd814d0bb2 0x380c0a880130f26))))))) (q (q (q (q (q (q (w 0x2eae72a8a8d01ca 0x1f845b887290951 0x8646ed84771a8e 0x1f9c52a8a891522) (w 0x23542e086090fda 0x12d454184b3126e 0x39aa712c5df0f02 0x7b4503805b06b6)) (q (w 0x86435281491c02 0x17cc1f74e0188ee 0x1ecc6898e0107df 0x1f9c52a8a891522) (w 0x4c71287a10fda 0xfba700c5df0f02 0x16b21f7c7b30026 0x102c6d34e258bea))) (q (q (w 0x1dbc54880130362 0x44c712877114f2 0x11226d3c7731446 0x288c6d38e6d0ec6) (w 0x38043b787731522 0x383c0d54da794da 0x38063f38a911a26 0x29c46d387ed14aa)) (q (w 0x2a3407280131756 0x29c25d5ca3d1caa 0xfbc07a8da51606 0x2a4423b8d131356) (w 0x374451187e71c02 0x2eac70189890026 0x28f472a8a8d01ca 0x102c6f981b087df)))) (q (q (q (w 0x17de00985f70f9e 0x2eae1f78a7501ca 0x196432985471cb1 0x16b42d987630f96) (w 0x894536810d1c4a 0x29d45d580e51506 0x2ff43274da787de 0x1ecc2c484491446)) (q (w 0x2fac5034e019512 0x5435286ad0ad2 0x29e42f987710cce 0x16245c58bc10caa) (w 0x8ac25b84b11506 0x2a2422187d10dd2 0x235c4818e0114aa 0x369c4c485e31b3e))) (q (q (w 0x39425a84b31756 0x28f472a8a8d0f02 0x394a5d5c3ef14ea 0x1f3a5f5c7590ec6) (w 0x17dc5f586530386 0xfbc53a8bab14e2 0xfbc53a862101ca 0x194a0e1cbab14e2)) (q (w 0x188c5b945f78462 0x39540e18df496e7 0x2eae1b483888387 0x2fae5418e611511) (w 0x4c6f981ad0442 0xfbc53a81c314aa 0x8ac5f541ad81ca 0x369e3108d9697d7))))) (q (q (q (q (w 0x70c52a8beb0359 0x39607283ef14ea 0x140c2cf80570979 0x133469e8bff0066) (w 0x6b65368589144a 0x16ca0e1c0151c19 0x2fae08983ef899a 0x6b43b38d3d14d9)) (q (w 0x2c4454841ad8d8a 0x19641188a550fd2 0x242c48186670dd2 0x1b4c53e8a071b8a) (w 0x1e0425b84b10d72 0x29c26f9c5890ee2 0x273452a8621127a 0x1964327821b0462))) (q (q (w 0x371413c89111122 0x33dc34e4df58f02 0x1cdc1b083210646 0x8bc3c88711183e) (w 0x29f432c8cf78462 0x12f26faca071bea 0x262c5974e018b3e 0x35e24c5c94f14da)) (q (w 0x44c267818b00c2 0x214286850b14da 0x28f46f98df507be 0x37ce2c481ad14f2) (w 0x281c042898b0a19 0x1a9435386ad14fa 0x6b453c85891be6 0x1624310864e9317)))) (q (q (q (w 0x26242f18a711be7 0x6d46e2498b9316 0x86c4e641b58f02 0x12cc6cf8b151312) (w 0x29c46f38b15896a 0x6d45038d6309de 0x1e046a88a7d0d4e 0x15943274de78ee2)) (q (w 0x30245964e0d89ea 0xd1c52a87e91522 0x19ba707ca8306b6 0x1cdc3748699113e) (w 0x162425b84b11b16 0x358c7078e0d0da6 0x235c48185b51bce 0x1e042c48659162a))) (q (q (w 0x1ab43d0489f8ee2 0x24dc44f8a071bcf 0x1dc43c08b1511aa 0x1e8244fc5890cb2) (w 0xfe41734e0d8f02 0x212c1a883470ffa 0x1c3418d82550e66 0x1a3434986e905ea)) (q (w 0x240c5ed866d0cce 0x1b4c7068939126e 0x29f435381b5140e 0x12cc44f8a710152) (w 0x1454089eb1506 0xe043c084b70962 0x16b2002c5890ee2 0x29b46e482558b3e)))))) (q (q (q (q (w 0xd403b82f5895e 0x6b453c898b000a 0x166c5b5468d947a 0x29b40908a71113f) (w 0x20ec46a81751b3e 0x29f44a189371312 0x1ab40da87a11bea 0x194280868d140e)) (q (w 0x1e0425a84b3000a 0x7c40d68a790ee2 0x28f44c585890cb2 0x26246cf8e4e800b) (w 0x1ae467b88d50a06 0x6d43d08a7d126e 0x12d42598a070d5a 0x6d62c487710f02))) (q (q (w 0x143403b808105e9 0x196400281b50da6 0x6b453c8a3d0b12 0x5470540059316) (w 0x1463798050835b 0x6d62be8a830385 0x6b20e1c7811bcd 0xf7c0c741ad9506)) (q (w 0x38a217ac0850226 0x14544468d8b3e 0x3ac4a58a90800b 0x223c41c81710fd2) (w 0x29544e688990256 0x89411582171312 0x2a245c3878103e2 0x145118a3d06d2)))) (q (q (w 0x1ee42fc498b94da 0x2a062ce89eb8c36 0x36f267bca6d01ca 0x4ec4c488dd01ea) (w 0x29c44e68231162a 0x2ff4310862914aa 0x161432c864f03e2 0x1e0467b8d77035a)) (w 0x26ac51e80051446 0x98b9316 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1013409983864184899),(5,14794586003383372529668),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(17,74961813346609485027024921),(23,515044718053547161499015979150),(37,138551350992993),(38,107598678058756989990314020),(40,1139543212245352635),(71,3088665),(74,76171551115762211568451614),(75,93696104699460626340372505),(78,127008492937429),(83,1071984270166999255),(84,1085494518219407496),(86,132506655146199),(89,38884340957047103400135936313234882695),(95,108203325436006141721239559),(96,8892375587506359509128),(98,53198824209243672341971077),(100,123709957988512),(104,869298094525046960),(107,107602773289988398068310052),(114,12215083075),(116,74357830281905342680260774),(130,106115154485414),(133,869294244422164616),(160,1139545961830006991),(166,118211795476633),(171,1117025213370474616),(181,108203325436006141721624614),(204,13134604256868827963428),(205,117112082899092),(206,9076667383459068944534),(207,3088743),(208,139102516641940),(210,120410617405597),(211,1126021967331434643),(214,119860593524803),(215,9335160517662955020460),(218,8892344073304957091907),(220,981897982156210240),(224,837758051981418645),(225,113643491678314068152082473),(230,61964569477671804581609605),(234,307042075775525141743355133986),(235,2454463750953809558968432324689928),(236,139104395632813),(237,84628054247701536751951879),(239,89464347758918367367462917),(243,8227964015537009361036),(265,614081130122138649675026276472),(271,1013431975908991121),(298,14295400595),(299,10773348923201055662084),(306,579414275845571443036351791237),(314,17614360195764927671581866039235985412),(320,10847144907794660253702),(321,8634103167071704154212),(336,132506655113406),(338,14430150861),(357,9298127404179634749468),(359,108203214755541699262603271),(360,89464348029139843910148101),(361,108203325463028289376133158),(362,626468390451393934366149542056),(364,14794766160564486242338),(378,959366237774938265),(381,126034501461787381667758092),(392,1085494518219202729),(394,118211795386501),(395,10367538570177045381128),(417,76170185763930494244798588),(420,1053948428160475281),(425,28317776302989068642130713059196548773031746617348),(450,1387141674136010772),(455,1116976830227611700),(467,8634058129426028748932),(469,1396149973036613654),(473,6715326459403781218327),(476,855785096552431766),(480,106115154485398),(503,15369674900),(514,122105418783587037975224354),(518,139104060186797),(519,139103590424749),(532,74357830281905344559374511),(533,74357830236848455014408349),(535,1053948428361777309),(537,609137229347996289406256619677),(546,2531609),(547,1085494518689226920),(548,139104999612573),(559,1085489568940482741),(560,981902380337037398),(562,106115690315806),(564,1053948428495978655),(599,80273342496835),(604,108311694327940),(605,109411205955716),(606,116008275722372),(607,124804368744580),(609,7859258832489234628755),(610,178125984538628),(620,1026937276964839556),(623,1139548160852983981),(625,76473782548158315616444590),(626,1468229558850871302),(634,1035945575865442438),(647,7121289990349184696495),(648,118211594346631),(649,117112082702483),(650,959381083598143624),(651,9150670546281929171064),(652,224305472905220),(653,108202919607636520111366185),(654,9076798001594171441302),(655,15053020595190753755202),(657,112709740839044),(663,70730683699002957085638806),(665,10921224649951181832200),(666,139105000104141),(667,129660762420795607546511374),(668,9076883580433055883436),(670,9076883582632884445361),(676,130856783454367),(679,2353017036685331531929664727842824),(681,959372835784401053),(685,1135029716073283614),(686,178126320082948),(697,132506654974128),(723,981902380739747986),(737,12617996333166656798742),(740,12618009843414641926169),(746,122060220711062),(749,9150553435095270719608),(755,9076883580433659961537),(756,70730204155725630730969234),(757,9261373541367982907558),(758,13208332683068297371689),(759,2941239),(763,123709957873817),(765,13245293703768039637030),(766,9076883573832831828127),(771,217896187293743957622208512008),(774,10957897438628055236646),(777,35062686146492526164729864),(779,16712081639),(793,122609975451678),(800,1085495069048963248),(801,15827450544176243048456),(802,11474018942780788867080),(813,10957762314144546209800),(816,15436906723),(818,1139516820879220900),(824,1139548157094830229),(828,576939604692820297115325735060),(829,132505044238495),(838,125908376780947),(840,1085496166010273969),(859,16510705886),(862,16712122599),(876,9335137997463043432629),(878,1130504673687797908),(888,1639378441399271468),(899,1080994217999302828),(900,1135039063399170220),(901,1135037413527748780),(903,201218077605934),(913,1080995317645164718),(929,4888640139334331147173550838161576),(930,9076798001593969721415),(931,125731864331660682236395552),(933,8892199941622528737425),(939,108202698242201285109932073),(982,1080983771162443908),(984,1769982831532654650),(1008,15973728446),(1009,8486322015906839584791),(1017,14351864145614343290884),(1018,3481897),(1019,14499438098204019703812),(1020,14647012050793696116740),(1021,7859209291241918349444),(1022,14352044302795457003554),(1023,118211795656837),(1024,14942159955973048942596),(1025,15089733908562725355524),(1026,9224480046622017282231),(1027,3514653),(1028,3547445),(1029,15237542059880044871702),(1030,14499618255385133416482),(1034,1044949476047986823),(1035,8560316187477793636484),(1036,609136625549358428175966994566),(1037,16711590057),(1038,3318031),(1039,107598678076773038438522948),(1040,3481873),(1041,127557309087877),(1042,959382182505652371),(1044,3318037),(1045,846777897163571333),(1046,9335178533160573640914),(1050,8412530502476195242009),(1052,3514649),(1053,3547417),(1054,9076847545038497554613),(1055,3416349),(1056,138554572021825),(1057,3547421),(1058,138554572800097),(1059,3514655),(1060,3547423),(1062,3219749),(1063,3252517),(1065,9224480054319941140686),(1070,76473634969699929705603278),(1072,3547433),(1073,623994626214584626924840673484),(1074,14499618272979467206722),(1075,14610298719827390726178),(1076,1126035162947633327),(1077,14905446625006743552034),(1078,15089914065743839068194),(1079,126035018123768025208995866),(1080,16980517069),(1081,1139545961829621919),(1082,136904768495797),(1083,9335178518315958476981),(1084,1139547610493395125),(1085,37480722203628425615786021),(1087,7895918079571503816727),(1088,160950945671151468505186172948),(1091,2150098843603384418178676142686212),(1092,10367592619970448998420),(1096,3547447),(1097,16577634452),(1098,126035018231867610875183154),(1099,881451091183166767883663024196),(1100,93696104744499372198453273),(1101,3187007),(1103,127008023158934),(1104,11437445232199360462895),(1106,129202415255684),(1109,16712081592),(1110,1139516820879220884),(1112,215511728767022),(1113,3252549),(1114,3285317),(1115,3318085),(1117,9076626847213796319398),(1118,9076626847213796319401),(1119,3252551),(1120,74355948497810652570968233),(1122,130568490055422470280331314),(1123,1801508028924248122),(1124,14610298737421724516418),(1125,2150158270771006118241827568320546),(1126,3187055),(1127,1108005919286509766),(1128,10773389459995748507652),(1130,3383639),(1133,3514711),(1135,3219821),(1136,11437274089914821238809),(1137,80273342496803),(1138,80273342496875),(1139,123708950970527),(1140,756685010740740136),(1141,1035950524204638342),(1142,127008022913171),(1143,828761847977156741),(1144,70729281750956954652770452),(1145,139104194379959),(1147,139105000104165),(1148,9335106449725059424416),(1149,3514721),(1150,116558031536260),(1153,3416421),(1154,3481957),(1156,2941225),(1158,3481959),(1162,76473450475217251330351264),(1163,7932928714642595979412),(1164,869283249036984350),(1165,1085496168560468145),(1167,1134987379439861884),(1170,131951194325124),(1171,9076843046387410083975),(1173,819735405523927094),(1174,124826092412252981700476978),(1175,1035908187637710950),(1176,684627416702812184),(1177,1008886589873487968),(1178,810728206269186100),(1181,8892375604549595537584),(1182,11437373174605322436639),(1186,657604719426961424),(1187,130870499888153826834022420),(1188,7221300425027028199148616788811796),(1189,1139543211977121940),(1190,3416445),(1191,1085494518890045575),(1192,215421213909605470835264708637),(1203,609122116668419424026480509063),(1204,126034354072493372836585513),(1221,8892344053507841261635),(1238,14295400582),(1255,711649014467035166),(1269,123709756686490),(1270,1134992872366907445),(1284,3434472669205577010996348624683282611283591174),(1298,1085493419378909320),(1311,76473634974205726409867448),(1317,131404995559591),(1323,1117012568181407864),(1329,74356870898065282923020441),(1335,887309742174822532),(1337,9150409303414520447096),(1339,93696104843584061894443039),(1341,8560329705973257527462),(1343,8560329705973257527465),(1344,123709756711066),(1346,5111763976437244051550882002862228),(1347,8892402627798036652237),(1349,1053966022829768839),(1351,1116972980930379896),(1353,139105000071341),(1398,1008923978503233625),(1399,128655814025388),(1400,7121289988699581522068),(1401,118211594543302),(1402,7261870196598804012851693875413014),(1403,3383607),(1404,2547993),(1405,2393542229418190921537392270819348),(1406,7564052382712138514580),(1407,72846414748440585120850056),(1408,15973728467),(1409,29319661160894996498554900),(1410,84931392682915844300881942),(1411,12617996333166656643094),(1412,16846069908),(1413,139104060350612),(1414,11437512784544503603222),(1415,11437373172956055117855),(1416,2072812),(1417,122060220809366),(1419,123709488226454),(1420,117112082702469),(1421,138003004956805),(1422,93091568025196665124397081),(1423,11363568183911840456729),(1424,833250051756654632),(1425,130306355986532),(1426,9297884160865784561694),(1427,8301863582922177691784),(1428,7121271962204766388360),(1429,950343643813716100),(1430,2072764),(1431,117112082702489),(1432,9150310206077084893214),(1433,11400380605617169367072),(1434,16175079646),(1435,2039992),(1436,8892186424225972928654),(1437,1121523860832256040),(1438,16980517093),(1439,105561438584896),(1440,92367299051560),(1441,6789122482486937452679),(1442,7121159369465303056526),(1443,16980123829),(1444,833250051756556328),(1445,16980025517),(1446,139104395690157),(1447,72846414577305998371233952),(1448,103669742931986839857840166),(1449,2548021),(1450,36572293687334791633207316),(1451,828750302635262087),(1452,1139543212379611319),(1453,64382089111547529301131412),(1454,16711614633),(1455,828762948696793238),(1456,108207457569732895869517862),(1457,1044961021927145608),(1458,1062975421309026473),(1459,833201119059836952),(1460,70126147029240945290018964),(1461,127008023134358),(1462,833231906056503320),(1463,14295908557),(1464,16980476092),(1465,123709487833223),(1466,123709487759495),(1467,8412724170455587283040),(1468,1085495068646228104),(1469,1139548160786202828),(1470,1112492474403037332),(1471,8633945523490613739689),(1472,14295867540),(1473,8892199941622327484576),(1474,869298094524981415),(1475,16175079584),(1476,11363739315200122454036),(1477,139104396026044),(1478,7859141737247776358536),(1479,131951664209972),(1480,1139543212916482237),(1481,76473782548159418215178416),(1482,16711868600),(1483,74355727132375419045724295),(1484,16711614647),(1485,959370087072440467),(1486,136905707823257),(1487,8892199942722308997289),(1488,118210855846020),(1489,6936804533563641110676),(1490,1085497268139065519),(1491,139104999710901),(1492,869295894964723865),(1493,11363716799950899027988),(1494,564556275180358766082617671812),(1495,3088693),(1496,14430150804),(1497,855785096552530070),(1498,1139542662422634644),(1499,68915560935102388437680260),(1500,1139539361203101870),(1501,127557107761288),(1502,1053947328648847525),(1503,3416373),(1504,139104395829436),(1505,10367606130769331109908),(1506,16980025501),(1507,7010591510958125162646),(1508,128655679742124),(1509,2040040),(1510,16712007864),(1511,6641553030194527731764),(1512,7895931627206777421888),(1513,72846340790327503502999688),(1514,725165861937872960),(1515,16980082797),(1516,123709957595289),(1517,3383655),(1518,2941285),(1519,950360688727212182),(1520,1139532766213980314),(1521,9335137999664684245168),(1522,123709018071193),(1523,1040432680804884615),(1524,8892402627796627202245),(1525,125908377051289),(1526,8560158544446727987336),(1527,9335137996364538290345),(1528,703187724824897537175839735820),(1529,103367622126017478889357334),(1530,8892199939422498898056),(1531,16712007911),(1532,1121512867863363608),(1533,2531625),(1534,8302039172724203905077),(1535,1044961022799683748),(1536,139104731644126),(1537,120410819035284),(1538,136904835498036),(1539,623994323983129723818510745796),(1540,1139539361270243502),(1541,11363716799950899028004),(1542,828762948898160788),(1543,9335097462319832735940),(1544,11437512784544503603238),(1545,1139539361270186141),(1546,2810167),(1547,89464348029142593159110694),(1548,1053942930132549804),(1549,72846414577303799280697501),(1550,72846562326915467196104877),(1551,1085498367650955437),(1552,623994626362167588914137268428),(1553,16845750444),(1554,12654997889560707645462),(1555,846763051944345621),(1556,8633945522391034880157),(1557,869298093920936096),(1558,623994626362167588914137006252),(1559,84628054184646193696653329),(1560,1062977070912282788),(1561,10330901843836389236756),(1562,571997213710776280842255786116),(1563,124825944730198607066185750),(1564,8634116660276118233255),(1565,828761849185280148),(1566,1121531563320582328),(1567,9335097462319832473764),(1568,864776896871931929),(1569,217903744076384856869003640854),(1570,1126035162746331319),(1571,9076874545743393079471),(1572,58337681405931764137058449),(1573,139104731644094),(1574,8744621485983115149468),(1575,1080949676032860181),(1576,11437512780696078565398),(1577,1044952225498636424),(1578,6937351642939786918200585111257110),(1579,8560320698775009263749),(1580,84628054238689389224984581),(1581,9076653869361651695667),(1582,125908376780933),(1583,9224480046622218576019),(1584,64383048328718116948459667),(1585,16712016084),(1586,1121531562716111001),(1587,1108007568553975958),(1588,113260906021007),(1589,828755250907390100),(1590,1053948428361834670),(1591,623979815286658158755778363540),(1592,287228385649131817761157406740),(1593,14295400517),(1594,881477688731843957487139856482),(1595,15975348768584749072420),(1596,118211795779732),(1597,107598678076773038303895588),(1598,13909367482122682908692),(1599,1121531562716307609),(1600,1085498367650930864),(1601,113260906135695),(1602,8376927353406708660923870835425302),(1603,70729281746453355025399953),(1604,626468390451434468412533047456),(1605,62870636662092569238446216),(1606,1013418780964036744),(1607,17613853160286055090968586459025743899),(1608,963857191877664901),(1609,1076488969305669804),(1610,1108009218089869510),(1611,118210789040275),(1612,9335137997463043432636),(1613,1108003720128938134),(1614,7121271974300736553108),(1615,1126023616330735799),(1616,869298644079460476),(1617,954849988259815447),(1618,1126035161873891487),(1619,564557484216872361450959863940),(1620,8412562077158187901096),(1621,8301904131263823216797),(1622,9076694401758298259591),(1623,59489889687644719326815724927050891286),(1624,9335011869184880869529),(1625,9076870068535266418854),(1626,16711999672),(1627,69521019982603231002017926),(1628,8892199942722040488096),(1629,70729281719431207169818781),(1630,15101173920),(1631,16712032489),(1632,72846414577305998371061919),(1633,1085491220154278048),(1634,1013428127618302111),(1635,4990042272347147856988088550359193),(1636,37222603058978762911321896711393214600),(1637,828750302635278469),(1638,7121298997547902492832),(1639,8634089642527450112145),(1640,1130506872912519316),(1641,72846414577305998371250336),(1642,8523251547150365376687),(1643,76473192180267822750294161),(1644,75564874335441879278280861),(1645,869295895434641574),(1646,68009752068147399820951688),(1647,107601666485341776270606372),(1648,6936818032816711508116),(1649,138552693170293),(1650,819750800968704151),(1651,76473634974205726409818293),(1652,1139548160853319868),(1653,1126029664986824828),(1654,846777897163456533),(1655,1035923583082487959),(1656,16980566204),(1657,959382182505652377),(1658,8560320698771720708229),(1660,1022420481855627428),(1661,1022418282630906004),(1662,968391031027835033),(1663,1126035159524974767),(1664,1085498367449768112),(1665,1013430327111630998),(1666,123709488152726),(1667,72846414577303799280869536),(1668,74356059178275094828277920),(1669,1080989263015518249),(1670,8892199939423304261792),(1671,129204764221589),(1672,1080963976730959895),(1673,16980123805),(1674,619042864433913429815664640134),(1675,9298023808193663434908),(1676,8449437547608159715461),(1677,137455463809135),(1678,8744625990132632584365),(1679,75566940379783685071061167),(1680,1139511873076871343),(1681,9076626847213997645974),(1682,108203214782563847118823462),(1683,8523251547150365401238),(1684,1044962121102721159),(1685,123709488251030),(1686,963870386419851397),(1687,1080943079768596521),(1688,7121271975400382398614),(1689,8633904989444968382614),(1690,14430150852),(1691,9335106447526036168885),(1692,139104932839614),(1693,74357571982426474942972076),(1694,15369674962),(1695,108505372423467962206814244),(1696,1085494518890414216),(1697,16980590653),(1698,954848893111279751),(1699,1139539361538744494),(1700,1135011022027219100),(1701,8449437547607555735699),(1702,135255903682739),(1703,9113650940298956841093),(1704,1085494518889906311),(1705,1108018014384013484),(1706,138554572218433),(1707,9297978755151536250903),(1708,1139540463466348708),(1709,9076852048635373125791),(1710,1035925232349929606),(1711,16712007895),(1712,8633904989444767056022),(1713,1085491218543353992),(1714,125358553636981),(1715,1085497268139516080),(1716,1085497268071956649),(1717,76473634888614243275817118),(1718,767595366621258963607364214815),(1719,8560113493055814828164),(1720,6789217068525546537093),(1721,1080990362527146085),(1722,138553766912117),(1723,16175079631),(1724,7859128211055395782788),(1725,125356406153333),(1726,76473782543656368075350226),(1727,1139542662422634706),(1728,8892371100948759969961),(1729,74357719601440902302064809),(1730,869295894964854944),(1731,7121271975400449630368),(1732,7047444454062500708488),(1733,1085497268139466928),(1734,139104731513022),(1735,9335079425378516115624),(1736,15101313231),(1737,84628054144112147782762501),(1738,15101255887),(1739,132506252460192),(1740,1333122667527872547),(1741,11437512784544503349267),(1742,1396180759832092707),(1743,846786653429897554816791928857),(1744,3088681),(1745,139102650876063),(1746,139103120842942),(1747,132506252402848),(1748,869298094457921700),(1749,9150589481488167305336),(1750,11437512796089845473302),(1751,3088695),(1752,16980082875),(1753,9224480049372071608498),(1754,139102650900639),(1755,14295908485),(1756,887303695062114436),(1757,13171443669380897226788),(1759,117112082702493),(1760,7268863942938726662278),(1761,84628054238689389493559318),(1762,108203214755541697182490665),(1763,886400735277397602011667947561),(1765,936862535100989575),(1766,14430126287),(1767,1002751380351690879196421210116),(1768,869294242005786691),(1769,93696104699460626541625351),(1770,9187347846801680384133),(1771,869298093987987615),(1772,132506050871471),(1773,122058744127555),(1774,8191210148874247463062),(1775,13135108664975164244003),(1776,93696104730988573316341785),(1777,123709756276891),(1778,262462633466178950501803245598),(1780,14295908373),(1781,869298093987987519),(1782,14295474309),(1783,2924853),(1784,2454463750953957205016554089676868),(1785,16175079639),(1787,9076870068535266394319),(1788,127558852821199),(1789,869298093987979421),(1790,13134626771565946511401),(1791,137455128600798),(1792,117112149426308),(1793,105561237233731),(1794,130856984895678),(1795,123709488226464),(1796,132506252337342),(1798,13872496542763149099063),(1800,1639378441399271473),(1801,22972136520616394549673988),(1802,2804215866271247515654),(1803,959374484917608601),(1804,64382236699012565851865222),(1805,76473450475229346562293944),(1806,64986884103283862418497603),(1807,1139545960554619039),(1808,138553498476611),(1809,828750302635262085),(1811,869298644079050780),(1812,125908377288852),(1813,1067452079008948356),(1814,139104060186781),(1815,9298127387684947132540),(1816,828755250437603476),(1817,93696104699460627078701094),(1818,1333122667058061320),(1819,869298093987979409),(1820,139104999710877),(1821,108203214755541699464142895),(1822,14430150789),(1823,1108003719927685270),(1824,9187325324955051303060),(1825,36573991008493446672089124),(1826,2040049),(1827,2474746160557239841457292339200020),(1828,93696104730988573517668377),(1829,15975272215088604815391),(1830,2040039),(1832,136905372475573),(1833,1108007568553951367),(1834,2039875),(1835,1080994217999245484),(1837,123709085573187),(1838,123709957595293),(1839,9335174023512625668244),(1841,9224493565118823252174),(1842,1062977070778040533),(1843,11363757332347545362452),(1844,11363865449525263376434),(1845,70124818773587398310961287),(1846,117112082505881),(1847,118211795460249),(1848,1085495067438252168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728368,get4 s2728368 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728368 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27362b085630fc1 0x12ea4c5c98b1511 0x13a42814b159ca6 0x189472d864e99ef) (w 0x6b41188cbc9b7b 0x26245fe861b14aa 0x262c6de8a230bc6 0x6b2002ca3d000a)) (q (w 0x145388619054a 0x1d8c3e540059b7a 0x150c5fec5ab1317 0x2a040da45418a82) (w 0x143278a890b0a 0x2a32002ca6d01ca 0x2cda002c0051caa 0x1e146e240e587ba))) (q (q (w 0x87e314821e836b 0x12ba6dec3090e11 0x10741c344af8206 0x37262d18b6a9b8b) (w 0x357a257c111095d 0x15ec39b4d5f8d9e 0x4ac3198dda9bcf 0x2214538883902e2)) (q (w 0x3d410483891606 0x288c4d583690ee6 0x104c21e8d470886 0x28f45418a91165a) (w 0x2a340028a750bca 0x29d43f38a551caa 0x1fb472a8a8d000a 0x3954546800514ea)))) (q (q (q (w 0x26ae38d87308c67 0x3732581c9cd0e69 0x147104df58b36 0x2cb4705ce55151a) (w 0x12c435386669c1f 0x1bcc53c4e21896e 0x29f437489031c42 0x17043c88b1111ae)) (q (w 0x11d438c86090fba 0x1dcc7078d471bb6 0x2a246e887b31446 0x12cc2ef87ed14aa) (w 0x1453a84b51506 0x28f472a8a8d0f02 0xf9470144b59c16 0x214054872d0592))) (q (q (w 0x29f412286a51512 0x38843378667140e 0x12dc25889031bfa 0x18cc4c4800514ea) (w 0x2a343b884b514e2 0x295225bc6e91caa 0x29d454187ed035e 0x39545468e0b000a)) (q (w 0x1c4425a8a710f2e 0x38720d7ce0b0df6 0x281c52a83e515de 0x29f435381b50fda) (w 0x242c54486fb035e 0x1453a8a83096e 0x29c470586331312 0x39545468a3d096a))))) (q (q (q (q (w 0x1ecc3c98868835f 0x29546a3844115de 0x29d454187ed0fa2 0x382c72a8a8d000a) (w 0x382a002c4b514e2 0x2ec20d7c1af1622 0x288c53681b58226 0x18cc4c48a79035e)) (q (w 0x120d7c4b514e2 0x6bc7058a890de6 0x6be2668d34800b 0x19f225ac5a10bad) (w 0x38ac33e44b78ece 0x14322e0c7670d02 0xa3416246338b12 0xd6c1bd8cc68cdf))) (q (q (w 0x11c4255891b0d22 0x1cb60028a830f2a 0x632346c1030d19 0x28f60a78a0780ea) (w 0x1e824b3c14f12cd 0x1e6c1e14a719272 0xf3c3968a8894f3 0x28fa396c0050462)) (q (w 0x295453ec4710f2a 0x2a0c3f387ed1522 0x2a326e8ca89000a 0x37465448dd11156) (w 0xf5c52a87ed1519 0x37460028dd1079e 0x2e626edc4710771 0x380e0028dfd87ae)))) (q (q (q (w 0x29d43f4872d14a9 0x1cb67018a8d1ba2 0x6b2701c5ab14d9 0x2c442ce8d770df2) (w 0x29d45448e0314da 0x6b63968a911ba2 0x62a6e8c1130739 0x298a01ac035007a)) (q (w 0x298e3cd805500ae 0x1bec5458bc91aa5 0x252c3e584af0a8e 0x29d454487950f66) (w 0x6b40028a830fda 0x2dc2257c72d1522 0xcb46a382e71a3a 0x312c1de83b906f6))) (q (q (w 0x29541e7879508e2 0x2a440028a83095e 0x37f454644af8e5a 0x29ba257c005095e) (w 0x6b400284af099e 0x12be4818a70835b 0x5020d6c1ad14d9 0xc1413541418c4a)) (q (w 0x1e5424183c2860b 0xf1c1308c0c8e5b 0x1b0404082c494ab 0x208c2a384d894e3) (w 0x15f44314a838a06 0xd2c6a348638a42 0x30363798ce90e62 0x23f268ecb070761)))))) (q (q (q (q (q (w 0x2a7c00a8011002e 0x26e04d81c89c07 0x9840e4c3770731 0x2dfe1a28b7e9c17) (w 0x383e1448347058d 0x13d270ec7990775 0x140c286856700ae 0x38ae3c8869a9c4b)) (q (w 0x1a82727c7991009 0x395638886a18f22 0xb1272cc03f04d5 0x30241cb82c90642) (w 0x29fe32f8a7e872f 0x1cee3a0873b075d 0x4400a80171261 0x1d7465249319332))) (q (q (w 0x160400a4ca58ec6 0x2f244794e5b8af2 0x39863b987a091e7 0x1e1c739cb07075d) (w 0x39d646a8af70266 0x1f2c184840705cd 0x313c51a4e778f9e 0x313e56e8c091826)) (q (w 0x1eb656e80110f59 0x233a73cc1f31b85 0x1a0a467c7930b42 0x1ad453f47038e06) (w 0x39ee3b38b6e94ff 0x213c09e8dd304ad 0x213e43588671002 0x39f6199856d0e45)))) (q (q (q (w 0x27da73fc55109c9 0x279c3bd87850d7a 0x1dee36789fa8d7b 0x371611e82411b89) (w 0x3712740c26113e9 0x23c3d04dc58eee 0x1dec3d44e8382e2 0x170a742c3cb0f1e)) (q (w 0x3644714e8789b6 0x4244f74e898736 0x27ba746c8e31d17 0x4644f74e8f8226) (w 0x11b44604e9191c6 0x3a4e03a88e29183 0x35c274ac6c513f5 0x5845cb4d718232))) (q (q (w 0x42461d8d32972f 0x27e45cb88e302b2 0x2e5e1e3879506ea 0x30ec15a8bc90775) (w 0x1e541ba89f9073a 0x7dc74142b5878e 0x4840ad89e91386 0x178c14583bf19b6)) (q (w 0x44c084897f11c6 0x27c43bf82b501d6 0xf1c21989a3172e 0x1dbc352837513f2) (w 0xad63ca8e8513fa 0x336c219c7e913d1 0x17c1e08432972f 0x3a144fe8375172e))))) (q (q (q (q (w 0x30ec74a826c972f 0x2e5c4718109073a 0x10ca15ac2b506ea 0x27f415a8b97878a) (w 0x27f215ac9ef1d0a 0x9925cbce85172e 0x30ec5e487951a3e 0x10cc4fc83750232)) (q (w 0x2e5c74289fd1636 0x27ca132c2b513de 0x20ac74442b58fce 0x76467482d49637) (w 0xdd44fc8d371a42 0x1fb44f442d58f66 0x32c665889ee972f 0x2d2c588872511e5))) (q (q (w 0x9944ff89f913f6 0x2d2e3748dde84cb 0x238a68fcd7113dd 0x5da6efc101021e) (w 0x347c471408f811e 0xefc1458e8b1a3f 0xb12744c3c706ea 0x2f22745c25f0062)) (q (w 0x238c02982c504b2 0x9944fc83b71d16 0x27fa745c0d9078e 0x17c68f4e958fd2) (w 0x3a2406c8e8b0776 0x347e3ca83c706ea 0x27f44fc8c091d29 0x3840b24e899d0a)))) (q (q (q (w 0x3a241cd4e8b8516 0x22f468f83c706ea 0x22f61e383750f2a 0xdd44fc8c6d0735) (w 0x22f44f48d1f078e 0x347c1428cda9a3f 0xdd41e388bd13d2 0x347e30485c4917b)) (q (w 0x25fc0a789ad13dd 0x238a744c7951a46 0x27bc0b081590ffe 0x3a144fe85e313e2) (w 0x3a6669089fe9d2f 0x16243994e9b8fd2 0x27dc72186e913f6 0x11b41dd82930642))) (q (q (w 0x99411e8e9b13d2 0x27d43568e97188e 0x238c68c883513e6 0x348c4f8816102b2) (w 0x22f44f183750f2a 0x1cce7448e8513fa 0x3a62659c2931965 0x3a144fe83750ede)) (q (w 0x32c0e3844e9d33 0x27ec2c682d5018e 0x366419b82e105b6 0xaac035896100ca) (w 0x3a643d0894310c2 0x1dfc3ca8d231d2e 0x8fc74289fd0e66 0x22f44f18e89047a))))))) (q (q (q (q (q (q (w 0xad20e3c3750736 0x22b44ff89f9199e 0xaac0358961038e 0x1e8411e894310c2) (w 0x3a5c45e89e31d32 0x8fc3ca8d231d12 0x3a144fe87330efe 0x1e541ba88bb0656)) (q (w 0x27dc65989f4838f 0x311c0e386ab0d5a 0x3a144fe83750f2a 0x71e45e89e304ca) (w 0x12041dd82911d21 0x71c69180d906ea 0x1c6447941c78f2a 0x27e44fd87e913fe))) (q (q (w 0x27a416d8e8513fa 0xb9a0e3c1c7078a 0x1bcc028867f04ce 0x71c13289f91812) (w 0x1ab44fa865f13f6 0x3a144fe86ab13ee 0x340216ac8bd13c6 0x1cce4f9891b0e22)) (q (w 0x27fc3f487e713d2 0x27dc4fd89f905aa 0x278c35689f50d56 0xb5674289fd117a) (w 0x27d245dc6f313e9 0x22ec4ff4c478cda 0x2b245dc76f0ee2 0x18641d340ad8cbe)))) (q (q (q (w 0x13b40b589f6999f 0x34fc691c23f09b6 0x8f4286850b0982 0x2e3269fc7710486) (w 0x25fc4f783c902a6 0x34fc2c589f30bca 0xb541328e8513fa 0x348c4848e34971b)) (q (w 0x1c403d88e3192e 0x3a144fe8b8d00ca 0x2e3616a88bd13c6 0x1ffc2cd8511010d) (w 0xa6a691c8bd13de 0x1d41df88e311da 0x348c1e4815300fe 0x1e6c0e388bd06ea))) (q (q (w 0x43c656881691db 0x54c0c58ddf0226 0x1e6c13283750792 0x319c6678508821f) (w 0x27bc26085810ffe 0x3a5c035861313e6 0x34fc087897f0bca 0x1dc45c6896111da)) (q (w 0x3a144fe89f913ea 0xb5445e89e304ca 0x6bc4f7410f8f36 0x2d6a087c10f04cb) (w 0xf2408988ed9876 0x27c42f1897f13de 0x3a144fe8375021e 0x3a544f4410f917a))))) (q (q (q (q (w 0x27f44fc8c6d1812 0xe6a0e3c1c71d0a 0x71c1ba83c91d1e 0x333e0e38b2c971b) (w 0x21844b0806b0555 0x27ec4a18cd30466 0x1f9c3d089e913e6 0x333c4ff876f0fd2)) (q (w 0xb5411e89f9047e 0x25fc3bf81c7021e 0x27f445e89e3171a 0x44471410f9d0a) (w 0x27fa16aca8b002e 0x3a144fe87e9165a 0x188422f41c7838e 0x27f43f389f313f6))) (q (q (w 0xf1408789f11d0a 0x632087c1c713d2 0x333c4ff41c794c6 0x18846c6410f821e) (w 0x367422988bd8f26 0x6d44f74a638f02 0x2234486868e971b 0x334e3bd87aa999f)) (q (w 0x270a691c76b0739 0x2c9e090813b164e 0x1e84742cdaf0761 0x32c2744c241047e) (w 0x622748c9fb0da6 0x270c039821b1bbe 0x279c090813b164e 0x19ac740421b821e)))) (q (q (q (w 0x1dac26086e91ba2 0x44c2d685b31616 0xec4445890313de 0x90c11e8241047e) (w 0x86c08789e70f0e 0x86e5c689f11962 0x14346048ddf1b81 0x16240428e0f129e)) (q (w 0x27e435389f713f6 0x86c7488cd313fa 0x33e404283968cd7 0x27e4379867f19f6) (w 0x19ac4fa89fb04c2 0x30246e043979d22 0x1cbc6ef867d0e2a 0x162432f894f0de6))) (q (q (w 0x1ab44fb89f513f6 0x86c1cb89e30d56 0x334c4fe89f91d22 0xe5e3148bd88437) (w 0x216457b893d1386 0x5c471466b847e 0x1962585c011002a 0x2584593c22f0b1e)) (q (w 0x19ac6cc89fb0682 0x1c5402882e68cd7 0x19fc397839104ce 0x27d42c4865f0de6) (w 0x1aac35689fb13ee 0x278c4f4866b0d4a 0xf8c1ef83db13fa 0x27e45c689f10436)))))) (q (q (q (q (q (w 0x27c210dc10f13ce 0x8fc53183b10266 0x3542335c7810482 0x27dc4fd88e300ee) (w 0x1ab4353810913c6 0x166c3ff89f50b5a 0x164c2d64a63835e 0x5c45c6c5c501d6)) (q (w 0x196432781f10c12 0x2f642c489fa97b3 0x298c4f885e30266 0x223c46d88390f02) (w 0x279c10d897f0cd6 0x2c42531c9ef021e 0x2f663d089fb1176 0x27d42d5877119bd))) (q (q (w 0x178c4f881af0b36 0x24dc4f78a6317b2 0x19ac4458af71206 0x25fc3c08243047a) (w 0x86e08789e70436 0x27f4335c87913dd 0x1dec4fe48798436 0xec210dc8790436)) (q (w 0x1dec33548798266 0x298e10c84a68cd7 0x278a5ecc59b1c51 0x10f41ec8ce9106a) (w 0x27cc3f689e913f6 0x32c633589fd0436 0x36744e184531b45 0x368e120823f012e)))) (q (q (q (w 0x32c64bf87b31961 0x278c45d81c313e9 0x10f41ec8b7119d2 0x1ecc3f689e913f6) (w 0x24dc10d89f30bca 0x32c409983b115ee 0x19ac4fe878112fe 0x90411f810f13ce)) (q (w 0x32c639f85c49177 0x1c446e0c7911895 0x22ec1ed8b969bbf 0x19ac4fe821b13e6) (w 0x33a41ad87429177 0x22ec4fc843d094a 0x2e5c3d989f90db2 0x19ac4fe821b13e6))) (q (q (w 0x5440a388e28437 0x19ae4f7889f0ffe 0x3a2210dc21b13f5 0x1aac4fb47438266) (w 0x22ee1f18b948fff 0x1e8a35ec10f0d79 0x3a063c68b978ef6 0x1c34748c6090fc1)) (q (w 0x86c3f589fe9d2f 0x1d8c2eb4e9993e6 0x2ffc1ca8e289d37 0x2de274ec6a913ea) (w 0x1a4c71a84db00ca 0x1e2c4fb89fb1d3a 0x27bc3d1875b0eba 0x1fd41f089e30486))))) (q (q (q (q (w 0x4cc1d8888d121a 0x3a044f883e312fe 0x43c4f386bd19a6 0x1af63bd8241047e) (w 0x21e25bcc3e30f4d 0x3a62669c241047e 0x39444f446bd8d7a 0x27da35ec9fb0d7a)) (q (w 0x394638687110d2e 0x1af44fe821b1d29 0x1d8c3a286969d03 0x8fc3f087df0e1a) (w 0xb9a34bc7930486 0xb041448c6d1c16 0xf644fc835b0dee 0x98433f8e8113d2))) (q (q (w 0x3a274ac6b50cbe 0x227c4f740e98512 0x1a6c3b48b1b1d33 0x2f9c0748c6d0e22) (w 0x13b43cb89f906b6 0x1b0474089e907b2 0x17c74c40e993f6 0x43c3cb869f1032)) (q (w 0x27ec35c80e909da 0x130403286129637 0x27cc2c485031a82 0x197c4fa80230d5a) (w 0x278c4fd86b91636 0x19ac4bf84ed01d2 0x1af44fe876f0b6a 0x1d0a011c21b13fe)))) (q (q (q (w 0x43c4f387810bc6 0x27fc35e89fd0ede 0x44c63540e98436 0x162461046138462) (w 0x1f9c4f987110ae6 0x27f410d89ff13f2 0x3a044f4835b0d7a 0x6222b9ce950d76)) (q (w 0x25fc10c83db1d1e 0x48409d81331386 0x8fc4a188910762 0x1af44fe87810482) (w 0x3a044f4810f13ce 0x27d2335c02313e2 0x27e40e187e70e66 0x27f43b7810f13ce))) (q (q (w 0x27a410d89ff0d7a 0x19ac2b989e31d02 0x130e2cf84c28cd7 0xf6c11888ef11c6) (w 0x27cc4f7897f129e 0x15cc33585df0bc6 0x3a044f486bd13fa 0x8e4fd802313e2)) (q (w 0x382a2b9c7111859 0x5da335c3d9085a 0x33d44714743840a 0xb2402a8d4b19f6) (w 0x2dfc4fd86c70582 0x27a41ec89f90cd6 0x3a324a7c2611d02 0xb0402a894f0062)))))))) (q (q (q (q (q (q (q (w 0x2dfc4fd86c70592 0x27e41ec82610cd6 0x27c24a7ce8113d2 0x1aac132c0e904ca) (w 0x8c4fb894f13c6 0x27ba58dc6bd13fa 0x3a4a67ace8f17b2 0x44c118818f11de)) (q (w 0x177c4f789f30986 0x1af44fe8cf513e2 0x33d64a78e8113d2 0x218471a80650315) (w 0x27f401189f70d56 0x4844a18e8f0d7a 0x1e0467a8e890f42 0x279c10d89ff0ede))) (q (q (w 0x253c4f186ab021e 0x1af44fe802313ee 0x33d458d897e99eb 0xf6c132897e9637) (w 0x1aac74089e91636 0x8c4fb894f13c6 0x1a5a132c6bd13fa 0x270c22981210c6a)) (q (w 0x2f6c04b8d9d0762 0x8fc4a189371122 0x3a44f887810482 0x8c4fb89f50d4e) (w 0x43c4f386bd13fa 0x13e42d5469784ca 0x166c41e85d31a7e 0x27cc4f785890c42)))) (q (q (q (w 0x1e4c34b87a10bca 0x1e0407489f113f6 0x27fc3b7810f13ce 0x9944fa86a70436) (w 0x1af44fe802313ee 0x31b45778cb88047 0x8c4074cb4f1a1a 0x27e44fd87e713e6)) (q (w 0x1af44fe821b13fe 0x27a4011897f07b6 0x109c4d140239d02 0x904075810d071a) (w 0x8c4f28777047a 0x19a437584c4821f 0x90c11e80030cda 0x86e01189e50eee))) (q (q (w 0x27dc4fe878b18fd 0x99635286a90d5a 0x9944f183e518d5 0x3ec41388b50436) (w 0x27a44d182230716 0xc120841d084e 0x27943bb823d0012 0x43c0b489030046)) (q (w 0x27d41c389ef177e 0x1ddc11e82411c52 0x2efc087802313ca 0x1ddc44a859313de) (w 0x904121802313ca 0x8c6e289e48007 0x1ab471489f48013 0x38a42608c4681f7))))) (q (q (q (q (w 0x1ddc121823d0b5e 0x27da087c02313ca 0x38a44fa86a917ee 0x3ee35280fb13fa) (w 0x196210dc3e70f55 0x27ec1c6c5890456 0x86c4fe87e713e6 0x43c35280fb13c6)) (q (w 0xe2c07580f51346 0xc4bf800913d2 0x8f412088950b26 0x8c4f287770486) (w 0xe4818bbf13de 0xe1a004c7171bcd 0x1ddc11e82410f86 0x2efc001802313ca))) (q (q (w 0x27d439989fa8007 0x1aac35687e713ee 0x278c4fe85e31cc2 0x27944fc83cd07a2) (w 0x1e3c5cb40fb8046 0x3ec4f487e913fa 0x279a07dc0031272 0x90411f80fb10f2)) (q (w 0x1f8207dc0031116 0x2f943148bcb0e56 0x1fa44f989fb13fa 0x3ec4bf89e90fd6) (w 0x4ec4e18d9d08a6 0xc44589e70762 0x2f92087c241047e 0x1f9c4f9821b8b12)))) (q (q (q (w 0x43c1f489fd13f6 0x279c1d8813b1386 0xc4458241047e 0x27f2087c0fb12fe) (w 0x43c1eb83cf0866 0x27d207dc0fb12fe 0x27dc71286a7099a 0x278a087c6a50e22)) (q (w 0x1cdc1ad891b0ffe 0x27e43f489e9021e 0x162435289ef0b6a 0x2e1a087c7e713e6) (w 0x27a44bf84338462 0x1e844f987e90bc6 0x27943bb810f0fce 0x27ec00189390046))) (q (q (w 0x27f407d88aa8007 0xeea001c9fb0006 0x2d644f440fb86f6 0x20241c3410f8fda) (w 0x104c5eb46979286 0x1cae6a183868d7b 0x31ca399c7630b61 0x1dec5e5478b81d6)) (q (w 0xe1c5fd8d988ef7 0xfbe07583ee8f87 0x177c4f98ca51a79 0x27bc5df89390f42) (w 0x27943bd89fd0ee6 0x298a3ffc4530046 0x104c596482787ca 0x8f43ff8387107b)))))) (q (q (q (q (q (w 0x27f43b9800313fe 0x367401189e50ef6 0x8fc1d8813b1386 0xe5c4f947ff8482) (w 0x270c3bd89fd0fda 0x90411f83b10276 0x189c30e8b0a872f 0x27e432c86530a82)) (q (w 0x22d638c8d4690f3 0x27ec3d98c0d19d2 0x1ffc352894f93f2 0xc4ff839713d2) (w 0xcdc1328d988fff 0x104c41384a913c6 0x9044308809070e 0x86401189e5047a))) (q (q (w 0x27ec6ef89f684cb 0x9944a187a10d4e 0x27cc2ef87ff13ea 0xe5c4f4821910f2) (w 0x1dcc4f7800313fe 0x8c4f2877b13fa 0x4ec4e18d9d08a6 0x25fc120823f0762)) (q (w 0x3ac20981a084cb 0x222c5df8b89070e 0x27bc11e824104ca 0x27f43b9800313fe) (w 0x99601189e50ef6 0x27a41e78a7d13f5 0x27fc1cbc9f90fda 0x9944f3897f0006)))) (q (q (q (w 0x19623ffc77b13fa 0x8c42fb88278ac2 0x106c2a389e9002a 0x1ed447189a30b56) (w 0x44408681030ec6 0x104c0d087d10f9e 0x68601189e513f2 0xb5630d89f905a9)) (q (w 0x15a416a86f913f5 0xc245e488f31b1a 0x27e43ca8b2d1622 0x1ffc43cc9f305ab) (w 0x9944f3800313fe 0x1ffe3cc8cb284cb 0x2bdc66982d513cd 0x2cb4209838710fa))) (q (q (w 0xc4ff823d0482 0x27943bd89fd0ee6 0x27da16ac2650046 0x253c38889f50d4e) (w 0x1e542388c4b13f6 0x1e844f389e90d4a 0x2bdc49c8cd30fda 0xc4ff887d177e)) (q (w 0x178c01189e50ee6 0x27cc3bd89fd04ca 0x9043d9872b05aa 0x1dcc00189ff047a) (w 0x8c4f2877b13fa 0x27dc30b89fa8007 0xc3bf89fd0f06 0x9961f487a68007))))) (q (q (q (q (w 0x2c2a16ac46d0771 0x51c6e4461793f2 0x279c3c083b09387 0x90411f812102a6) (w 0x1dec4fe800313e2 0xe1c0d089ee94c7 0x1dec4fe8773047a 0x686120802313ca)) (q (w 0x2454118839713e5 0x1dec4fe89f9079e 0x114c6ef4a7d93f6 0x3ac5d889ee9617) (w 0x8fc5858b551637 0x27c401189e5047a 0x27ec3bd89fd0006 0x38c2585ca7d13ce))) (q (q (w 0x386a5a7c3e501d6 0xf945a78b5508a6 0x279411e89f9047e 0x27f400189f10046) (w 0x29f44f389fb0ef6 0x351c5e08616969f 0x369438c87170c56 0xc4f889f91896)) (q (w 0x27c4229879316b3 0x2d2c3984b978006 0x1a3c19b870d129e 0x240c3fa890d1b32) (w 0x2e5c608888b111a 0x27dc5a789e30d56 0x29f44f387811616 0x27f43b98243047e)))) (q (q (q (w 0x27ec01189e50ef6 0x268c73789ee94fb 0x222c5df83870836 0x90411f87811822) (w 0x1dcc00189f1047a 0x8c4f2877b13fa 0x377c2408e769617 0x27e43be89f70f66)) (q (w 0x39425a5c77b13fa 0x21f426d87db17b6 0x1ecc0d08d050c42 0x1e6c5a5839713e6) (w 0x90c11f8b0b13ce 0x1dec4fe800313e2 0x68653e89e913f6 0x27c43f688bd13e5))) (q (q (w 0x114c3bd89fd0006 0x68653e89e90342 0xc4f8831513dd 0x1dcc5df838b01d6) (w 0x2794120877b13fa 0x2d6218ac23d0046 0x1fb44f487931932 0x27f400189f113f2)) (q (w 0xc5444543978ef6 0x5440a38a6311c6 0x68600189f10342 0x1df44f3810f13ed) (w 0x90439543158f02 0x1dec4fe8773047a 0x21e2395c02313ca 0x21e63bd89fd0bca))))))) (q (q (q (q (q (q (w 0x1ab44fd831113c5 0x1dec4fe800313e2 0x2f246098b4c8623 0x27e43108da50902) (w 0x3982471c00313e2 0x253c3be89f50d4e 0x1fb408789e913ee 0x24e44fd88e313e6)) (q (w 0x1ecc43c872b177e 0x1dec4fe802313ca 0x1caa087c1a112fe 0x1e043d98da316a6) (w 0xc4f8810f13ce 0x1dec4fe81a112fe 0x27ec37d8d8a821f 0x106c1038881066e))) (q (q (w 0x279c64f8bc913d2 0x18846c6845316aa 0x268c07a89f9047e 0x27f40d0897f021e) (w 0x8f401189e50ef6 0x1ecc00189f10f26 0x279418a8e608e57 0x1dec4fe85e50046)) (q (w 0x2d5418889e6862b 0x377c056845313ea 0xc5400189f1047e 0x2efc49c872b13e6) (w 0x43c4d180f50716 0x9043bd89fd0ee6 0x25fc11e802313ca 0x253c4f440ad8342)))) (q (q (q (w 0x27dc35389f50fda 0x2efc49c8315015a 0x43c4d180f50716 0x8c4f282410ee6) (w 0x25fc39589f3047a 0x27ec3bd89fd0342 0x1dec3f689fc815b 0x14e42208396821f)) (q (w 0x27a43c989fb13f2 0x27cc00189f1021e 0x106c1a087c2821f 0x8bc4f489a312c2) (w 0x365c4f18231044a 0x1dcc11e82410da6 0x8c4f2877b13fa 0x43c4fd80ad0d4a))) (q (q (w 0x90458d838a821f 0x1dcc00189f1047a 0x8c4f2877b13fa 0x16ac27e864e8343) (w 0x2b400189f10b36 0x24e418a89f313de 0x43c4bf81a1177e 0x2b64fd80ad0d4a)) (q (w 0x312a087c4431781 0x11046a38aef0e32 0x27c43c989fb13f2 0x1fb44f483970006) (w 0x27fc4fd877b13fa 0x68431089f28343 0xc4f889ff015a 0x1dec3f489fc815b))))) (q (q (q (q (w 0x8c46cb41a1815a 0x27f43f389f30c42 0x6844f480ad0ef6 0x27c2188c00313e2) (w 0x2b415a80031b4e 0xad218ac77b13fa 0x1e4c05687df0c42 0x1dec4fe800313e2)) (q (w 0x268c11582b4872f 0x11c44f38b5501ea 0x27f411e823f08a6 0x1cae01189e50ef6) (w 0x21f439c8bdb16c1 0xe1c3be85850dfa 0x1c5c21389f70c2e 0x1f844d1870d0e22))) (q (q (w 0x8fc310822b0a72 0x1dcc121823d0482 0x27f400189f10f26 0x1ee401189e50ef6) (w 0x1cac1cb87bb0d22 0x2b4188897f062a 0xad40d089e913f2 0x27ec056877b13fa)) (q (w 0x8e0d689888007 0xb4a056c6a702d5 0x1a9c05f416b8d4e 0x6861af8e36817f) (w 0x1f7a0d6c7710385 0x1aec70741c38f12 0x26e114809a847b 0x29da11fc7711c41)))) (q (q (q (w 0x7dc4a842418f0e 0xad63538e428487 0x218a169c7871b3d 0xf1468343118a56) (w 0xe5e0068c34862b 0x179a30bc1131af1 0x1e4c42e45e78f22 0x1dee3c18c848e57)) (q (w 0x153a3e1c7791291 0x1e5469d454f8d52 0x218e3c38d1c90bb 0xe5a28dc6a90a35) (w 0x149c2f3439780ee 0x1aac3568ac48bcf 0x238e12c866490f3 0x197412687790cd9))) (q (q (w 0xc0798dce9293 0x17a600b85e8929f 0x254608b8b090891 0x1df435384af1291) (w 0x1dcc63e8e60895f 0x33c167888692c3 0xe2c1c3831307f6 0x202460883b10552)) (q (w 0x1e141b4889110c2 0xe1a189c00304f2 0x202418982a905da 0xbb613c836910c2) (w 0x38ec18e860d0551 0x146c13c87850d52 0xb3c06788008627 0xe2c33683b10056)))))) (q (q (q (q (q (w 0x21645df890315ee 0x141b4877910b6 0x9343c2865d0746 0xb3e00182790d52) (w 0x2024176801d0715 0xbb61d1800506d2 0x1836010853b0989 0xbb4483866d0cd2)) (q (w 0x21ac45b82cf0556 0x197413c86a90ef2 0x1b6c12683690626 0x2312167c0030a36) (w 0x13122ccc7af0b32 0x1ebe29d88c91166 0xb3c3d785991c25 0x19b4334853b05e2))) (q (q (w 0x143bc82ed120e 0x146c36d85ed0746 0x1a4c15580470552 0x19743c282790d52) (w 0x94c1c545998006 0x9ec03382aa8db7 0x1e3c1ea87a48f5f 0x1bec1ab87388f4b)) (q (w 0x22ce2a387d0910f 0x374245bc3cb1731 0x1d743af8cf30cf2 0x19e61f181130f4e) (w 0x231657b88d510c5 0x19b24bfc58b0cb1 0x26263bc838b1bde 0x2b5a4d1c7951c3d)))) (q (q (q (w 0x5ca4f1c77f0f06 0x2b2414149e58266 0x1ecc3ca876c8507 0x5d40678e1493cf) (w 0x1712067c00302ee 0x36bc1d749e9824e 0x1fea4f7c12b0f42 0x27c62d687fb8232)) (q (w 0x27ce3c985a10bb9 0x27d609b83710761 0x4060a381010311 0x6b44fbc8c5126d) (w 0x37424fcc5e30266 0x63a4fdc113175a 0x1dac58c49fd8462 0x2b724ffc3db1ae2))) (q (q (w 0x29de5bf8a6386b6 0x18bc3d64a7d8956 0x12e42d84b098c6e 0x1dfc3c08a429617) (w 0x29443c38ab29637 0x4c30b4b4b9636 0x2fd455f461793fe 0x44c039818b00be)) (q (w 0x27fc30b893307b6 0x17c5fa8ae68c2f 0x12e40428b9d0316 0x1d7c3b583790b5e) (w 0x2d361ed81130736 0x2d3e40d86d315cd 0xae625082b9031d 0xf6c15c8085058d))))) (q (q (q (q (w 0x95454742b98226 0x62c02f8b3b16ab 0x44c5a782b90566 0x2d3414f83db0912) (w 0x1dac2d64b3b93fe 0x2cec5a7c39d169b 0x2d3a59dc3db0226 0x2c2a5a7c3db0226)) (q (w 0x17c4ff8255097a 0x44c5a782b30316 0x2d341cd42b387b6 0x2ba24ffc11307b6) (w 0x185c5fa8b0b8fce 0xae415e8b3b087a 0xf6c5a782b313fe 0x257c10589a08567))) (q (q (w 0x7e4100895c8417 0x1b8c64942018416 0x2512105c7910d46 0x25cc00a8011002e) (w 0xaf641386528573 0x185e1e6828d19b5 0x209e3cb84ed1929 0x185609686150b89)) (q (w 0x5d24a2c8c309c9 0x323a4ffc12d03fa 0xc5044b3b8006 0x9d600182749413) (w 0x2a3f9c0030fe5 0xc3fb400b8006 0x200e00188028fef 0x20023fcc0030ff1)))) (q (q (q (w 0xc43548018006 0x21b6001886c90d7 0x1ff2433c00310cd 0xc40647fd8006) (w 0xb6600182d8901b 0x1012465c0031195 0xc70a44058006 0x75600181d4969b)) (q (w 0xd4a5a7c0031bc9 0xc42743538006 0x213e2b887388007 0x215e40088570501) (w 0x28325acc6c515cd 0xafa5b0caa9049a 0x14ec3784b7f84e2 0x1de432e89490cd2))) (q (q (w 0x1fcc40746f1849a 0x1e24600406d80da 0x4400a8932901f 0x1cba5cbcabd002e) (w 0x147a5d6c6f90b06 0x10bc6554bc19006 0x2fde11384a897af 0x2f6c1d887530d1d)) (q (w 0x250c49b889117f7 0x30d66d787a0981b 0x168c3cd81590bad 0x311e126838a8baf) (w 0xb0245ac8b51895 0x1f2a639c2c70066 0x3d44d74c7d8eca 0x3216118865898ff))))))))) (q (q (q (q (q (q (q (q (w 0x323e1858309039d 0xef2649cc390d41 0x1dac3ae8153079e 0x32661ed88ee992b) (w 0x329616d82e10899 0xee46b082851831 0x443c986b69833 0x133c08885b29957)) (q (w 0x16cc01885049967 0xf1c6b84cb9899e 0x1e1c09983ae99a7 0x125c65a4cf586d2) (w 0x2b741ad8a16996b 0x1b8c2c4872e9a0b 0x1b9c3e64d078dc2 0x11c45264d0d8dc2))) (q (q (w 0x1b843598e649a3b 0x1f9c5cb4d3b8dca 0x2b84296852b0a4e 0x124c6868ae5196a) (w 0x2b7435c8d06996b 0x34ec5644cb5996a 0x34fe3cc8d829a77 0x38626a0c6af0d39)) (q (w 0x1a6a6bcc11316ae 0x13926c1c69d00c6 0x250a272c8c9117e 0xab245fc1ad18ee) (w 0x2a7a464c7a11b42 0x124c24d84971af2 0x26ec0868a9e98ef 0xe246868ae5084e)))) (q (q (q (w 0x9e41d6888b177e 0x3ac3b9877d06d2 0x28f452649bb96ae 0x125c68284531376) (w 0x32d456984930936 0x2a7a4ddcc771466 0x35e60a281890206 0x36660c680d9031d)) (q (w 0x22343fa82ad00ca 0x35e452682791822 0x22945318a170d56 0x114c19b877d1376) (w 0x32d4569849b092e 0x2b824ddcc771466 0x26ee24b89bb166e 0x388a5cccb991499))) (q (q (w 0x126c4dd8a9f0222 0x9e460849bb892e 0x35e63558d0498ef 0xeaa6ceccbf15c1) (w 0xe626cfc2790256 0x28cc1b38a170576 0x114c7248de11b3e 0x2b4c3be8493092e)) (q (w 0x276c2388a4d196a 0x14b44dd893108ee 0x2b7215dc5270a56 0x178c55e84611b4e) (w 0x2bdc49b87a10bca 0x26ec498849b0576 0x1df4293852b0a5a 0x1dbc3528cb515a6))))) (q (q (q (q (w 0x124c37086e719d6 0x33ae2498d0c8577 0x250c4488d9f1a09 0x11c44ed8a4d0f42) (w 0x26ec498845308ee 0x1df4293852b0a5a 0x2b943b78cb515a6 0x1b847324ceb99d6)) (q (w 0x341c56e4da18dca 0x33ac2f28d07957a 0x32d456982bb1af2 0x14ac29689bb1262) (w 0x1e1468e42bb8a4e 0x28cc6ea8ca699d7 0x2bdc1d68c7706ce 0xb7c13c82ad10b2))) (q (q (w 0x33ac2298b99142e 0xae450b806b0cc6 0xcdc56e835f06b6 0x14b44dd8931092e) (w 0x32d456985270a56 0xae624982bb15c2 0x2b4c15c86a91a09 0x1b0c3d542b9996a)) (q (w 0x2b8415c8ac915ba 0x2a7a15cc4970576 0x10f43e642bb9b42 0x1dbc3b98ae51466) (w 0x5d2249c6e10dce 0x1b1415d449783f6 0x1f7215dcac915ba 0x343c1ce46c38f12)))) (q (q (q (w 0x9141268a3307b6 0x25fa45fc337117e 0xb8c16f8363045a 0x26ee08188a492ff) (w 0x10cc4bf4b9980ea 0x266445f85df157a 0x2abc526827913f2 0x1d7c3c987950c12)) (q (w 0x285c35487dd0fc2 0x1b8c15c86c315c2 0x27e215dc2bb0dce 0x9e415646c384f2) (w 0x22fe0778b4c855b 0x25fe1dd8cef0779 0xeea4fccdbb0cd1 0x6761ba819d19de))) (q (q (w 0x27f24fdcb1913f5 0x3432653c07f0222 0xb8e1718ae51942 0xaca65ac6cd1b41) (w 0x298c15d46138c26 0x298e11986588577 0x2b4c675c7910fb9 0x1b9c37182b90576)) (q (w 0xaee09988c48573 0x2512677c8351465 0x1d5416949459006 0x396433e4d058762) (w 0x4dc2e24d0f8cfe 0x35e608181889a3b 0x245a6d1c1030975 0x40c0c54917879e)))))) (q (q (q (q (q (w 0x36c25d4da7828e 0x1b8c69f403d807a 0x1fb457040db8dca 0x36b66d682d29a7f) (w 0x23544a188910266 0x4444dd4dbb926e 0x37161ba83ba9377 0xbce17982f70cd1)) (q (w 0xbde3538da11591 0xae453287ed1a0d 0x341c5e58ae09a0f 0x138409e8cae9a0f) (w 0x2c443f48ae4995f 0xae46d0ca650dc2 0xee215ccd071b3a 0x1d7c1cc4d0782a6))) (q (q (w 0x9343628ac89b3b 0x21b44944dc9870e 0x305c4848d249253 0x1b8c3988adc9213) (w 0x32fe65f82b90dc2 0xe1a6e7cb53070d 0x373a6e8c24d0ef2 0x1cc26e7c24d0ef2)) (q (w 0xae437086e30d72 0x1b9c3ca8c449bab 0x1b4c3984c458dc6 0x379615c86e10dc6) (w 0x5d4126813319dd 0x25cc035820f0556 0x1a94362858d1592 0x218465f8ae10bca)))) (q (q (q (w 0x17943d089431076 0x1cc435284930e6a 0x1df437086e30572 0x285c13c8cbf15c2) (w 0x2b4c6228a4d1bca 0x162455e44939baa 0x1b8437187350926 0x124e56e8a650572)) (q (w 0x26624b9c03b04d5 0xf140ce44938926 0x19b446886669333 0xdf40aa8c6091a3) (w 0x13840564ac98b3e 0x1fa4570427b84f6 0x2b92249c493197e 0x124e37084931622))) (q (q (w 0x311643382770ff1 0x200a431c27910c5 0x1f72630c1270262 0x33be37186e70f26) (w 0x1f7435b84830c71 0x14b429586e30dce 0xf3425546b78f2a 0x11c0228d049bab)) (q (w 0x203442a4d058266 0x11bc6ea4de58502 0x2b742c487349bab 0x379e15c86e10dc6) (w 0x1a1262ec11518b9 0x276a707c4fb09f2 0x384e2298477161e 0x34fa55ecde71579))))) (q (q (q (q (w 0x1ada69fcabd197e 0x1ade55e85b50c76 0x9c41d48e870415 0x177c37282e505be) (w 0xea665f8ae1157a 0x184409d8b070481 0x32fc6d08ae09bcf 0x9e41d48ad29b43)) (q (w 0x4ec4628b07075e 0x2af42ef877f0c22 0x250c4488cbf15c2 0xb8a1d4c93711aa) (w 0x28cc6d082e38fce 0x28ce55e8cbf15c2 0x1fe270ac4531d21 0x104c6e44e19827a))) (q (q (w 0x1b8c10c8dd70e62 0xda424982b90dc2 0xea44ed89431012 0x28cc3b98e0d142e) (w 0x32fc5708abd0bbe 0x368456e86b7149a 0x2ea431c87e08753 0xae4296852b0dc6)) (q (w 0xf9455e863b0926 0x124c69f8a651c26 0x38344a188910b6a 0x28cc3b986b7149a) (w 0x32fc5708abd0bbe 0x9fc65743a98752 0xc6418e868e8d6f 0x276e088818a8dc3)))) (q (q (q (w 0x2af465f82e315c1 0x2e6454f42e39b42 0x12440c48ccb031a 0x33bc5728d0d092a) (w 0x2abc55e84930fce 0x32fc5708da10752 0x1f5c2e6876c8923 0x22941bf8cef1956)) (q (w 0x12440a98151028e 0x14ac29382e50dce 0x2abc24986e50a5a 0xaaa171c2e30752) (w 0xb96126865d05da 0x34ea176c9bb0925 0x2a7c17b8ad30d5a 0xb8c3528cbf15c2))) (q (q (w 0x62c10c81668753 0x9bc176800f18d6 0x21465a8be70592 0x2b4c06d82b905be) (w 0x1a9465f8ae105ee 0x299415983e505c6 0x285c55e863b1a7e 0x29c2498a9f0752)) (q (w 0x1a9454f82f715a6 0x1b9465f8ae105c6 0x18a44d1400f8dc6 0x7f40968e82814f) (w 0x13842e340db8efe 0x35520b3cc611006 0x349215cc9bd178a 0x29c4ee42df8546))))))) (q (q (q (q (q (q (w 0xb8e6aa8abf149e 0x22b4332803b0239 0xbb603582ae823b 0x363a17bc89d08c5) (w 0x8ac32943a9887a 0x85411589d48923 0x93420d83848927 0x10ac21f8d528a4f)) (q (w 0x14ae2c485028857 0x247a296c5810f59 0x1b1439c45cd80ea 0x186c49846e38de6) (w 0x1b9e1e78dda8dcb 0x1f5e4c18b47133d 0x22961e784710779 0x1a7a456c3c114a5))) (q (q (w 0x11b417349bb852e 0x285e00783bd08ce 0x39520efc01d03bd 0xcec4334a338d72) (w 0x1c4432f8e2a8677 0x29c4eb4a4d8d5e 0x2292532ca47156e 0x8945c348a58f2a)) (q (w 0x2abe3ca83c2953f 0x23ca0c4c3cf0311 0x3c5e448f3801e 0xcee19f833a957b) (w 0x28b451c8b3d1469 0x2b761ed83a095a7 0x1c043ca8bc91b19 0x1ecc47b87cb149e)))) (q (q (q (w 0x18444f04701801e 0x1a0c01b830495c3 0x1e542388d8c860b 0x91c211838495cb) (w 0x2f163888cea9733 0x1e4432f87111a81 0x1e5423887de9793 0x1a5613c86949957)) (q (w 0x247a657c14f1265 0x1d8433e4cb5829e 0x1e4438f8c00997f 0x3436357867c99df) (w 0xaaa69dc1371b35 0x27d4401802d0042 0x28bc5e48a34805b 0x23c42534d3f945a))) (q (q (w 0x23c600783db0462 0x2bba686c65f1a19 0x3c1734aef801e 0x2ce00780b285cf) (w 0x14ba234c00f08d1 0x3c614452f801e 0x30b60078c2c9853 0x301a609c00f1825)) (q (w 0x3c6364c07801e 0x10be007842e98db 0x32ea610c00f1841 0x3c6604cbb801e) (w 0xc5600783149983 0x351a5dec00f1779 0x3c6044d41801e 0x351e0078d5a9813))))) (q (q (q (q (w 0x34ca69bc00f1a6d 0x3c6434d33801e 0x356e0078d60990f 0x4257fc00f15fd) (w 0x3c6444011801e 0x2ee60078bb89913 0x521a4c00f0691 0x3c00b4015801e)) (q (w 0x2a2e0078a8a802f 0x138a29ec00f0a79 0x3c29c44e3801e 0x339e0078ce68a73) (w 0x1a4251fc00f147d 0x3c0744691801e 0x1b6600786d881d3 0x245248dc00f1235))) (q (q (w 0x3c47c4915801e 0x306e0078c1a91f3 0x21721d3c00f074d 0x3c66b485d801e) (w 0x35860078e7699af 0x17a26cdc00f1cb5 0x3c2b945e9801e 0x2f5e0078bd68ae7)) (q (w 0x30e2649c00f1925 0x3c45a4c39801e 0x3e0078c18916b 0x328260cc145195d) (w 0x11dc3f084a70e3e 0x91419b82a8995f 0x2644110897c9b43 0x34244bf49199232)))) (q (q (q (w 0x34261ba879508e2 0xee26e4c0111269 0x115c4354ddb82b6 0x4400b892a9c27) (w 0x386e00b891e9257 0x16042bc8d9b0022 0x5c00a892e9c3f 0x1c646364e218022)) (q (w 0x38d61ad8dd49c47 0x2bba711ce230949 0x38de25584ad0872 0xd3c6368aef094d) (w 0x18ca71bce37068a 0x2682721c0850da6 0x394624989b30442 0x395600b80151b91))) (q (q (w 0x129c256834f15dd 0x97437b867e9cb3 0x392c4a14e5b8d8e 0x2d7c3b287de9ccb) (w 0x2d7e3ca814b0906 0x39de2348a770945 0x2e7a740c43114ed 0x5c4744b9f8db2)) (q (w 0x2bbc53e48e98022 0x29f672c84410862 0x29da5cfc43d173d 0x396625684a708ce) (w 0x10c46a08a771b0d 0x12146ec4d879cb2 0x19a2744cc091d0f 0x78c7454e8d8cba)))))) (q (q (q (q (q (w 0xb9c1bd84110776 0x2da20f1c795001e 0x5470d4b698d9a 0x2146b14e1b8022) (w 0x3a2e38c8c089ac7 0x3a3e36386f30d09 0x7b2748c65d0cd9 0x1e4423e87e11cfa)) (q (w 0x37720f6cd4705ce 0x1c343f04ddd890a 0x7b66ee81ec9cfb 0x2cb2749c6d31b15) (w 0x1b4c1634e899d12 0xd441734e9586ba 0x1b4c1618e99868e 0x3a7e0968e789d3b))) (q (q (w 0x2722750c3e514f9 0x7cc7414ea38442 0x3a9e3bf8ea5825a 0x3aa611882251351) (w 0x11fe23f847905cd 0x261a6eace811ba9 0xd3c0f14e818fae 0x78e23884a5068a)) (q (w 0x1f6a1a7c8ad1471 0x3aae27a85650ace 0x363462585690c71 0x3e55e800e9d5b) (w 0x1a66031869909e9 0x1f3439c83271811 0xc9e37c8583175a 0x3abe31786370371)))) (q (q (q (w 0x4400b80150031 0x18436084f48033 0x189432685050a1a 0x2da61308b689d63) (w 0x3ace3178637172d 0x162475ac6d30e6d 0x32d665a8a529d6f 0x142428286d30b21)) (q (w 0x3aee6a084a49d73 0x106620c8251070d 0x24aa474c01511d1 0x119c173492b802a) (w 0xa0618c82809d7b 0x387269dc9f51a76 0x68c73b4ebf851a 0x3a8c52241cb8396))) (q (q (w 0x1b4c7128eb69cef 0xa2c6ed4ea386b6 0x37566ea8e589bb7 0x334621e8cd1174d) (w 0xb226eac2211ba9 0x98433586cd14ee 0x3af62368ebc9d83 0x3b0e1438073057d)) (q (w 0x23dc36386f3197d 0x31cc13782c0997f 0x32ec1a2842e9d8b 0x5545474cbb9cb2) (w 0x132c2824ec782b6 0x23046364ec98b02 0x13d42834ecb86ea 0x3b3e12e8c3e9d9b))))) (q (q (q (q (w 0x2a3a74ac0831d29 0x72a768c1430292 0xb220e5c43b1746 0xb4a5d1c6d3068e) (w 0xa1c1634b5196a2 0x4cc0b84ed3868e 0xd6c71187e09dab 0x3b5e3138a569c47)) (q (w 0x295a76cc71b0e69 0x30fc1734edb8c5e 0x390c43884d8987f 0x382c67c8c3e9dbb) (w 0xb1416483211812 0x30fe13080850d9a 0xa72705c6d10f55 0x9641734edf80c6))) (q (q (w 0x3b861cd83a106ee 0x2da65b48d4b0971 0x3ada0e1c4770385 0x2bdc39d4ee38e36) (w 0x17f62fe8d469dcb 0xd265dc22b1975 0x1e4460040359a5a 0xd1c6804d478e3a)) (q (w 0x13243424ee78e32 0x189452b46858dea 0x18dc76d4ee98c36 0x3bae38c8c2c9db7) (w 0x13d2776c42f087e 0x3bbe284850d0abe 0x5c2723c36d1c8d 0x56c48f4ef1888a)))) (q (q (q (w 0x1ad43374ef382aa 0x2d3e18c8b4e8cdf 0x196277ac00909e9 0x160c39c4ef78b0a) (w 0x32ee1e68cba9df3 0x292277dc1fd02e1 0x397277ec7830f0e 0xfac5ae4e5d8c52)) (q (w 0x88c21784ac87d7 0x213e374884e96bb 0x2f0627084dd1781 0x2db477fc21914f9) (w 0x3c064ce829f14d2 0x3c0e4ef813b14a1 0x1c44782cbad1db5 0x384a783c7b31bfe))) (q (q (w 0x12146254e1388aa 0x268a784c7910e3e 0x3c2e30889df0c12 0xd6c37d8ebd0949) (w 0x1ecc0f14f0d879a 0x5c2787c3cd1b0e 0x4b477d4f119062 0x18bc31b892a9df7)) (q (w 0x3c5660987ce9e27 0x171278bcbdb0b31 0xc8c5dc4c25984a 0x24044308f169e33) (w 0x19741268669120e 0x103c5774f1786d2 0x363278ec7df1e37 0x3c7e3d987dd0ad2)))))))) (q (q (q (q (q (q (q (w 0x25fa617c20f185d 0x2822790c3bb170a 0x20241c24a099732 0xe1435e87c29733) (w 0x3c8e36487a28d7b 0x141a792c7130d41 0x1bec5774f2789b2 0x129437d84689e53)) (q (w 0x8844e24f2b8f9a 0x3cbe38987369e5b 0x1c446ef8f290e61 0x9a43404f319236) (w 0x17c34f44d189a2 0x17a42bd87389e67 0x19f43da86910992 0x1ab455b4f358cfe))) (q (q (w 0x342c50c4f37941e 0x3ce61bd8e1c9a17 0x3cd279dca77058d 0x1bcc67480510ec2) (w 0x370638f8dc09e6b 0x2e9279ec71f0d39 0x33a42188d410d22 0x1a9443c8ad50de6)) (q (w 0x3cfe5098ba58f66 0x3d0675e81450a5d 0x3d0e2388795147d 0x275a7a2ccf119cd) (w 0x52c6984f479e6a 0x1ae47984d318432 0x11045778dc09e63 0x1b1479a4dc19a82)))) (q (q (q (w 0x1cf466783b09e6b 0x34840ce4ccf8e82 0xf141ba879508e2 0x34861e68dd4833b) (w 0x1b8a6eac8e31d79 0x3cd452346e38b12 0x4b473b4f49949e 0x7c46f54e778266)) (q (w 0x3c3e7878f489bd7 0x3b161e682851d89 0x11141c24f49948e 0x14602886909e97) (w 0x1cc43da87130371 0xc0c17e88b319d2 0x197c33f8d0f0cfa 0x297c5338a610de6))) (q (q (w 0x1a9414f86ad0d56 0x343e2748f2485fb 0x1e441738c391e79 0x303e2648c0e9e4b) (w 0xb9a797c57b1e5d 0xbfc3984f3d8df6 0xd346454f4d8df6 0x37de3898df69917)) (q (w 0x304c225871911e5 0x3a363548e8c9e9f 0x114c4404f51920a 0x3d5676d89a29ea7) (w 0x3d5e37d872511e5 0x293a618c6af1861 0x304a7acc99b1bfa 0x112c52788f30e3e))))) (q (q (q (q (w 0x3d6e57b8b0e8897 0x193a7aec7231895 0x268a313c5790c4e 0x3acc4d14b099612) (w 0x3d7e37f87ca9347 0x5d260acc150b89 0x3c246094f6180ce 0x150c5bd4f098f9e)) (q (w 0x3d7678f8f5c9ec7 0x1f2a7b2c4070899 0xc0c3414f639ec6 0x1ffe38f87fe9ecf) (w 0x6ca7b4c247070d 0x17d42d341b38be6 0xdec727841101ce 0xe601c8db881cf))) (q (q (w 0x334a208c62b13e5 0x1b1434245a786ea 0x1a1635c8d0e8beb 0x27d24a4c6a91291) (w 0xf6c30949f38f0e 0x27d63b98e0c8c27 0x3312171c7ed05c5 0xf645cf4cc5842e)) (q (w 0x2eae3b98baa973f 0x37da214c7990851 0xbc40ea4cd38d72 0x12be3b884ae83ab) (w 0x1b6a30ac5950c29 0x178c4f246db8ef2 0xab635582ac93cb 0x251263bc78518ed)))) (q (q (q (w 0x1e1434a49458966 0x10663bc84188d2b 0x3b02687c3d91d95 0xf3472c4db987b2) (w 0x38361ec8e369bef 0x30fa71bc22b1835 0xf9477f4c3f87be 0x361e1e68d869c9f)) (q (w 0x36ea4d1c0a71345 0x1e1c35b4dbb8f0e 0x139625984e48d6f 0x388a06dc5e301b5) (w 0xf146844e2387b2 0x72e1ec81ca9a13 0x333a259c4b31781 0x1aa43784bc18f0a))) (q (q (w 0x242635489088de3 0x10aa667c7871a09 0x3d4753442b88ee 0x32be1108cae9a0b) (w 0x3c5a003c0071a75 0x1e1c6124d3b8d52 0x396616d8f48984b 0x59a2ccc24d0b31)) (q (w 0x78c6fb41678f06 0xe3c3800283c7 0x1f3c18488ab0e0d 0x16ac2a387ab0cea) (w 0x1e9c3ac87cb0eba 0x3a9e1e788f89bef 0x72a760c3cf1e81 0x178c68241cb842a)))))) (q (q (q (q (q (w 0x32be3148cae9a0b 0x34ea003c787000d 0xd1472c4d3b8ef2 0x3b2e2218eec9cb3) (w 0x35820f1c3cd03c5 0x24c2776cd8d19de 0x1e8a77fc6370c5e 0x1edc79e4f178eb2)) (q (w 0x304c79ec7cf0fa2 0x15ec38d87369e83 0x3d267a888828e37 0x3d465ed87f50b31) (w 0x1e9e3c783d10f4d 0x242c1d585b90d25 0x1a527b5c7831116 0xf0a7b6c3ab0bde))) (q (q (w 0x3b5a7b7c7590eca 0x1840074ed78c3a 0x358c57f8bef09ea 0x1e540a080850b12) (w 0x3dc603a850a95ff 0x23ca7b9c5ef0d25 0x764745cb2d1d16 0x3c1e35c8f069eeb)) (q (w 0x5c27bbc6291d11 0x202c4184f79840e 0x3b7401a8e429017 0x3b76125838a806b) (w 0xd257fc6d315fd 0x310a01ac3df187e 0x4cc3c38b510ea6 0x30fe386851a96a3)))) (q (q (q (w 0x2f22654c4351951 0x121a7bdcddf0652 0x3df66528f5d080e 0x322611883db1911) (w 0x186c54580171b91 0x3c143f04dc98c4a 0x3b82782c719090a 0x1a9c5094f7f9812)) (q (w 0x28627c0c8791422 0x3d343e64f838d56 0x377c3888abd0df6 0x18743294f4d8f66) (w 0x1d6c3b483bc9f0b 0x28b43538a2e9f0f 0x3e261e9800e945b 0x35a25bbcb771571))) (q (q (w 0x1bcc6188bc90562 0x30246d882e68563 0xd610d80349863 0x5400b8011097d) (w 0x3e2e6b98aca9b63 0x3c927c6c7610f9d 0x2af470e876906f6 0x1fb455f4e1d851a)) (q (w 0x3e4630d87ac9f1f 0x3e4e77d812d1609 0x9345df89030d79 0x2c1658281708d7b) (w 0xdb40938ef10715 0x3c263d98f08824f 0x16ca7cac7b516f5 0x41c12a4f978076))))) (q (q (q (q (w 0x3e662388f1e84ab 0x2cb27cdc3d11bed 0x3e5c62b4f9d9b82 0x3b5c3294f9f89ae) (w 0x2b0459889df197a 0x1ecc5498b109f43 0x28d43e18aca9527 0x14ce2998f6e8f87)) (q (w 0x2ffa7d1c3670785 0x16b27d2c65f0d66 0x317c6db8fa78236 0x25127d4c7b50b3a) (w 0x3c642564945808e 0x1afc3d244a7894e 0x31cc183826e8d7f 0xc8c17347a58582))) (q (q (w 0x3c667c28e0298e7 0x1d943b58d7d18f9 0x1054211886a98fb 0x1be44c58b6e9afb) (w 0x1e443148eec9317 0x162c2864eed8f66 0x167c71c811a9f0b 0x133469e85b30ec6)) (q (w 0x3eb60838a8e9f57 0x2fca623c779188d 0x1e1c09e83b1009e 0x5400b84b89f5f) (w 0x129a26bc4d709a6 0x164c2e244a78456 0x3d860988f609f63 0x129a001c2470005)))) (q (q (q (w 0x183c4a242478886 0xeca253c5c50b8e 0x149431c43b38266 0x165c68e460f8a42) (w 0x1f2c1bd8c4c928b 0x31367b783c30f9e 0x347608181111265 0x37426e9c13d1ba5)) (q (w 0xe127d9c24d18f6 0x14ba3c5c9690f16 0x3e4400452f9d7a 0x37426becd7d01e2) (w 0x373c5874fb586d2 0x1a827dbcacd1b9f 0x104c6e84295852a 0x1ecc59e87cf159a))) (q (q (w 0x3ee67a68a5106d2 0xb0c7ddc2891ac1 0xe1c2478245066e 0xda46ef84530f66) (w 0x3cc45348f4d14a2 0x350c1588acd0ef2 0x229c7dc8a1b010a 0xebc4458af7177e)) (q (w 0x2d2c528813b06d2 0x3c1c2298f4d13be 0x1ecc2da8ddf0d72 0x17844ce8ae70563) (w 0x3c1e72686490bbe 0xcdc161805f16a9 0xe1c2478d2d048a 0x3ac5df88a7030e))))))) (q (q (q (q (q (w 0x2c3c638888b15ee 0x1b4c2da81d108b2 0x2d565288369010a 0x1be42058edb03d5) (w 0x1f3c6b08ed105ce 0x1ecc6598a931622 0x3ee63698f051e9b 0x172c56684db16c5)) (q (w 0x223c39f877911b6 0x116409d8b0f16aa 0x2143698fb913be 0x16742d64b5594a2) (w 0xb2452b818116c7 0x2a4c588826f0df2 0x1b4c0048b3d1966 0x3b6c3f04fb9810a))) (q (q (w 0x2c4437c87291f7b 0x3a6478a823b08fa 0x1ecc7dc835d068e 0x31ac0888a728477) (w 0x11f604283d3031a 0x12241c0823b16a9 0x3742394c7b31a86 0x1ba43bc824d1e92)) (q (w 0x2d5659e8b11159a 0xda43948f499436 0x3efe3d98d4314a2 0x279a11dc23b08f9) (w 0x19841b38ead0b3a 0x2cf45aa8f4d1ac2 0x11f63ca87b315ae 0x313452587270a15)))) (q (q (q (w 0x3d5c1b3897f030a 0x358423e8a7311e6 0x32cc5498b1116aa 0x3d3c652823b1436) (w 0x350c7df8795165a 0x18ec2da84890f66 0x26741c0863f0c92 0x278c2ef8ad70bc2)) (q (w 0x3ee453e41859e0e 0x26745b68a1b06b6 0xc4c387497f94d2 0x29441b48b548627) (w 0x1bc45ee82ce93cf 0x108c20a8f35159a 0x1efc52889e70826 0x28fa378cd13137e))) (q (q (w 0x279e3ca83cf08e2 0x255446f897f0de2 0x26741c087bf0fde 0x17c70046f194d2) (w 0x62c696818b0b5a 0x17840c286f091bf 0x61678385df15ae 0x133436689cd0a19)) (q (w 0x1e547cc46f19e36 0x2a3c03a8dca9497 0x3c7c3ae8e290222 0x2f7634684cd139a) (w 0x2a3c37f859d0029 0x2f746598b110b56 0x2f7678d84cd0d1a 0x6162ef818515cd))))) (q (q (q (q (w 0x31364cd83eb1431 0x266c1f4c3e9166d 0x34b62f0818514ce 0x1fd47b5848b182d) (w 0x197413c8883177e 0x372e0758bb48917 0x1b24565848b188e 0x2b545e583690d4a)) (q (w 0x17846268d2d1eb2 0x61472281851e0e 0x2c6416d826c830b 0x32a43b2876b09c6) (w 0xf6c79a83a10736 0xb1a245c2b3087a 0x214782834711be 0x2d2450d8f7f0da6))) (q (q (w 0x27ea271ca371eea 0x38a246fc75d0ebe 0x1bcc26686c5096e 0xd040638976896f) (w 0x16cc24780a10a02 0x24f457b88a71966 0x15ac4ef84530646 0x312c0ab86390c1e)) (q (w 0x1d742ce8b0110e6 0x16d46048719165e 0x122c53481d912a2 0x27ee7ba8a5104f2) (w 0x1c3c0ca833d1251 0x2b9c4fd8b2c9253 0x774494848e93f7 0x211c453851b0bda)))) (q (q (q (w 0x22344478af7121a 0x277c09d8459127a 0x2b9c56f830f1e0a 0x20f44fd8c3104f2) (w 0x122c5348951137e 0x3dd452881d9133a 0x122e57384b7159a 0x16b419487670d39)) (q (w 0x377c38886b91862 0x138c2458ad70f22 0x28dc1c78ae703b2 0x178431d85b5133a) (w 0x61431f86490bbe 0x1eac33c8a348917 0x138c1f18a3489c7 0x1eaa1f5c99b07d6))) (q (q (w 0x39141f544e38cf2 0x6162f081850916 0x2dea1f5c0f90db5 0x122e3d98ae50c1e) (w 0x231413784a116fd 0x24dc6598a93165a 0x122c5278d1113ea 0x18ec2da86a50d9a)) (w 0x277430880850702 0x122e1f28a7d1c9e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,231979223440663917566649080894808535974915924052557828),(2,1491011),(3,93702598165064096694992915),(4,132506722099376),(5,1805979735667294212),(7,828762948294221974),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,981897982155915292),(17,548888),(22,4560924392418323822031692019704357676793511942),(23,515044718053547161499015979150),(26,5132046384832781685200783427313817),(28,108313439338637),(30,896324638145159302),(37,138551350992993),(38,107598678058756989990314020),(40,9335137994714264338609),(54,19948751844240868136501252),(71,13909241365938074451976),(74,76171551115762211568451614),(75,93696104699460626340372505),(77,8301958157414907936913),(78,127008492937429),(83,139103321907359),(84,1085494518219407496),(86,13208413748962578186278),(89,4422080338314117699579800034803847),(95,13208413748962577801223),(96,8892375587506359509128),(98,53198824209243672341971077),(100,123709957988512),(103,693273021172060340957357342726),(104,869298094525046960),(107,107602773289988398068310052),(109,299616552193145467007030992916),(114,16711688373),(115,5071174397523272421231499501068471),(116,1085473625417883808),(125,9076653871010986516646),(128,7932928713543084351635),(130,106115154485414),(133,869294244422164616),(135,1139543210634780829),(142,626461740068109465145184551058),(147,2352977417766600089743441606639635),(160,1139545961830031567),(166,118211795476633),(171,1117025213370474616),(179,67963718123630520544414784668303507460),(181,13208413752811003355174),(194,1139527810223382615),(196,7121267459154894831764),(204,13134604256868827963428),(205,117112082899092),(206,9335088435326482817192),(207,3088743),(208,1085473625686139025),(210,120410617405597),(211,1126021967331434643),(214,13872496534515737878569),(215,15369691349),(217,1004404982089474194),(218,118211795656857),(220,981897982156210240),(224,837758051981418645),(225,1126036810940031135),(227,64986552030352146263359623),(228,846779546632364196),(229,7121258456903845126292),(230,61964569477671804581609605),(234,4575283464424686755886),(235,2454463750953809558968432324689928),(236,139104395632813),(237,84628054247701536751951879),(239,10920940888539839766533),(241,75565759801675965565051032),(243,8227964015537009361036),(246,8855437049066599735446),(256,711654512695975969),(261,8523413684433733386406),(265,614081130122138649675026276472),(269,132506251944089),(271,123709018071185),(285,344406966280474433417031811735267707134072),(286,8892371076208741654664),(287,13134626775416653520963),(288,11437373174605322534943),(289,26296534901074886576562205),(291,1139534413736378525),(298,14295474323),(299,10773348923201055662084),(306,136905708019865),(314,2150190453584585897409895756611588),(317,108203325431501441642864647),(320,10847144917140509089798),(321,1026940575633997924),(330,8781695141206178521223),(336,132506655113406),(338,14430150861),(342,89464975227449398050234376),(344,5132063720829661882535185654128672),(345,8265100717857529208985),(346,4464598511229095051300),(348,1080963424491937820),(349,124825059259460919339827225),(350,15101190304),(357,9298127404179634749468),(359,886396201694690895436865437737),(360,89464348029139843910148101),(361,103366404595866019574505497),(362,7121271975400382447766),(364,1806001728584532012),(367,7261394825205866787613915752996873),(369,1080930435384918046),(370,4828598669015099560052797649971023293461110822),(371,12483674284),(374,89464347790445215033270289),(377,107598678058756990325727277),(378,959366237774938265),(379,14462535618802949144606),(381,126034501461787381667758092),(382,76471642451064060195110953),(386,71335072983970160288530573),(392,9298244508218461790415),(393,60819442184651830771164057752830287908),(394,1085473625350774944),(395,10367538570177045381128),(403,9335178533710597824693),(413,14610298719827592028177),(417,76170185763930494244798588),(420,106115355779217),(423,9298028290349390544948),(425,3456759802610970293228846808983953707041439748),(450,1387141674136010772),(454,132506252222621),(455,1116976830227611700),(459,8523422683936004055175),(467,981902929958592644),(468,9335079428127295185064),(469,1396149973036613654),(473,819741999438700567),(476,855785096552431766),(480,106115154485398),(500,16711688345),(501,11363649242107862032389),(503,15369674773),(514,14905446628855839596585),(518,139104060186797),(519,139103590424749),(520,120410953269398),(524,11363649248705133297709),(532,8892375605650314944687),(533,9076883573834039681181),(535,106115557081245),(537,132506252222617),(546,2531609),(547,1085494518689226920),(548,139104999612573),(549,9335133492213879906358),(559,1085489568940482741),(560,981902380337037398),(562,106115690315806),(564,106115691282591),(574,1551071085004614556310707180320205266110110404259342622761),(575,105015642783903),(581,2821370977404453936706383730521013259126628405),(584,123709957873821),(585,869283249305419806),(587,84628054139606348930883592),(595,465525886129827612066691675434680695463940),(599,36573806527533662142373929),(601,262474421489161483201370275844),(602,1108007568822427798),(603,1139543212245557396),(604,108311694327940),(605,109411205955716),(606,116008275722372),(607,124804368744580),(609,959367887847751827),(610,178125984538628),(616,1044961022799421573),(619,1031444175731146949),(620,1026937276964839556),(623,1139548160852983981),(625,9187437916595204456601),(626,32040297760945562395926534),(634,1035945575865442438),(647,7121289990349184696495),(648,118211594346631),(649,117112082702483),(650,959381083598143624),(651,9150670546281929171064),(652,224305472905220),(653,13208364209366676987945),(654,9076798001594171441302),(655,15053020595190753755202),(657,112709740839044),(659,93091014645392451370721300),(661,1085495068646228164),(662,1080987620258488526),(663,8523265057949247438998),(665,6004214746011344322009370697433096),(666,139105000104141),(667,129660762420795607546511374),(668,1108018014384038060),(670,1108018015457779889),(672,139102516814029),(676,130856783454367),(679,287233222680611878381157646344),(681,959372835784401053),(685,1135029716073283614),(686,178126320082948),(697,76171219011327288455594156),(716,7261835529744121302002566739337220),(723,959367338091946117),(736,70126147096801536703266948),(737,12617996333166656798742),(740,12618009843414641926169),(742,9297848144166145523836),(746,122060220711062),(747,122060220588179),(749,9150553435095270719608),(755,132506654974145),(756,981897982156251301),(757,9261373541367982907558),(758,13208332683068297371689),(759,2941239),(762,132506520756388),(763,123709957873817),(765,13245293703768039637030),(766,1108018014383866015),(771,217896187293743957622208512008),(774,178128199131145),(775,1008928926440464542),(777,959372835650085017),(778,103367511418528140332621849),(779,1040437629077045417),(787,15101190303),(793,1085495068646211720),(800,1085495069048963248),(801,15827450544176243048456),(802,11474018942780788867080),(813,10957762314144546209800),(816,15436906723),(818,1139516820879220900),(821,1031430430090764457),(823,69823915520293541906776200),(824,1139548157094830229),(829,132505044238495),(834,132506654990502),(838,125908376821907),(840,132504104681649),(842,108202919607636518030991401),(843,13909367482122682908708),(844,1076477972511776935),(848,1071984270166769830),(859,886468435123296014099766763527),(862,126039851215756278637076500),(863,136904701305001),(865,299612623073582792313586130969),(876,1139543209829458101),(877,11363649242107861958661),(878,1130504673687797908),(880,108203214755541699262930991),(881,1139543212245655728),(882,8302039249149590962200),(883,869295344537772182),(888,76473007658791587311591560),(896,139103590662198),(897,8449626711987856973988),(899,1080994217999302828),(900,1135039063399170220),(901,1135037413527748780),(903,201218077605934),(909,1085495067438088367),(913,1080995317645164718),(916,1551071085004547639097369639446033317996216003557815918624),(917,9335133491666339160270),(918,824256599485046934),(921,138003005079700),(925,1396180210076278806),(929,84628054130599149541924872),(930,9076798001593969721415),(931,125731864331660682236395552),(933,8892199941622528737425),(939,108202698242201285109932073),(957,1022571721747150195846537592854),(965,8458527440166083633178228056989732),(978,586853704731351957705168593062),(979,16711688375),(982,131956026753228),(983,89464348038143194538647559),(984,1769982831532654650),(993,7221300462508156168057234890498068),(1003,869278299288141848),(1008,15973728446),(1009,8486322015906839584791),(1017,1751936540138848260),(1018,3481897),(1019,1769950938648330244),(1020,1787965337157812228),(1021,959376134184804486),(1022,1751958533056086060),(1023,1044962122512392367),(1024,1823994134176776196),(1025,1842008532686258180),(1026,9224480046622017282231),(1027,3514653),(1028,3547445),(1029,10367601624420723245078),(1030,1769972931565568044),(1031,139104932970718),(1034,1044949476047986823),(1035,8560316187477793636484),(1036,609136625549358428175966994566),(1037,16711590057),(1038,3318031),(1039,107598678076773038438522948),(1040,3481873),(1041,127557309087877),(1042,959382182505652371),(1043,127008694296791),(1044,3318037),(1045,846777897163571333),(1046,9335178533160573640914),(1050,8412530502476195242009),(1052,3514649),(1053,3547417),(1054,2072637),(1055,3416349),(1056,138554572021825),(1057,3547421),(1058,138554572800097),(1059,3514655),(1060,3547423),(1062,3219749),(1063,1085495065357164625),(1065,9224480054319941140686),(1067,252559716987521837668862312452),(1070,999900284628385964),(1072,3547433),(1073,6937351638406536460087555696959510),(1074,14499618272979467206722),(1075,1783483730447679532),(1076,1126035162947633327),(1077,1819512527466643500),(1078,1842030525603495980),(1079,126035018123768025208995866),(1080,16980517069),(1081,1139545961829621919),(1082,136904768495797),(1083,9335178518315958476981),(1084,1035953266741813289),(1085,37480722203628425615786021),(1087,7895918079571503816727),(1088,160950945671151468505186172948),(1091,9335137996364538290321),(1092,10367592619970448998420),(1096,3547447),(1097,16577634452),(1098,126035018231867610875183154),(1099,881451091183166767883663024196),(1100,93696104744499372198453273),(1101,3187007),(1103,127008023158934),(1104,11437445232199360462895),(1106,869295345343078550),(1109,16712081592),(1110,9298028307393566179382),(1112,215511728767022),(1113,139101979844796),(1114,9335160519309470974141),(1115,16711606453),(1117,136903627546777),(1118,139103322169534),(1119,2804215876716876439558),(1120,74356059178275094828277929),(1122,124825059259460919339827222),(1123,1801508028924248122),(1124,2454463750953809558977229491585032),(1125,262470492037476332793191841836),(1126,3187055),(1127,14698602694),(1128,59156568563266547544185103954687098884),(1130,3383639),(1133,3514711),(1135,74659582035868850941395097),(1136,11437274089914821238809),(1137,9334921796642577686697),(1138,80273342496875),(1139,123708950970527),(1140,981897982156013608),(1141,1035950524204638342),(1142,7859141737249454227604),(1143,828761847977156741),(1144,8301904131263621701780),(1145,139104194322604),(1147,139105000104165),(1148,1139516820946346144),(1149,3514721),(1150,116558031536260),(1153,3416421),(1154,3481957),(1156,292187098531873319065309487142),(1158,3481959),(1162,9335137974922451017888),(1163,7932969247039242313876),(1164,869283245211238424),(1165,132506654875825),(1167,1134987379439861884),(1170,131951194325124),(1171,9076843046387410083975),(1173,981897982156128310),(1174,124826092412252981700476978),(1175,1035908187637710950),(1176,981897982155882520),(1177,1008886589873487968),(1178,810728206269186100),(1181,8892375604549595537584),(1182,11437373174605322436639),(1186,103367511432038939214929939),(1187,130870499888153826834022420),(1188,13134545706772720951337),(1189,1139543211977121940),(1190,3416445),(1191,14942159953224739758086),(1192,139102516584605),(1200,299617156656059775173943246868),(1203,74355727132375417971966087),(1204,126034354072493372836585513),(1209,810742502202318997),(1215,5132063720828997921345720505663512),(1220,257522057164172478927826354196),(1221,139104395894989),(1228,609136019684333933426464112808),(1233,1139522868192993376),(1237,8892393620597305114799),(1238,14295400582),(1245,74357498236005667501957255),(1249,127008022667411),(1254,14027448510),(1255,711649014467035166),(1261,7859141721854412128389),(1265,136354877857879),(1266,84629271876933285769805832),(1267,1139543209829392537),(1268,846786653651262990050518048787),(1269,123709756686490),(1270,1134992872366907445),(1271,20106967047813607907204522087234658329),(1272,959382182706978950),(1273,1396163716931960851),(1274,13872496536165005320245),(1275,113944726882929256767471638),(1276,2353026940507877404979661744947236),(1278,8301904129062719357064),(1279,84628054391829918900232200),(1283,828750302635278471),(1284,419247152002633912475140212972383449022470),(1291,74356059178275094828253334),(1298,1085493419378909320),(1302,8486529193585601749044),(1305,132506654916774),(1310,828762947488784519),(1311,9335160519309470974136),(1317,139102114029751),(1318,132506655170758),(1322,1031424932129874068),(1323,1117012568181407864),(1329,123709018349713),(1330,9335079376994097872926),(1335,887309742174822532),(1336,8523224517305122979973),(1337,9150409303414520447096),(1339,106115355779241),(1340,7932955736241568268438),(1341,8560329705973257527462),(1342,1139516820946231456),(1343,1040457421293019305),(1344,123709756711066),(1345,8744801651410431770822),(1346,5111763976437244051550882002862228),(1347,8892402627798036652237),(1349,123710025072775),(1351,1116972980930379896),(1353,2072749),(1359,132506251927705),(1367,855784546461073558),(1374,12819292332),(1380,959367336615452819),(1385,98964368818228),(1390,7121289988698641997972),(1392,9297870650066969813079),(1394,139103120662711),(1398,1008923978503233625),(1399,12953575596),(1400,7121289988699581522068),(1401,118211594543302),(1402,7261870196598804012851693875413014),(1403,3383607),(1404,2547993),(1405,2393542229418190921537392270819348),(1406,7564052382712138514580),(1407,626470505961032905163640479897),(1408,15973728467),(1409,8892402629995583226032),(1410,2393557092557860895820887300947988),(1411,12617996333166656643094),(1412,1139542660811776159),(1413,138554572218465),(1414,11437512784544503603222),(1415,11437373172956055117855),(1416,2072812),(1417,122060220809366),(1418,74357129229057803246780548),(1419,123709488226454),(1420,117112082702469),(1421,117659958976631),(1422,93091568025196665124397081),(1423,11363568183911840456729),(1424,833250051756654632),(1425,130306355986532),(1426,9297884160865784561694),(1427,132506251894929),(1428,7121271962204766388360),(1429,950343643813716100),(1430,2072764),(1431,117112082702489),(1432,9150310206077084893214),(1433,11400380605617169367072),(1434,16175079646),(1435,2039992),(1436,8892186424225972928654),(1437,2150128559605231334346751075393563),(1438,16980517093),(1439,105561438584896),(1440,92367299051560),(1441,6789122482486937452679),(1442,7121159369465303056526),(1443,16980123829),(1444,833250051756556328),(1445,136353804632183),(1446,342311506240749574),(1447,32038895686789422534418462),(1448,2109625641027444646751466701504537),(1449,2548021),(1450,5132063720825566480137853134585897),(1451,828750302635262087),(1452,136355080085624),(1453,64382089111547529301131412),(1454,7121271971552024567961),(1455,999900284628230297),(1456,8412679160296561352741),(1457,14698586260),(1458,1062975421309026473),(1459,833201119059836952),(1460,69217792390001096586739844),(1461,127008023134358),(1462,833231906056503320),(1463,14295908557),(1464,16980476092),(1465,123709487833223),(1466,123709487759495),(1467,8486529217774857560160),(1468,136905707921561),(1469,1139548160786202828),(1470,1112492474403037332),(1472,14295867540),(1473,8892199941622327484576),(1474,869298094524981415),(1475,16175079584),(1476,11363739315200122454036),(1477,139104396026044),(1478,846815366524949575179331354645),(1479,131951664209972),(1480,1139543212916482237),(1481,76473782548159418215178416),(1482,16711868600),(1483,1008926177124515936),(1484,1950091627557322772),(1485,959370087072440467),(1486,136905707823257),(1487,1139543209829376169),(1488,118210855846020),(1489,8892159402078050222216),(1490,76473044462160457277161513),(1491,139104999710901),(1492,869295894964723865),(1493,11363739317949035880468),(1494,1139543212849692877),(1495,3088693),(1496,14430150804),(1497,855785096552530070),(1498,1139542662422634644),(1499,68915560935102388437680260),(1500,139100838830254),(1501,127557107761288),(1502,105015844151461),(1503,3416373),(1504,35365138975855109248172054),(1505,10367606130769331109908),(1506,137455128600766),(1507,7010591510958125162646),(1508,132506655170726),(1509,2040040),(1510,16712007864),(1511,6641553030194527731764),(1512,7895931627206777421888),(1513,72846340790327503502999688),(1514,725165861937872960),(1515,8301904129064263073949),(1516,125908511531156),(1517,3383655),(1518,76473708707127280847233144),(1519,950360688727212182),(1520,1139532766213980314),(1521,9335137999664684245168),(1522,123709018071193),(1523,1040432680804884615),(1524,8892402627796627202245),(1525,125908377051289),(1526,8560158544446727987336),(1527,9335137996364538290345),(1528,703187724824897537175839735820),(1529,103367622126017478889357334),(1530,8892199939422498898056),(1531,7121298999746992775313),(1532,1121512867863363608),(1533,8377402724799867251619418779992086),(1534,139104060350660),(1535,1044961022799683748),(1536,139104731644126),(1537,120410819035284),(1538,136904835498036),(1539,76171182117838041390874820),(1540,139100905971886),(1541,11363716799950899028004),(1542,933442456991607486040481513494),(1543,1139538264443338957),(1544,11437512784544503603238),(1545,139100905914525),(1546,93998336330025563111178262),(1547,89464348029142593159110694),(1548,8264965587876461969504),(1549,8892199939423438373021),(1550,72846562326915467196104877),(1551,1085498367650955437),(1552,76171219038349435975893196),(1553,16845750444),(1554,232759326963785807757710770198),(1555,846763051944345621),(1556,869295894964723869),(1557,869298093920936096),(1558,76171219038349435975631020),(1559,84628386437713650757320721),(1560,139100369043628),(1561,10330901843836389236756),(1562,11474419814281224454232),(1563,124825944730198607066185750),(1564,1040433780048076967),(1565,828761849185280148),(1566,1121531563320582328),(1567,13208945173718607781929),(1568,864776896871931929),(1569,217903744076384856869003640854),(1570,17613609726801645310645872814238875652),(1571,11363649242107862130708),(1572,58337681405931764137058449),(1573,139104731644094),(1575,9335133469123128008725),(1576,11437512780696078565398),(1577,1044952225498636424),(1578,6937351642939786918200585111257110),(1579,8560320698775009263749),(1580,84628054238689389224984581),(1581,9076653869361651695667),(1582,125908376854661),(1583,9224480046622218576019),(1584,15089828501747556081668),(1585,16712016084),(1586,1121531562716111001),(1587,1108007568553975958),(1588,113260906021007),(1589,828755250907390100),(1590,106115557138606),(1591,623979815286658158755778363540),(1592,287228385649131817761157406740),(1593,105015844151468),(1594,881477688731843957487139856482),(1595,11437445230550093045801),(1596,118211795779732),(1597,107598678076773038303895588),(1598,1139542662422634675),(1599,954848886466486293),(1600,1085498367650930864),(1601,113260906135695),(1602,123709018349721),(1603,7121298997548305088657),(1604,76472970819338938034225305),(1605,72845455265533977341075592),(1606,1013418780964036744),(1607,1067448230181314708),(1608,963857191877664901),(1609,71939646596761015184359593),(1610,7933050317332106633369),(1611,118210789040275),(1612,869294244623491205),(1613,1108003720128938134),(1614,7121271974300736553108),(1615,1126023616330735799),(1616,869298644079460476),(1617,954849988259815447),(1618,864795044384989340),(1619,8301994206005149507717),(1620,9335079424828760301736),(1621,137453853221047),(1622,9076694401758298259591),(1623,69823767986873899437777020),(1624,103367511535625029246705686),(1625,14295441541),(1626,76167972019532010070442038),(1627,69521019982603231002017926),(1628,117111948624005),(1629,1013416031312748701),(1630,15101173920),(1631,1139543212245418153),(1632,8892199941622528737439),(1633,1085491220154278048),(1634,1013428127618293917),(1635,4990042272347147856988088550359193),(1636,37222603058978762911321896711393214600),(1637,828750302635278469),(1638,7121298997547902492832),(1639,846844681869239042170750574599),(1640,1139516820946329748),(1641,1108018014988288207),(1642,8523251547150365376687),(1643,9335065917328413089937),(1644,75564874335441879278280861),(1645,869295895434641574),(1646,68009752068147399820951688),(1647,107601666485341776270606372),(1648,6936818032816711508116),(1649,138552693170293),(1650,819750800968704151),(1651,9335160519309470924981),(1652,1139548160853319868),(1653,137454927274174),(1654,846777897163456533),(1655,139103724880047),(1656,16980566204),(1657,959382182505652377),(1658,11437373172956055117849),(1659,1044962121103302852),(1660,1022420481855627428),(1661,1022418282630906004),(1662,968391031027835033),(1663,1126035159524974767),(1664,1085498367449768112),(1665,1013430327111630998),(1666,299616552193145460409961259033),(1667,7932955736791659626649),(1668,8486371569251938271392),(1669,1080989266169765993),(1670,1085497268072390852),(1671,9076667382909313130665),(1672,1080963976730959895),(1673,16980123805),(1674,619042864433913429815664640134),(1675,9298023808193663434908),(1676,8449437547608159715461),(1677,137455463809135),(1678,8265100695865148883040),(1679,103371385356380809277882390),(1680,9335065917328345866399),(1681,950360688592978068),(1682,108203214782563847118823462),(1683,8523251547150365401238),(1684,1044962121102721159),(1685,123709488251030),(1687,1080943079768596521),(1688,7121271975400382390425),(1689,828762948898226326),(1690,14430150852),(1691,1139514621923090613),(1692,139104932839614),(1693,32644797613767974375989252),(1694,15369674962),(1695,810739199237718068),(1696,139101174472878),(1697,16980590653),(1698,954848893111279751),(1699,139103724880079),(1700,1135011022027219100),(1701,8449437547607555735699),(1702,135255903682739),(1703,9113650940298956841093),(1704,1085494518889906311),(1705,1108018014384013484),(1706,138554572218433),(1707,9297978755151536250903),(1708,1139540463466348708),(1709,828762948696899734),(1710,1035925232349929606),(1711,16712081623),(1712,139104999694510),(1713,1085491218543354009),(1714,125358553636981),(1715,1085497268139516080),(1716,1085497268071956649),(1717,76473634888614243275817118),(1718,767595366621258963607364214815),(1719,8560113493055814828164),(1720,7859141737249454235781),(1721,1080990362527146085),(1722,138553766912117),(1723,16175079631),(1724,7859141725702904266899),(1725,125356406153333),(1726,262463237855265752723526688774),(1727,1139542662422634706),(1728,8892371100948759969961),(1729,9076870068535266394247),(1730,869295894964854944),(1731,1139516820879122592),(1732,7047444454062500708488),(1733,1085497268139466928),(1734,139104731513022),(1735,9335079425378516115624),(1736,15101313231),(1737,84628054144112147782762501),(1738,15101255887),(1739,132506252460192),(1740,828750302635253896),(1741,123709689569415),(1742,1112492474403037348),(1743,93695551328666361425813529),(1744,10921269719486788083750),(1745,7859209275848755560580),(1746,139103120842942),(1747,7933059319581075726472),(1748,869298094457921700),(1749,9150589481488167305336),(1750,56830784658962734433899197080849817622),(1751,3088695),(1752,124809201172684),(1753,9224480049372071608498),(1754,139102650900639),(1755,14295908485),(1756,1031430429688012936),(1757,113944505517487427246546969),(1758,1135039063399170237),(1759,117112082702493),(1760,139103724642493),(1761,84628054238689389493559318),(1762,9076653869361651949734),(1763,886400735277397602011667947561),(1764,1013432525396541492),(1765,1139542662422634517),(1766,14430126287),(1767,2048738790276218430029222100934687),(1768,11363649245956354228265),(1769,93696104843578564000686087),(1770,9334921801040758481065),(1771,869298093987987615),(1772,132506050871471),(1773,7010591510957722427527),(1774,999895335282401430),(1775,139104396042430),(1776,93696104730988573316341785),(1777,123709756276891),(1778,262474118076930293647676858374),(1779,846844682201284956692020650015),(1780,14295908373),(1781,869298093987192865),(1782,14295474309),(1783,2924853),(1784,2454463750953957205016554089676868),(1785,16175079639),(1786,14430150863),(1787,139104932765880),(1788,127558852821199),(1789,869298093987979421),(1790,16711606425),(1791,137455128600798),(1792,117112149426308),(1793,119860996194508),(1794,130856984895678),(1795,123709488226464),(1796,132506252337342),(1797,136905372401833),(1798,106115020169376),(1799,1062975419496824969),(1800,1639378441399271473),(1801,14905446628856175190060),(1802,15972687935),(1803,959374484917608601),(1804,119989097627488584571437060),(1805,1135026966690889852),(1806,8560329682882506621097),(1807,1135030815786934396),(1808,1035947774888738918),(1809,8892330548760904376489),(1810,8818588628804915822788),(1811,869298644079050780),(1812,125908377288852),(1813,1071984270166999238),(1814,139104060186781),(1815,9298127387684947132540),(1816,828755250437603476),(1817,93696104699460627078701094),(1818,8892199938872743035039),(1819,8892344059559383851165),(1820,139104999710877),(1821,108203214755541699464142895),(1822,14430150789),(1823,1108003719927685270),(1824,9187325324955051303060),(1825,1085491218409136281),(1826,2040049),(1827,2474746160557239841457292338954259),(1828,93696104730988573517668377),(1829,15975272215088604815391),(1830,2040039),(1831,1139516819939516569),(1832,869283245211238428),(1833,1108007568553951367),(1834,981897982156111924),(1835,1080994217999245484),(1836,574473094121388438019575152694),(1837,1085493419445690537),(1838,15100797085),(1839,9335174023512625668244),(1840,13872496543862660726837),(1841,9224493565118823252174),(1842,13909236878833135034399),(1843,11363757332347545362452),(1844,11363865449525263376434),(1845,70124818773587398310961287),(1846,117112082505881),(1847,118211795460249),(1848,1085495067438252168),(1849,6937351642940008283642415571984406),(1850,124825059259460919809728537),(1851,58337386136381010359820311),(1852,84628054238688839737745430),(1853,15235457229),(1854,14899724399),(1855,1468229559052197894),(1856,684615317376630808),(1857,2454463750953809558968432324689940),(1858,13909376486572957155350),(1859,132506050748575),(1860,1139543211775533215),(1861,1139543209158287532),(1862,107598678076772488547999780),(1863,9335137994714465509540),(1864,107598678058758090038738980),(1865,1085497267669303465),(1866,1085468676608802961),(1867,12751593567),(1868,132503634845865),(1869,1130538761300140182),(1870,8892168405978568753288),(1871,84628054391823321830498329),(1872,1139516819939524761),(1873,596756620472179851530843201705),(1874,20106967047813607907317098882370052116),(1875,1139516820879048857),(1876,1013398437112578076),(1877,9224480048821309071494),(1878,76473634897635738060832926),(1879,1004414879975858240),(1880,557140423188953901275286790280),(1881,1008928925768999008),(1882,1085498366040080553),(1883,1085498367180931241),(1884,554659404806723919120503537800),(1885,9334921800491069735086),(1886,106115691372716),(1887,8523251547150365376681),(1888,8523265057398753271955),(1889,55617081744409742328144007),(1890,4706083587042524787242653369860265),(1891,9150409306713055330424),(1892,1013422629388877957),(1893,72846340947958439605567645),(1894,574473699359187614263772512390),(1895,9335097462319832473769),(1896,9150301217023463555192),(1897,72846340749790159054110855),(1898,84628054391824421409202196),(1899,9150598493085333971064),(1900,8892393607403165581487),(1901,1117015316825890936),(1902,93091567993669817861308421),(1903,1035937327917416615),(1904,6936804533563708219540),(1905,8892344067255428309161),(1906,1860050971695439894),(1907,1085493419378598057),(1908,1117016417612955768),(1909,76171219011325635698483372),(1910,139103724904607),(1911,8560325195776425787526),(1912,11400484171913575448596),(1913,9297983259302731743356),(1914,72846340956977184403488902),(1915,132506252320928),(1916,1085497268139303088),(1917,84628054391829918900232212),(1918,126456051982423),(1919,1004414877761208344),(1920,76473708436881611491377176),(1921,9150404802561591402519),(1924,139103724363933),(1925,76473708499910564254572631),(1926,76473450488728050480898217),(1927,626462344531041783860570128438),(1928,15200513451097743081492),(1929,1004414879304769590),(1930,139104999555229),(1931,16846364904),(1932,8301989709553689952415),(1933,139103590424767),(1934,9335178536459175706817),(1935,139104731390142),(1936,4990042273254063605149242020479144),(1937,16712122597),(1938,8560329705972452130985),(1939,574473094822490829554969542788),(1940,1139543212782264511),(1941,626473226634328275044904861855),(1942,8301904120267162320926),(1943,1085495069048955056),(1944,139104396042433),(1945,74357498236005667501695111),(1946,1139543212245393596),(1947,8412724196295184293984),(1948,8523251548799699968166),(1949,70124818818631641123307656),(1950,139104395690158),(1951,76473044462186296874180710),(1952,139104395575453),(1953,1139543209829400759),(1954,9335137974922719461557),(1955,626470506219192748800744390686),(1956,5132063720827337444153762886623282),(1957,1265544484197007380),(1959,1139543209560957085),(1960,8621046651157975999391358970568708),(1961,472912742265432008751646507028),(1962,9335169506167089258616),(1965,15237402452140222750751),(1966,9335160518762198188206),(1967,139105000005837),(1968,84628054391816724827807751),(1969,1139548160786202833),(1970,7084410015749225414812),(1971,8707894651363545030829),(1972,93091568025196665124528169),(1973,8437739917780722073242583626604582),(1974,2231322579062277784231813463719958),(1975,1130507972356915350),(1976,1044949476048052359),(1977,93998336375069806460190758),(1978,139104395649205),(1979,1139543211976859807),(1980,84628054292730935486103572),(1981,1139543212379906223),(1982,42041825433741201967518567135987351708),(1984,1035953269896061033),(1985,1080956277666685031),(1986,1044958821762605192),(1987,1022421581367271574),(1988,824253301151441046),(1989,1080990369707925609),(1990,16980402364),(1991,131956428709953),(1992,1080987620594008268),(1993,2393557092557860895839029645484052),(1994,1139542662422683852),(1995,117111143047301),(1997,1139547609218162871),(1998,16980435137),(1999,1044961022799683717),(2000,1116958684728524830),(2001,9076653868810755031091),(2002,127008962683044),(2003,64383048337723666600181892),(2004,5132058764535590465852076123717784),(2005,76473007658783889857642628),(2006,74961259836229473207877752),(2007,6937351643846813355839427004743687),(2008,103370942634526338850676758),(2009,7221300425027028199148617258672169),(2010,11363649245956488470569),(2011,337597993417555398603645537157751930953759),(2013,9335178528210287927463),(2014,9150657029434189799544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728368 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ecc7b18c5316f5 0x14342a085908c7f 0x122c31f84cd0de2 0xf9453e8085045a) (w 0x18ec5738a671432 0xdb45a6448b830a 0x104c1c38591870a 0x9ec374853b16e2)) (q (w 0x2024257824d056a 0x1e8449b8bdb1286 0x18fe3b9877f0d56 0x19265278d1110c5) (w 0x192233cc59d0b55 0x277475686110f2a 0x2c42324c63b0b6a 0x7b431b87ad0dfe))) (q (q (w 0xda413c83b10242 0x192410c8ea7149e 0x3c6c20784cd0cf2 0x224446a863f1596) (w 0x1aac3d08943126e 0x2b520f6c7730efe 0x2b9c53381ed1f3a 0x2b9a0f6c1850916)) (q (w 0x40c492440f8fda 0x7b620781ec8917 0xf347ae81e5178d 0x11dc3ca8d8715ca) (w 0x192613c88c48c6f 0xda413c880b02e1 0x104c78746f18266 0x2c1c3448389012e)))) (q (q (q (w 0x2efc57b88d50b92 0x20cc4188f831ae6 0x4b43088e9f1a0a 0x3d43b9877f0b6a) (w 0x2d3a405cad51336 0x2eac67a83b10846 0x20cc4188bbf15ee 0x1dfc099836902e2)) (q (w 0x240c3e1486381ea 0x24e437486ff1012 0x3e0c7308b111286 0x293c31b8b091432) (w 0x2b5440589dd10c6 0x3d456d877f0702 0x299c68989bd0412 0x2b9c5338f9d1336))) (q (q (w 0x7b60c2840f03da 0x5a4244829f12fd 0x934189851a881f 0x2f742e18acd09ba) (w 0x2234447890d11b6 0x103c50d82790762 0x2b5c1c083690276 0xc4e4ef861113c6)) (q (w 0x243462380f90b31 0x222c4468bbf0fea 0x1fd4016440f86d2 0x3e436d89891106) (w 0x103c6e989f30fee 0xda412686a90cba 0x2cf4566402d84f2 0xc4c7808a1b005a))))) (q (q (q (q (w 0x2a340b489e714a2 0x26fc24489e315ae 0x108c1c443139a26 0x117422d873f10da) (w 0x2efc46a8e750b8a 0xda474f88331062 0x22d231bc12d01ea 0x1f0e3ca8b2d08e2)) (q (w 0x95a405c6110c6d 0xe140dd8779004a 0xb341fd83ff0712 0xec418c880b08c6) (w 0x20fc5df8af719ea 0x1bc40b888331062 0x1f0c528813306d2 0xc4c4ce80f50412))) (q (q (w 0x2564426889b119a 0x1fbc4df895512a6 0x6143df84891a26 0x278c56b8adf03da) (w 0x236c5c68efa804b 0x226473a888f1062 0xda4099861108b2 0x2b342668e8e8377)) (q (w 0xe241c28779048a 0x1bc44198a1b177e 0xda409980f51ef2 0x121437c8fbc84af) (w 0x26fc7a08b110e32 0x350c0dd89df04ae 0x2c7a108c2110f66 0x3a7c7c98833177e)))) (q (q (q (w 0x3cc4012425781ea 0x95c4df402583da 0x3c2c7aa8f4f13be 0x21c41088a51165a) (w 0x8464f18ad714d2 0x286c25b85991599 0xe1c39480eb0052 0x236c2e2873f0712)) (q (w 0x223c5df87f5121a 0x4ec120888b111a 0x350c31d86110406 0x95e1b483a30f66) (w 0xc4e1d1863b0e51 0x1d7438b85f914ad 0x21c43d98d8d0fc2 0x100c16c88c687ff))) (q (q (w 0x123c2de82ef125a 0x6441ff8453075e 0x22a445081bf037a 0x22145df8af7100e) (w 0x2b7c3df838910fa 0x278c56b87b31a86 0x224c6c6419186d2 0xbbe2428d6085b3)) (q (w 0x19740c880eb05b2 0x18f459e8acd0ef2 0x3b6c3d983130c16 0x8444ce825713be) (w 0x21c40c28ad713c6 0x94534820d03da 0xda43d98d431e92 0x2c020c8c1ed15ae)))))) (q (q (q (q (q (w 0x26fc7368f410e32 0x95c4ef8edb0322 0x278c56b8a6910e2 0x7b40128211133a) (w 0x6045d94191830a 0x11f42d68a6f06ce 0x167433c8b551b6e 0x3d543ca8ad71d5a)) (q (w 0x1ecc6b0420d90e2 0x8ec50d820d04af 0x29445968f4f194a 0x16d4108899d0322) (w 0x7b41c081850c76 0x6463d980251a86 0x1e1c0dd82b11339 0x37fc76d89df0406))) (q (q (w 0x95a0ddc8710f66 0x6ec52882038902 0x9453481911bbe 0x3d1a012c1ed030a) (w 0xec420986890b92 0x2efc57b88d51756 0x20cc41886a50d4e 0x3d410481711d06)) (q (w 0xecc1b487730efe 0xe0c74141918746 0x26d437486a7056a 0x1ecc2098ce916e2) (w 0x11145d541bb8ee6 0x9441a9420d82e2 0xe1c370845b0423 0x22444048bdb1cea)))) (q (q (q (w 0x19747308943126e 0x3bc59e89b50d4e 0x7fc0dd820d01ee 0x6444dc89a10c22) (w 0x141b487730efe 0x8ee1d183b31a26 0x10547d7845d1bc9 0x235473a88c50846)) (q (w 0x3d4418820d15ee 0x26dc30881f91d3e 0xecc1b48ad113b2 0x8ee689823b0746) (w 0x26847308daf012d 0x1dfc0c886ab04f2 0x34144db419186d2 0x8ec0c88ba513b2))) (q (q (w 0x27d20c8cd130ee6 0x231449c85c30d12 0x8ee43e8bbf11aa 0x1d74158cde91755) (w 0x104c2208aef116a 0xb664ca823b165a 0x1aac13c89f70f41 0x184409d82d88627)) (q (w 0x2b1a0c8c19112fa 0x104c5688ce90d4e 0x824741820d10c6 0x4cc3b9877f01ea) (w 0x91436982c285b3 0x6ec0ba838700ca 0x9c4404883b0ee6 0x39844a188910762))))) (q (q (q (q (w 0xd6c59e89b50d4e 0xda4099877f1a26 0x350405a8b388377 0x7c410784a912ba) (w 0x22441d882710376 0x26d43538e611286 0xda43bf835b167a 0x2d609984771a26)) (q (w 0x1aac13c8e851cc1 0x2d44d241bb86d2 0x4cc16c89b70376 0x744689877f0f66) (w 0x1c646a08b2c816b 0xb6477f87e085b3 0x21c40c88477016a 0x15ac76180b8816b))) (q (q (w 0x1c6419a82450fc2 0x12942098d41070e 0x2314587827108a6 0xda44a189371122) (w 0x29f4116835b0276 0x3ca4252419187ca 0x13fc16443ff96e2 0x91439b875d0b5e)) (q (w 0xe1c38c8a3f01d6 0x104c6a084951756 0x6444fa86a507fe 0x1dcc1f2835b14fa) (w 0x12dc508440386d2 0x200450a886b04a2 0x1adc13c827d08b6 0x23545ed88c5161e)))) (q (q (q (w 0x1e844a189371122 0xe8c00287730efe 0x12dc7c0447d8276 0x3ac07880f908fa) (w 0x100c41e8bab070e 0x1dcc308813b0476 0x104c15840f186d2 0x1cc437989d688fb)) (q (w 0x24e44fa86a50d4e 0x1c643ae847d177e 0xffc6a08495116a 0x11f61f2835b14fa) (w 0x105467482cf13ad 0x12da20ac4130846 0x37445d589d701d6 0x24dc4048bdb082a))) (q (q (w 0x271435587a11286 0x1dfc3d980f108fa 0x2e2078c3690ee6 0xcd4352856b1cd6) (w 0x1c6413889f50fc2 0x350424a88c51272 0xffc43e8bbf045a 0xf941ad840314fa)) (q (w 0x33a46238ac48173 0xcd656884131afa 0x2eac1c380f90005 0x9cc22d83351ba2) (w 0x23145878dd3128a 0x24dc448880911aa 0x284c79f87a11286 0x1f8c4ec86110172))))))) (q (q (q (q (q (q (w 0x1dfc3d980f115a2 0xe8c00283690ee6 0x2e418989a48007 0x26dc4d086110276) (w 0x344c3b9877f0006 0x2cb45c887e08007 0x21c447480b98c5e 0xa0a078c4770cf6)) (q (w 0x3774075862f096e 0x2cb42098d411756 0x11dc33d88710c7e 0x22441d881211012) (w 0x1dcc35587a11286 0x3e61b482790efe 0x3c407c80b91c41 0x19ec10c88711c9e))) (q (q (w 0xe05a800308ee 0x3ac46a8fb10b59 0x1dfc7308e83126e 0x3ac10640b58ee6) (w 0x297c67484b70826 0x18440ff80b50d4e 0x180c43d40b98276 0x297c32586670cda)) (q (w 0x7e426084cd0ae2 0x1b4c4d485090a16 0x164c2ca8e6d010a 0x171426d84dd0d16) (w 0x235446288fb0b86 0x24e449b89411206 0x143bf87bf0f42 0x3c609d86110746)))) (q (q (q (w 0x12dc20980eb1755 0x3e63538a5f19d2 0x3c449b86491409 0x2e44c380f90f42) (w 0x1dfc308813b0476 0x6a422640b98ee6 0x1d742fc8a930f9e 0x3c5433d87df0372)) (q (w 0x1ecc4388eaf1d0e 0x3abc7438d6101e3 0xc53080b91396 0xe43887b30702) (w 0x1e544c280f5134d 0x2e620988b50712 0x78c5b38d05134d 0x1dcc3d985b507fe))) (q (q (w 0x261207cc35b053e 0x2e44798b07025a 0x11046a08aef0e32 0x24dc40488d501f2) (w 0x1dcc3bf87a11286 0x1c645f18e5881f3 0x1a943538f0f1a82 0xe042da80f906b6)) (q (w 0x2c1c1d9898481f3 0x2bbc38c80b911e6 0x250c40484411a82 0x1e84596893711aa) (w 0x2e668987730efe 0x2e435586a71681 0x344c3df861101f2 0x1e5445a8b2c8173))))) (q (q (q (q (w 0x2e605c84651392 0x291c37484c1103d 0x240c59e8b110b56 0x18e207cc7a11272) (w 0x5fc5d141a99606 0x2cf46db85ad04de 0x11046a088b50eba 0xf9453e83ff092a)) (q (w 0x1d7407c41e386b6 0x3e62208aef116a 0x8ee374824d0569 0x3e46748b71148e) (w 0x279c0f18a030d56 0x1dfc3d983810172 0x1f0c52440b98ee6 0x3c4a05cc0030172))) (q (q (w 0x350445a8e870f2a 0x2e44388b2d08ee 0x1a9c59f40b98006 0x7fc05a40f98f7e) (w 0x3e2205ac611025a 0x19e45498db714de 0x358475643138b3a 0x281219ac7950f66)) (q (w 0xc4c59f84c1095e 0xcd2189c7bf0cf2 0x261c1898ead0902 0x16d44e580f9016a) (w 0x28ec3ca8a610c76 0x3c205ac0030172 0x2e451d80b50906 0x2812001c3810006)))) (q (q (q (w 0x1a9417e86a11f76 0x24dc2e189f509b6 0x4ec4478af711b6 0x377c2298381161e) (w 0x21c475789cb0c12 0x1c443d98dff1e62 0x80c51d40b58006 0xc6ef8f31016a)) (q (w 0x7b40c280250fda 0xd6c1f284a48007 0x23546588388804b 0x5c44198831177e) (w 0xda4099820901ea 0x2c1c39f8388816b 0x20c45df88d50b8a 0xeea05cc1711066))) (q (q (w 0x27d2078c75d0ed6 0x37a474140f99cca 0xbf609d864883db 0x37c2189c1330375) (w 0x28b432e86e90982 0x2b4c58885ab1af6 0x2bbc45a875d167a 0x1efc21e8441145e)) (q (w 0x3ac74143359e62 0x1dfc19a8b2c87ff 0xcd45a38a34866b 0x129219ac003030a) (w 0x261a201c35b07b2 0x1d7459785ad07fe 0x1c6409d877f1896 0x30244e586a70ee2)))))) (q (q (q (q (q (w 0x224446a8e72882b 0x1dfc3d08943126e 0x1a9c20a84530847 0x26a40fc86110ee2) (w 0x28844e5813b12a2 0x10563df8b3f14ce 0x11963b886ad0845 0x28840b88b2f1d01)) (q (w 0x23d40ee864b036e 0x237446a883b1092 0x136c3b385710b86 0x1aec649869d0e6e) (w 0xca452f8465140a 0x377c7bd84530646 0x1c6420a8a610f22 0x7643df84351812))) (q (q (w 0x26a40fc861114ce 0x272c09d8a2112a2 0x3a2c51d41b7965a 0x288453381d9036e) (w 0x1fb40018185066a 0x2f0460687a0836f 0x11f60998c2e882b 0x12061ec82590731)) (q (w 0x100c79584690eca 0x121621e835b07b2 0x299c4388eaf1d11 0x1fb40db83351442) (w 0x207420241b78006 0x6542ac80490156 0xd040ee81e10b86 0x223c247884711b6)))) (q (q (q (w 0x9e417e893d114e 0x379a024c4590276 0x2cba055caf711aa 0xcd62b2820b0ece) (w 0x295c202c59d165d 0x37fc0ec8871066a 0xcd66ef83290f66 0xcd411c858d005d)) (q (w 0xcbc247834112ee 0x12456b8ddf0646 0x104c21a8c09061e 0x7e43088adf0c76) (w 0x7644388951137e 0x286c05588a708b2 0x277c7ba8a5114d2 0x3b4a017ca37165a))) (q (q (w 0x35c454780730da6 0x3024597876b0b3e 0x12651b829f1692 0x2c0452b85611d69) (w 0x3bec07585ad0b3a 0x1244ce8e751062 0x3dd4528845910e2 0xbc38c84351d32)) (q (w 0x30244ef861114d2 0x6145a38b2d146e 0x2b9c0db8003146e 0x1c4063402f836e) (w 0x1be03780b28093 0x2b9c4388edb1d11 0xbc00181b7146e 0x110457788b48007))))) (q (q (q (q (w 0x2ae43e8dd0805f 0x1db20dbc6cf0f45 0x198422682398812 0x3ab42ce8b3d1526) (w 0xa19ac7b31bbe 0x3c5419a44b79c8a 0x1ecc62587190f9e 0x16f63648bca8ab3)) (q (w 0x180e4d280b51301 0x18f64db80b51329 0x34e430785bd16f5 0x19263d9863b0b6a) (w 0x95e324847504ad 0x1b3e09d813312f9 0xdfa1f3c3e7166d 0x16c47be8409020e))) (q (q (w 0x19cc33a86b10eda 0x2c443c483ed179a 0xa339c7b30f9e 0x1e8a324c4b70c92) (w 0x19d42d946b18d96 0x1134307810d16f6 0x2c443e784071ad6 0x121a226c7b31526)) (q (w 0x1132243c2db05ba 0x18ec2da87a31bfa 0x12dc00182570f12 0xe8c225444d8c92) (w 0x14843078d6b1cc6 0x101c3c487b30c76 0x1e1c60a8cf48897 0x18443398a4f0b26)))) (q (q (q (w 0x11344cd812d08a6 0x3d942258b7b13ba 0x95c3248a930f9e 0x12dc2da8003030a) (w 0x19245498abd0f66 0x5c43a48bc2889b 0x2e62098c4f0172 0x3d9422586b116f5)) (q (w 0x1ecc2da8a930f9e 0xc12b86490f12 0x12dc51a844d096e 0x1e240178b2c84af) (w 0xb9c25e82388897 0x198400b8011002a 0x34e46ef867b0c5e 0x35843c488730f66))) (q (q (w 0x1ecc59e8a930f9e 0xc3c4887310e2 0x2314055423984ae 0x2d413c8133136a) (w 0x266c52783690c06 0x2ac31e8a488157 0x104c6898f9d1dfa 0x1e2413287a7165a)) (q (w 0x16c2055cd390c12 0x4400a84bd0236 0x2d637f84d7002e 0x1db42d880dd06fd) (w 0x2d41f380aa81bb 0x3c7c1328d131622 0x11dc69c862f0f12 0x310405c40ab946a)))))))) (q (q (q (q (q (q (q (w 0x9963d982ee8173 0x1f3c6528e4d1eb9 0x2ac3c482650f66 0x8e40c2800304ae) (w 0x293c0f3872c85df 0xe1c28d80eb06ce 0x24044048bdb070a 0x2b541968e8d120e)) (q (w 0x9341778f091e2a 0x1f3c20986e90ef2 0x152c625870d0f66 0x18bc3d686ff1596) (w 0x1e241328f1f1a72 0xc12b8a191622 0x4cc05c42ef8472 0x32947ae86bf149e))) (q (q (w 0x34e43048a350f12 0x3bc07b82108173 0xe241c386df0802 0x2244404889519ea) (w 0x164c2e288dd11ae 0x293c06e83690266 0x1e0c51a8779000a 0x45429140dd8cba)) (q (w 0x3c6ed8c5f03ce 0x198418780dd07aa 0x3c2421b8f1515aa 0xbbc5ce899b0172) (w 0x151c37f854b1596 0x3c7c304862f0f5a 0x1f3c20982651a72 0x1e243d98a931622)))) (q (q (q (w 0xc12b80ab146a 0x311a055c239030a 0x241c430880903be 0x1aa41268d3b1d1a) (w 0x2e613c83690ef2 0x37641888d5160d 0x3d41048ef1188d 0x8464048dd083cf)) (q (w 0x3c4211ccf4b02ed 0x1ed426b4257918a 0x3dca177c8f7197e 0xdfe62183b10ea2) (w 0x293a1eace4d15a9 0xf8c27144018f4e 0x2d443aa837e886f 0xeac2f7851a86ff))) (q (q (w 0x34e440784530e1a 0x372c0b8444d84f2 0x113430488c51062 0x310413c81331596) (w 0x61400180ab12a2 0xc3c487a30d92 0x10dc4cd80e51432 0xc1ea80ab0006)) (q (w 0x61445b8a4e830b 0x206c25b80ab0006 0x2912001c0ab0006 0x2ae401780b90f2a) (w 0x2e1c5158a0f156e 0x2c4459686e9093e 0x127c5c340ab9e62 0x11363ac87cf030b))))) (q (q (q (q (w 0x291225bc0f50d79 0x2ae44d9802d1e86 0x28ac53a8a0f156e 0x46a271c95912aa) (w 0x8c430d8603802e 0x1c642558db70fc2 0x350457786910eba 0x344c438894b005e)) (q (w 0x10c458886fb1aee 0x344c4f184e3165a 0x1fc459e80ab1e62 0x2ae24480030f7e) (w 0x16aa271c0110c05 0x37bc1c246038ec6 0x1a0c4b985b08c7b 0x35043488ed88c93))) (q (q (w 0x2af42ac44318862 0x156643887951346 0x2bdc132824113a9 0xe1c55c887d1bbe) (w 0x156452283690172 0x16d45498b110dd2 0x104c515824d14ba 0x1f3c0018a2b0ee6)) (q (w 0xc3d98a0f156e 0x2ac0018ac1167a 0x99630d8b348157 0x16aa339c61b1bfd) (w 0x5c25c86b1897a 0x9946bb80150022 0x2ae0558b110df2 0x1afe47b87631a79)))) (q (q (q (w 0x178c103813303d9 0x25444d98b2f1322 0x291456087710efe 0x7b60ec871911e6) (w 0x2644481811318e9 0x197413c86c31ed6 0x82c09d8ab90846 0x1594229832913aa)) (q (w 0x312c4398b970c12 0x1d743b3859d1602 0x1dc458886e903da 0x291421a8ac110e2) (w 0x764604871911e6 0x82e09d846483db 0x2d1c52e81ed1659 0x2b0455b8f37141e))) (q (q (w 0x2bc20f6c0ab0006 0x2cf40f646cb8226 0x16b40f883fe83db 0x1b7e2f18ea487ff) (w 0x1bc657b8d9f15ad 0x252a394cb470155 0x994498472d8226 0x2ac39688711aee)) (q (w 0x994474474983da 0x3a0a3e1c8711aee 0xa0c10387710d5a 0x6ac54081b90032) (w 0x21c44a88f771aee 0x32a44a580eb0212 0xeca141c16907ea 0x1f0c7ba82831eee)))))) (q (q (q (q (q (w 0x2e1a141c5e30efe 0x19c41dc47c383e2 0xa0c3a446719ede 0xa0e39480ab03da) (w 0x1d262d6876b11d9 0xd3403880b1018d 0x2dbc76b82350163 0x1f8e2c485ab0072)) (q (w 0x2dc024c34d0091 0x28476b8a57046a 0x1d8c2ce87cb0df2 0x16245c38b350fc6) (w 0x1d240848119151e 0x25440ec8c3107ea 0x15ac02440b78e5a 0x26b43138039046a))) (q (q (w 0x15f42d982bd0c9e 0x16743e586f914ae 0x30c44a885ad0ec6 0x7b4394872d03b2) (w 0x2cd201cc2830156 0x19c2024cb870fc6 0x2ca23fc47f1d8e 0xd3403887cb0df2)) (q (w 0x12411a87630b3a 0xa4423f8589170e 0xe40848119151e 0xa0c618872d016e) (w 0x7b40ec89510e52 0x1c6a01cc6bf0156 0x3cf2024cb970da6 0x224c01740ab9a82)))) (q (q (q (w 0xda452240b3965a 0x2ddc20988f312c2 0xb6c7988b2d0e32 0x178c05980eb0156) (w 0x1dfc51581e31322 0x1bc49940b39582 0x42408c8b970afe 0x33443da82370df2)) (q (w 0x12145d38b830fa2 0x254421e83d90566 0xd6c05582db0166 0x2ce23b867a80df) (w 0x4cc67a8deb1d05 0x178c73089431122 0x1bc01c40b78efe 0xa1c25e406f8006))) (q (q (w 0x329474e8e6d04aa 0x224a0f1c08505c2 0x744638833501d6 0x1ecc3e784130b6a) (w 0x16743178be083db 0x7b44ea867b172e 0x304c6b082e70816 0x2914659826f03c6)) (q (w 0x1dc42da8a2b0ab2 0x2a4c4388a5d156e 0x1220f1c7b30f9e 0x30c41a38b2f0b3a) (w 0x1264388a9303c6 0x3d044ea889310e5 0x3d444889b31132 0x1e844b0894301d6))))) (q (q (q (q (w 0x2b044c88ab70ee2 0xda43d987cf0826 0xca43d241e39456 0x2ddc6ef8d610646) (w 0x29141f881e30d4a 0x1ecc52e8ac10ab2 0x2c020f1cb111526 0x23542d685931a3e)) (q (w 0x1e84741893701d6 0x27c20f6c5e30efe 0x324c79284f10ece 0x4cc0f686a516ee) (w 0x1c6410388f3148a 0x254461884351366 0x16d454987cf03c6 0x1ecc55b87710efe))) (q (q (w 0x2b0452e89910bc6 0x2b0401c806f0092 0x26ac17340498006 0x1d843db8ecf1d32) (w 0x3a62037c6c70de6 0x1cbc39889cd080e 0xbbc0378ce90e2e 0x124037c6f30d8e)) (q (w 0x178c31b40498072 0x6449589cf11ca 0x24c472a8011002e 0x182430d86291516) (w 0x1c6423a87950fc2 0x2e7c6898b2d005e 0x2ac3bf843310e2 0x7b623a8e0483c7)))) (q (q (q (w 0x1fc44ac8ee303c5 0xd6c24480030f7e 0x8845c341e38156 0xbbe07a8baa8507) (w 0xb6c1ad86d31d89 0xe40f18048866b 0x295c30d87e083c7 0x2ac438871908ea)) (q (w 0x78c055835b1dc6 0x368a0f1c0490072 0x1b921f8c94b1516 0x131c1f8447f90e2) (w 0x11fc6b18e431966 0x333c40043f1966a 0x138a23fc0ef01ee 0x2cb44a5861b038a))) (q (q (w 0x5a45c38b3510e2 0x1c6475b43f187e2 0xfc40ec8c31068e 0x115423f886a87e3) (w 0x1064741817508ae 0x22441b4813319ea 0x23544a188091076 0x11fe3bf87a1126e)) (q (w 0xd745dc8c130469 0x159475b8d63068e 0x2e1c59a86270ad2 0xe402481e307e2) (w 0x126099837e8073 0x78e01c8003157d 0x3e7412682b515a9 0x2c443748a191596))))))) (q (q (q (q (q (q (w 0x266a1a3cb47146a 0x3d8c64283470bc6 0x3ecc56543478f66 0x24e440489031432) (w 0x342c3b987a11286 0xfc65c78bb486ff 0x9e474189f31699 0x9ec4a188910266)) (q (w 0x1dc43d0893717b6 0x1c3416f44858efe 0x293c17188f313fe 0x197415a8667090a) (w 0x24e448189431076 0x1dc43d0893717b6 0x114c23242df8efe 0x33ac304812d149e))) (q (q (w 0x1c7c67789dd11e6 0x81c16f8ad51dda 0x30c415c83f11336 0x28d450c8a671596) (w 0x2dec2988d0b1526 0x104c1a3837f0f66 0x78c58886e9165a 0x2ed215cc0390efe)) (q (w 0x13c425e42df8226 0x266c088817f0a0a 0x32947b28f5d0b3e 0x266a1bfc75d038a) (w 0x2ed42d5837f05be 0xd1c15c85e30cb2 0xe45bd8f630a8e 0x2a4c5968b110f66)))) (q (q (q (w 0x5c35842b983c6 0x186c54584d70022 0xd1e58886ff0bee 0x34f21bfc2790091) (w 0x12163d683f18b3a 0x2c4415c84e38dfe 0x178c18945598072 0x1c0456a8a350627)) (q (w 0x15fe3bf8a191336 0x35040f6c72103d9 0x2cbc7b24637965a 0x8942b189cd1602) (w 0x158e31282bd0c9e 0x30243908b011a79 0x158c3128d470afe 0xe45968a930c6e))) (q (q (w 0xae615c855903c6 0x1ecc64283471ec5 0x3ac40298164868f 0x34843ca800f18be) (w 0x26f41778a348ab3 0x1dfc3d089431012 0x35ec59684131a26 0x14622b1c5e3168e)) (q (w 0x94c11f866702ce 0x29943a9875506da 0x3d46828961070a 0x24e448189431012) (w 0x178c730893711aa 0x156457241678efe 0x151c5498d87079a 0x198458887b316f6))))) (q (q (q (q (w 0x59c4d3423f9f3a 0x16d47ce823f1492 0x104c58886e91a26 0x14c45a38d7b165a) (w 0x266c2b187b316f6 0x16d42b1823f143e 0x3e2a0b3c99b168e 0x2d20b3c1671f3a)) (q (w 0x2d1c1a3816707e2 0xe40018b111a26 0x78c31b82b903c6 0xa3c1b282be82cf) (w 0x604652826f1efa 0x5fc3ae84bd045e 0x196408681110206 0x2cb45f28bb51afe))) (q (q (w 0x2ecc3d98f631526 0x4340bc81811eca 0xb7c63e8bb50cb2 0x1ecc7b18a93165a) (w 0x164c68f8d8c845f 0x114c07585b10eba 0x178c3bf8cf51756 0x250c40488910266)) (q (w 0x1e8451a893711aa 0x2cb4209877f1af6 0x2c443d98b7b0a8e 0xae4117899b0bc6) (w 0x8fe01c816703c6 0x1dc41038dcb1d05 0x1dfc5338acb137a 0x8fc4a881330bc6)))) (q (q (q (w 0x78c15c822f1336 0x16c211fc03902ce 0x363407586091f62 0x1e5455e812d01b6) (w 0x2a4c5338a4f05c6 0x2c443d98b7b0a8e 0x1e8449b88d5047e 0x266c2f1877f1af6)) (q (w 0x59c0f182b9045e 0xf1c69b41678072 0xae411f8167149e 0x39f20b3c039165a) (w 0x24dc6dd877b08a6 0x138c0b3422f8266 0x36420b3c0391622 0x78c0b3823f8c4a))) (q (q (w 0x1dc0408e0082cf 0x3d8c2a3850d1afe 0x1a9458887b316f6 0xb8e3128f9085bf) (w 0x1bfc1718d910909 0xae4588816705be 0x1f820b3c1e30072 0x36408d41e38e46)) (q (w 0x120438387d08573 0xb7e5bd8765087a 0x2b9a1a3c5810c9d 0xdfa01cc03902ce) (w 0x391455f41678f06 0xe001803906cb 0x16b21bfc6d51795 0x19d430144859cbe)))))) (q (q (q (q (q (w 0x2ff2271c7d10f9e 0x12f205ac4d7016a 0x31743b18f5f002a 0x135c05a85ab04aa) (w 0x1f3c2718f16816b 0x11340c083ec89c7 0x2dbc43b8b7b170e 0x1d643ae878f0b5a)) (q (w 0x13f4301444d9bee 0x156665e865916f6 0x2b5451a80b91595 0x1f443748a19149e) (w 0x39343d383dd093e 0x6dc6fb87a30ab2 0x32947ae43dd889a 0x2cb454981c51eca))) (q (q (w 0x1e8c2ac83dd1c9a 0xc22681b7176a 0x31c11a41c58072 0x12e400a86270ad6) (w 0x1404180830b0c9e 0x2dbc2d5870709fa 0x1f443e787630f6a 0x254408483930232)) (q (w 0x15640c083dd038a 0x6dc5da8df70f46 0xdfc01c8003089a 0x1d7479140038072) (w 0xe01c80031a7a 0x2a8a01cc3cd01a1 0x186c6a941c58896 0x1be41848e03157a)))) (q (q (q (w 0x5043d987cf0f96 0x18946a343dd8f2a 0xd6c01780388897 0xda46e7444d8f2a) (w 0x235426d8dac8a03 0x9c441886a115ee 0x4cc3c3860702ea 0x158e0ec8c308ab3)) (q (w 0x203c6c687191ac1 0x1f2c37c8e030c36 0x15fe3d987890282 0xd6c3d986c71725) (w 0x1fb452c8aa11646 0x380a2d8c6630f7e 0x18242e146078c36 0x4cc49b822f11aa))) (q (q (w 0x218413c82e4845f 0x189e21e8f4485cb 0xf6c30486c31319 0x289c36c86270fc2) (w 0x2f6c28d870d05ca 0x2a740d68943126e 0x282c54c86ad1aca 0x18de0018f311536)) (q (w 0x29040ce863f144d 0x2a847988a9b0c6e 0x2a645058a970bbe 0x714550419d8006) (w 0x2a820cec003033a 0xc0ce863f967a 0x199e6318bca833b 0x19c652c87ed1546))))) (q (q (q (q (w 0x6760018a97033a 0x393c4e886110321 0x29045cf8a27152e 0x2024001819d089a) (w 0x31fc4b041919286 0x205a33ac4130886 0x1941618eb9007e 0x26bc0ba810f044e)) (q (w 0x2dc25480f503e2 0x136c22982710cea 0x4cc1178cf50762 0x224441d8191131a) (w 0xda435389f51286 0x289c52080091536 0x1134369835b1e62 0x177c6b28aa1173e))) (q (q (w 0x67454b8aa30efe 0x6741f380031532 0x16c41f38aa2816f 0x6740018a97016e) (w 0x2de0018a970ce2 0x32244d7802d144d 0x18dc2f1898d153e 0x1dfc54c8a0b14da)) (q (w 0xc7988a9b038a 0x12243f8895912aa 0xb605b863b0f7e 0x186c3e886f91c05) (w 0x1e545258ae5005e 0x2dc001802d1482 0x43e219898c805b 0x3cd4371834b1a81)))) (q (q (q (w 0xc55080b7005a 0x106c22c8500805b 0x2a7c5f289af13a2 0x296455085891416) (w 0x64605b8003005a 0x6b424682111285 0x6444c685e308fe 0x296454e8a6d06d2)) (q (w 0xc50586ad005a 0xcf437782fa8323 0x2034048824f083e 0x1c3c49088650fee) (w 0x65c0c98195063e 0x1e842db81dd03c2 0x9ec28d85ed015a 0x2bdc4868847126e))) (q (q (w 0x24f4445888d111e 0x7dc356878704f2 0x181a048c4590276 0x1ae42258dff064e) (w 0x3ddc4e841978f66 0x26bc0cb8a9b0122 0x1ecc0c88a270892 0x2a745368d651542)) (q (w 0xb452c80b71416 0x2a82016c0031532 0x2a8c00180b70afe 0x2a82016c003005a) (w 0x2dc0168a4107ba 0xb6001863f0006 0x2461ad82d91d6d 0x193c6bb861b0021))))))))) (q (q (q (q (q (q (q (q (w 0x6462c48e4309b2 0x7f415e8f1913a1 0x26342f1847f03e2 0x2a6454e8a6d0322) (w 0x29643d985351aca 0xc05b802d0122 0x26341e98afe8323 0x1f447a789af1a0a)) (q (w 0x274430d8e030df2 0x29c55e81411b1a 0x16d40c88a410f2a 0x16245f780031aca) (w 0x29e01686d3016e 0x1c4430d8bad1c05 0x5063d9844b1bfe 0x141c0c8c4c111a1))) (q (q (w 0x1fcc0ba884b00ca 0x20ec48184db09c2 0x24e411780f301da 0x81c3d08e831286) (w 0xd44c685e30266 0x11241ee89af1482 0x197435380a7144e 0x24452c81411536)) (q (w 0x29b42da85890da6 0x2a64016829f016e 0x1ecc0018d650efe 0x2a8a01ac0031542) (w 0xb4001803506fe 0x3a5a001c0030c7e 0x664172402d88a6 0x167c5954035849a)))) (q (q (q (w 0x24665985ad030e 0x16cc0a481430971 0x3cba048ccb30122 0xd3417340a78d72) (w 0x3ce1048ed4816f 0x50623b82190951 0x1b2a0a1c3cf1a61 0x180c3e741499c2e)) (q (w 0x37442c88968832f 0x1a46304199849a 0x7160348d92833b 0x311a0f0c06918b1) (w 0x44424541f7969a 0x16cc537818a83fb 0x214366850c8423 0x4dc70c424f899a))) (q (q (w 0x3dc0778802826f 0x72e08b81ca85b3 0xc7e03b80811249 0xc9e21e8dd50805) (w 0x19921a6c6cd17fd 0x1a242e143dd84c2 0x297a20fc8d5118a 0x12f2224ca610d4e)) (q (w 0x119c79c444b8022 0x3d9c324444d9e76 0x11fe7968a0488cf 0x1702245c0f51411) (w 0xdc135448d8222 0x6962ce81a489b3 0x140628680570a05 0x3a0a29ac5e31da9))))) (q (q (q (q (w 0x13842e1457f81ea 0x165c4f441318262 0x4b40f981748b23 0xd661ac8c488b63) (w 0xa341e387991b89 0x311c6be8dd08c07 0x18de31085d28c0f 0x10a434d8c1d05cd)) (q (w 0x33ac3b087b90f76 0x18fe23887111236 0x1e6c64f87630c6d 0x19c603f89da8c93) (w 0x2cb233ac1191a31 0x166c2e9467b9a6e 0x23e04787a08d13 0x194235fc2731889))) (q (q (w 0x12342d5461d8c3a 0x14fc049448d8b66 0x1a6c03182988127 0x1d7c66c453f8d3a) (w 0xca466646cb8eb2 0x162469e8f628db3 0x3a0a371c59d0f6a 0x1b8c55046e58256)) (q (w 0x2f1a377c64f0b12 0x18c1e14701879a 0x1c6e30c86ee8e0f 0x9ba206c6fb0819) (w 0x1bee16382bf0cee 0xdf437d807702c9 0xa145e383bb1922 0x110424a84a11a82)))) (q (q (q (w 0x1bee5d387cf0f96 0xeec0b683671111 0x14be29782930242 0x17c469e86611f51) (w 0x1ac29786ef152a 0x2acc50680f50ee6 0x28a44d8896d131e 0x1e9c11981f1174e)) (q (w 0x1c6c11082310df6 0x350424a84410826 0x1e5400187b50f9e 0x1bee30d8caa8a5f) (w 0x1f3a390c7731a09 0x14be3da852f093e 0x1c6c54a86e30cb1 0x1ed471c80030a5e))) (q (q (w 0xc9c19a80aa8a5f 0x2e1467883ba866b 0x3af4252805106c6 0x19941ba843d04ce) (w 0xf141d483c519ae 0xb6c5b5829a80a3 0x168c0ac8a17077e 0xd8e1be80130f36)) (q (w 0x2ac413882d50155 0x216c0b682ab0242 0x3d410286bd1066 0x2acc4d882d58d5a) (w 0x2d847cd806b048e 0x263c506896d1552 0xc1b18a29152a 0x174a1b1ccd700a2)))))) (q (q (q (q (q (w 0x1af441943a989ce 0x38dc4d780f502da 0x335c4b5806b1542 0x57c4e881fb0d5a) (w 0x199666b896b0242 0x2a8471b84b7135d 0x3af225bc6ad10b6 0xee43b2849509be)) (q (w 0x2a841388915077e 0x1ab433284b70556 0x2e54035824d1546 0x282c54c8a270f36) (w 0xc54a898d12d6 0x3e9a25bccd700a2 0xb52332c59b1c7a 0x2acc4d88b6100d6))) (q (q (w 0x263c506896d1552 0x3e6c12386651452 0xc66b8363096e 0x325c25c424780a2) (w 0x38f41528511074e 0xb56297859b1a6a 0x25b43e7806b0a65 0x216c119849f0932)) (q (w 0x36423086bd057a 0x14bc2d68b6f01d6 0xf4455986ad1452 0x3e9a1b1c59f1552) (w 0x1f3c0cb8763099e 0xd8c558838d030a 0x28a44c78a0d16c2 0x1be4550418585aa)))) (q (q (q (w 0x380c65e849f0fa2 0x91c0c28a951b2a 0x616297800300a2 0x1f446ac844109b1) (w 0x160426486ff0a9a 0x65c6ca8e02832f 0xc0288a950a5e 0x175c58a4197830a)) (q (w 0x38f405a861f0d12 0x3eaa05ac79b0b36 0x36442b285611972 0x1d843b18466848f) (w 0x118437f87cb0fa2 0x65c05a824709ae 0xc2978051030a 0x2d40378ab080a3))) (q (q (w 0x144001852f07ba 0x14419a8ab080df 0xb7a05ac06f0006 0x61621e83271166) (w 0x187c24a88b3002d 0xdf40ac85d7077a 0x61465d8d870cca 0x1bc05a879b1a6a)) (q (w 0x1be02883cd0a5e 0x2d63e88f0d1541 0x5b40328bf51541 0xd9c1c488851072) (w 0xa145e383bb0242 0x2d420984951a82 0x1e6c513877301ea 0x361c0f88cbb135e))))) (q (q (q (q (w 0x2d61e68b951546 0x238c08e8159142d 0x1e6c65d80b506ea 0xf340378a95131a) (w 0x2aa2028c00300a2 0x187c1d4406f8de6 0x4760358496816b 0x283455986ad1551)) (q (w 0x12f42d58e02830b 0x5c00881978972 0x14bc51e8cbd057a 0x14602883cf0462) (w 0x3002123cdaf1821 0x30d41d542d58f26 0xcd63c9863685bf 0x4400a8017032d))) (q (q (w 0x381c6198b16832f 0x1c742798e2a86c7 0xbbe21382ee8753 0xf460ba801d02e1) (w 0x1e1c13f84e10091 0xf762f28aa28093 0x2f22220c2330195 0x3da2233ca4d00c6)) (q (w 0x33ec62b4497884a 0x11c349449f84d2 0x2fe05f8175008a 0x12de25d84bd0ba5) (w 0x38d226cc37b0d21 0x31b477044e18442 0x18ac72a452f87b2 0xc51445338c62)))) (q (q (q (w 0x175e35587a08acb 0x2efc4818c7b0db5 0x220a129c2530ef2 0x18de1b4887d1ea2) (w 0x301a332c62118cd 0x11dc1ac46bd8d92 0x2174314816486b3 0x394a36dc3751a66)) (q (w 0x1864729461f8c3e 0xb6c23a844e8dc7 0xa2c15f444f880e 0x163c53143c7878e) (w 0x1c8e08885ae8b1f 0xf141e0805f19b5 0x44c1cd472986ea 0x1cbe07787f68e5b))) (q (q (w 0xaf432c861b0a59 0x12145da47498ca6 0xabe32d82ae8ef7 0x196e13c865d13f1) (w 0x3e5a3d2c27918a1 0x18b425a47b7807e 0x3ce2f080f28c5b 0x1f2e50b837b05cd)) (q (w 0x16ba3f1cf331031 0xfc63c47f18076 0x38c2405c03b007f 0x1c2c749480f87be) (w 0x206632e8988902f 0x206e07a84270709 0x209240ec53b1699 0x1fec60148258b3e))))))) (q (q (q (q (q (q (w 0x13c40388506907f 0x212e26688249093 0x1392424c58d1091 0x1c07e44e58aaa) (w 0x333c0ba89e5040e 0x20a442a82810002 0xec42f18e13101a 0x4cc1d7845708aa)) (q (w 0x167c2d740018efe 0x1ff41b987f2800f 0xec207ec4c5115e 0xdce1b48279081e) (w 0x20620e3c3cf038d 0x186425a4457849a 0xf641ad82c08aab 0x1c8e26787228ffb))) (q (q (w 0x36f2289c59f0a25 0x11645874819887a 0x213637e8ef89053 0x216e37a86c70e71) (w 0xe9e1d384e70021 0x1d6c5b784cd0d79 0xccc05e46bd8eba 0x218e7228a348eb7)) (q (w 0x21960a881471269 0x46a436c3a70bb1 0x89c3a54873801a 0x15f42c28e548e97) (w 0x5840ac893490ef 0x1e3460287a290f7 0x1e6c0af8c669127 0x1afe1b786be9133)))) (q (q (q (w 0x129244dc6350855 0x36145ae48a189b2 0x391451b48a98446 0xa8c33648b3946a) (w 0x10fc38a8c2c916b 0xd2c21748b7885e 0x231e61482151982 0x3432466c5831275)) (q (w 0x235e26b88d18dea 0x1d6a471c5331625 0x98c1a6456d8ada 0x15e44138e548eb7) (w 0x23de3ca853891cb 0x3c72494c6f71a19 0x162c10f492b8f26 0x1cae310872a843f))) (q (q (w 0x289a49dc07f1655 0xcc46b0493d854a 0x1ecc2b282d51b4a 0x254c49e853292a7) (w 0xd7c5fb493d8aca 0x1c5c31882d492a7 0x255649e8a3885ab 0x288229cc7930a71)) (q (w 0x1c8c43249598fd2 0x34ac51548658b36 0x238a4aec59b10ca 0x25743f38a3910e2) (w 0x22cc432859b146a 0x21ce009887290cb 0xf62d5803d0bf1 0x3954471c7b910a5))))) (q (q (q (q (w 0x157c2c088e50b12 0x1e4c31086890c9e 0x35841988c008d13 0x28e2198c7b30fbe) (w 0x257649e88e58fd2 0x1a245154969946e 0x219643289830bca 0x21964328893146d)) (q (w 0x16242858d7709e9 0x25ce3c983309127 0xc54a897d8c42 0x1fa43f68aa5152e) (w 0x26262f289ee92ff 0x31ca397c0f70e5d 0x110217fc40705fe 0x31a40f443498692))) (q (q (w 0x26861bd81a30786 0x26c2182c3050a99 0x268e514898f01ea 0x2ba24d5c0210989) (w 0x4a43fc49b58006 0x13c44dd41238246 0x2af407349b98f32 0x197c3cc83c3080e)) (q (w 0x167c3b182dd06ea 0xe6a4ddc0e30b46 0xed61ba8407076a 0x151c3848cd3002d) (w 0x10d41c886810cfe 0x197c3cc80e71a4e 0x168c2cf876305ba 0x26ea073c5a501c6)))) (q (q (q (w 0x39e06f80e7076a 0xdd40738c230ed9 0xb7417087990cbe 0x37e43dc801681cf) (w 0xc241cf80df0eda 0x99c340867f0a8e 0x197c3cc829305ce 0x1db2149c0e706ea)) (q (w 0x36406f83c30fa6 0x197c149869d06ea 0xc241cf40df8f32 0xb9a149c2670cfe) (w 0x39c06f82930ffe 0x23f206fc3750cbe 0x197c06f84d11372 0xa5c26884ba81cf))) (q (q (w 0x197c3cc869d0d36 0x315c25c439181be 0x9a449243b58d02 0x16a434043b5876a) (w 0x2af43b682670526 0x29ec03083c30fa6 0xdd432f83b5052e 0xe443cc80e701be)) (q (w 0x19f439385028527 0x26e426884cd0976 0x197c07383910526 0x1c0a06fc6b301be) (w 0x355453340e784ce 0x34bc533429395ce 0xe465858abe852f 0x2ef2203c76b0b55)))))) (q (q (q (q (q (w 0x1334494443586f6 0x131c2c1850c8b4b 0x11c0228c548b53 0x23544a188910f0e) (w 0x3d43a14045926e 0x7147b087f8808f 0x1d843dd8f24838b 0x19963c986648cff)) (q (w 0x78a381c3cd1181 0x1c0c23886170c42 0xcac14c41e38f36 0x1a842b7879900b6) (w 0x18a4759405b8d36 0x24e17c80928c2f 0x1bba17cc6231131 0x11b4380469b8c36))) (q (q (w 0x120621c84808ddf 0x127a380c7871289 0x1ee437d449f8232 0x1b8e2d086e28df7) (w 0x2122381c6c51199 0x1e1c18947438d72 0x1db63c38dd28627 0x18fa2ebc77d0bad)) (q (w 0x1ddc24b463f8f2a 0x71e0a781c6892f 0x166223ec5e108f9 0x1e140dd459986d2) (w 0x115e35484568377 0x49a36fc77f0dbd 0x1e1420a412781de 0x15fe3b9857e882b)))) (q (q (q (w 0x196a12bc13304ad 0x1aa401a465b8d52 0xb9635482e4806b 0x66207ec4b101f9) (w 0x1a9c05f4199977e 0x2b643538ace817f 0x1f4e2c486408963 0x1fe675e83cd1d7d)) (q (w 0x19ca3ffc4c911a1 0x2af407d46738f72 0x1bdc1a88d8a81f7 0x2b3c3568a1c9093) (w 0x23065f48c209133 0x1a72466c91b0c81 0x1e443b08c230642 0x2a6c3558a0a91a3))) (q (q (w 0x251616d8d169253 0x26e655b89491571 0x15324ddc6210661 0x19a204fc09f0dfa) (w 0x3af41dd454d85d6 0x38cc15449c5878a 0x1ddc2138b1c8553 0x51c0a8893293af)) (q (w 0xff41fd83ae93b3 0x1e4c3108e5287fb 0xb4c27285c493b7 0xb9a169c1330f0e) (w 0x58453c44e59cb6 0x1da41bd84e493cf 0xec45a688b489cb 0xb4c3aa875101a6))))) (q (q (q (q (w 0x386a069c0670266 0x2ba2169c7b90ffe 0x190c44248b59c16 0x914084839c8c87) (w 0x27be2c48ae893d3 0x16624fbce4515d1 0x222c5df8c4701ee 0x27e6446890d0fea)) (q (w 0x2f6c57a49fb8762 0x27fe4a189371122 0x2a92504cb191549 0x175a508cd7517b2) (w 0x1df4355827913fe 0x1b1440c83f493ff 0xfbe1f78aa49033 0xe7c1ce88190d05))) (q (q (w 0x1dac3b38bff069a 0x247c3fd8b1904d2 0x2ba2134c4cd104a 0x1f821cfcaa5144a) (w 0x9a451c8b0d08a6 0x23ac418852115ee 0x15c4f28e2509ea 0x387c1cf806509f6)) (q (w 0x5a426683ef07e2 0x4cc1d187830d0e 0x2ad44fb8aeb154a 0x12c411787a084d3) (w 0x1a1c26d82691aea 0x27dc57585e30f06 0xffc328422f956a 0x2a94099859d0c36)))) (q (q (q (w 0x35d42f186870962 0x27bc4fb8aeb0f06 0xe7e59a8ae884d3 0x131c46085691c35) (w 0x287457486d30a06 0x9a41cf86090d86 0x2bac5528acf13de 0x1b14574426993ee)) (q (w 0x13341f88e1f0a06 0x2ad4552822f04d2 0x27842a4804a845f 0x309438686090c22) (w 0x9a639f8741082a 0xe7e02587fd1615 0xe7a1f7ca770581 0x9e450e82610d9a))) (q (q (w 0x35d451c826904e2 0xffe561839f8ee6 0xf64130866b07dd 0x13ee107897887df) (w 0x1526032808302ea 0x72c51c872f1711 0x1fdc1e882091382 0x2784231889d1522)) (q (w 0x1a2c44a45698912 0x165c44e85c70f62 0x1e0c1d2856908c6 0x122413e85e10266) (w 0x28e47118ae8874b 0x250c3048891161a 0x4cc3c087a10846 0x35d41308a388b8f)))))))) (q (q (q (q (q (q (w 0x11dc2e346518ee6 0x182c30883a48b8f 0x1347148ace874b 0x1b425985750c96) (w 0x3a0c0eb83d101d6 0x15a42c9859503fe 0xe9438085c517e6 0x4cc5528a9115c6)) (q (w 0x202413e8a1d0092 0x235449c89031286 0x1e844a088fb126e 0x4cc1cf404d8f02) (w 0x19a440e8e90873f 0xafc1308acf0cba 0x3cc07681d700ca 0xf640e589c10412))) (q (q (w 0x29dc4f08c0b1472 0x116c1fd88091206 0x1344a1893907f2 0x1e04138839f0f42) (w 0x28740248133154a 0x18441b78568809b 0x202415d83b113e6 0x1e844a189371122)) (q (w 0x13420a8269063a 0x1240998aa50f02 0x9a416f404d943a 0x108a134c1330f02) (w 0x1341cf85c715c2 0x2ba2026ca1d0266 0x39a451c42df9d3a 0xf94309821918d6)))) (q (q (q (w 0xe1c12282de873f 0x15241fc83b104e2 0x1154535839f133e 0xff41d7845b13c2) (w 0x20ec1b788091122 0x2a942ef87a11286 0x2b6216fc77f1aea 0x3cec12286c1009a)) (q (w 0xb7c51c83d9057e 0x29dc1cf899f0a92 0x116c22a89e114d6 0xff41d883af04e2) (w 0x250c448883b1012 0xfe43bf85df0f42 0x28745528d7506de 0xf6465789e085bf))) (q (q (w 0x41d78a6b08b6 0x224441d88d515b2 0x2b0c4a18937045e 0xb343c082df0f42) (w 0x28746ba836f05ae 0x62f185b51472 0xb361fc8e990fa5 0xf641638bed1871)) (q (w 0xde4240857285af 0x2f9c16b8081123e 0x12c1fc8e9907b2 0x2ba425882cd1586) (w 0x28e450e80010d4a 0xb36104857e8003 0x242216bce9515d1 0xd3a16fc2790f0a))))) (q (q (q (q (w 0xb221a7c1210266 0x1bdc577426384c6 0xe7e1ad8d691b02 0x196a1d2c47d12f1) (w 0x1fc2e643fb8492 0x1ee431787de87fb 0x31943ae8b2e8b8f 0x17365528ae90da2)) (q (w 0x224a305c73f186d 0x358c46080610e22 0x2143698e430b12 0x29ac54287ed1586) (w 0x17345748aeb07be 0x2144fe45cd8b6a 0x2a942e683df0566 0x10dc57543df901e))) (q (q (w 0x1cb43b58b2e886f 0x2cbc55245cd954a 0x1a2e35c84f48cb7 0x10e432d876b16b5) (w 0xf7e55283df0b9a 0x130c4778b57123d 0x10e02180448b9b 0x1dcc6058d7d1711)) (q (w 0x247c425826a808b 0x1d0c2d28fa500f6 0x2b645748899099a 0x20fa32dca1d0d56) (w 0x196c286472f899a 0x163444c86a5099a 0x38a232dcaa515d2 0x247c2ce803b8076)))) (q (q (q (w 0x14242bd84f11c36 0x3e9434683fd0a1a 0x3e923a1c7ff099a 0x386c2ce84cd0fe2) (w 0x1ec655287ff0af6 0x114c3c882d30fb9 0x9ac06f8a530ab2 0x1c9c561820f0f62)) (q (w 0x16947d285890af6 0x25e403584cd1a1a 0x1d0c4cf85e30cb6 0x28743558ad9154a) (w 0x37e3528ae91132 0xdec3de859d1b65 0x10a466982e71c36 0x1ffc2d2865f0f32))) (q (q (w 0xfc467b8e1a85a7 0x2a9426687ff01be 0x2b6444c8ae90d4a 0x1f8a06fca1d0d56) (w 0x13b432f889f05a6 0x2ad4214caa50f2e 0x22643558ad901be 0x37e50e86a515d2)) (q (w 0xaaa169c2d31549 0x182403288c510b2 0x1c4c02d82710a0e 0x386a02dc6850af6) (w 0x178c099805b07e2 0x1d0c3ff8245133e 0x2ad45528fa5099a 0x28741698a530852)))))) (q (q (q (w 0x9aa02dc65f01be 0x386c2ce872f0076 0x2a947d285a50ffe 0xee02d84e909e2) (w 0x32846d4405b95d2 0x5440a3891e85a7 0x10a60898b80828f 0x10a470d8d771369)) (q (w 0x2b0c0da8ab5080a 0xbd408985cc89d3 0x29ac3f68aea85eb 0xbd41f1c3db07c6) (w 0x130c1fe42f589d2 0xf8c089818b1c62 0x12c21b43e389d2 0x133c0a343fd89d2))) (w 0x42c1ef8ab519fa 0x5ec0be811307fa 0x85c2f507c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,343042511369504239912087097533876863705110),(1,2072663),(2,1491011),(3,117111142908051),(4,132506722099376),(5,1805979735667294212),(7,828762948294221974),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,981897982155915292),(17,548888),(18,8892199942722308874393),(22,7449862207),(23,1139545961829769405),(26,8783169831047979680099375392399401),(28,869298094457880745),(29,623994626140793147577445875833),(30,619037123106312035836248629382),(31,968391028947189893),(33,13909241396176657391623),(34,51177732271744540592822693277680771078),(35,84628054238687739957616648),(36,31435871735624142365597703),(37,138551350992993),(38,209543895530736915893522946180996404598251179955486745),(40,139103321989303),(45,76170886965429258517708921),(54,19948751844240868136501252),(55,9335137999113719414870),(71,2454463750953809558968432324673544),(72,959354692231700628),(73,1207024624592855044),(74,76171551115762211568451614),(75,93696104699460626340372505),(77,8301958157414907936913),(78,127008492937429),(79,8892267504963593543837),(83,132506654990512),(84,1085494518219407496),(85,139104395731118),(86,13208413748962578186278),(88,8892267488467496304775),(89,132505044263071),(90,1108009217821393103),(91,1085469776657350801),(92,3984960646211910934569),(95,487330874865100098759794080912630209519623),(96,8892375587506359509128),(98,53198824209243672341971077),(100,123709957988512),(103,693273021172060340957357342726),(104,869298094525046960),(105,1199858332895790162444732267573290790208433410876110894666909575454729),(107,107602773289988398068310052),(109,299616552193145467007030992916),(110,10367493556174091345942),(111,1134999473396588649),(114,16711688373),(115,8449626711987857039533),(116,1085473625417883808),(120,950363987329343654),(121,84628386433217747979804692),(124,299612924825390811113144623135),(125,9076640358562769764518),(126,262466260464953687277568049156),(128,7932928713543084351635),(130,106115154485414),(133,9298118379387321786492),(135,1085491219483074584),(142,84628054184645643940839441),(145,14647012049144898576388),(147,287228688692211925017509961747),(152,103366958029716727928135687),(155,14647106643980540108804),(160,869298093987979417),(161,869295345141801113),(163,9298127371192272715900),(164,7859195787042723635353),(166,118211795476633),(171,1117025213370474616),(179,257522661258232982507327135769),(181,13208413752811003355174),(194,9150611998933997396054),(196,7121267459154894831764),(200,59156568763816460796569544109683179524),(203,14631420108),(204,1032473428561901739074327486470),(205,117112082899092),(206,123615875086324775648419849),(207,3088743),(208,1085473625686139025),(210,120410818732189),(211,1126021967331434643),(212,40047821170881666385615755376644718750),(214,13872496534515737878569),(215,15369691349),(217,1004404982089474194),(218,118211795656857),(219,16712122609),(220,981897982156210240),(221,36573806468968724037967894),(224,837758051981418645),(225,1126036810940031135),(226,65968618583419216146528560072083316754),(227,7932969247039242313863),(228,846779546632364196),(229,7859182269645496508573),(230,61964569477671804581609605),(234,4575283464424686755886),(235,2454463750953809558968432324689928),(236,139104395632813),(237,84628054247701536751951879),(239,10920940888539839766533),(240,84628054238694337497210885),(241,594279228867363654176156827817),(243,2048763556934763688188181169250326),(246,123708951240879),(251,6247232244784786599469680049668102),(254,1080981018826154118),(256,711654512695975969),(257,16980107447),(261,2454421654342791547861161648398367),(262,2454389457624683023001919437324308),(264,64382089120540983049650308),(265,614081130122138649675026276472),(269,132506251944089),(271,15100797073),(279,76170628634393304195588121),(284,217895582757038166813528195080),(285,71633319388158909175210025),(286,8892371076208741654664),(287,1843407),(288,11437373174605322534943),(289,26296534901074886576562205),(291,13909376490421583519782),(295,1031441426616230041),(297,126034501659974902866935813),(298,14295474323),(299,232759326963664201220714864660),(305,70126146975193350909526149),(306,16175079643),(308,2810062695175534363201978478485947623380664345),(314,2150190453584585897409895756611588),(317,108203325431501441642864647),(320,10847144917140509089798),(321,132506252222623),(329,138555110064320),(330,8781695141206178521223),(331,1080969473349263401),(336,132506655113406),(338,14430150861),(340,51513588722093454341494791137673920548),(342,89464975227449398050234376),(343,2109588490735310581555671108599816),(344,93095147369124292949631029),(345,8265100717857529208985),(346,4464598511229095051300),(348,6641530511650326749316),(349,124825059259460919339827225),(350,15101190304),(357,9298127404179634749468),(358,2454463747326773845719058007400470),(359,886396201694690895436865437737),(360,89464348029139843910148101),(361,7121267470701176324220),(362,139104395911375),(363,9297987768400923992188),(364,15089733919008555704326),(367,33249260523575288963399721),(369,131956496654540),(370,8783169758512061568340150718996521),(371,12483674284),(374,89464347790445215033270289),(375,93091900341310668878880793),(377,107598678058756990325727277),(378,9298118379386784915580),(379,14462535618802949144606),(380,1013428127954034847),(381,126034501461787381667758092),(382,1022569605757963434224976732191),(383,12819341489),(386,584376917884737610024945615016),(392,9298244508218461790415),(393,36573806464465124410597401),(394,1085473625350774944),(395,10367538570177045381128),(399,131952737927305),(403,9335137974922383892649),(408,16980558046),(410,123709488251078),(413,14610298719827592028177),(417,76170185763930494244798588),(419,15101313229),(420,68009752068154546646532232),(422,1031448573777354916),(423,76169447637428275933028375),(425,3456759802610970293228846808983953707041439748),(428,7121289990348245033105),(433,84633109376244936771575828),(434,16711942240),(441,292184982837694851586086641686),(447,2039977),(450,1387141674136010772),(454,132506252222621),(455,1116976830227611700),(456,138554573062265),(459,8523422683936004055175),(463,1085494519158808745),(466,5679698654328172285917706078986265),(467,119861197504711),(468,1044962122311327951),(469,1396149973036613654),(473,819741999438700567),(474,594281345004146896828609216646),(476,855785096552431766),(480,106115154485398),(483,55315034761450421757214855),(488,10330573015638421454853),(490,16712073318),(494,1117009262330716185),(497,9298118379386315128956),(499,16711688361),(500,16711688345),(501,11363649242107862032389),(503,8560320680630919962790),(504,15369724117),(509,287234733911821991750637297705),(511,343041846755506356522754715899275870920726),(512,136905305366582),(513,8892199942722308972713),(514,120410818912409),(515,14295793843),(518,139104395731117),(519,93997782959210404992327709),(520,120410953269398),(522,299614738804488115303301300246),(524,11363649248705133297709),(527,1022570210552941657016003649558),(529,2454458795566506023752210066104342),(532,117111747158169),(533,9076883573834039681181),(535,106115557081245),(536,76473450484232698465886397),(537,132506252222617),(538,860288146155643045),(544,68009752068149049088393352),(546,2531609),(547,1085494518689226920),(548,8486529200182671515712),(549,8043730788922128744582),(550,574474000815771167788012716168),(551,1135012122142826652),(555,31133566403653505653219348),(559,1085489568940482741),(560,981902380337037398),(562,2454421654342791547861161648398358),(563,132506655170695),(564,106115691282591),(574,84628386433217748785111057),(575,8301791526421677801502),(576,869294245831614633),(578,1139547610292068500),(579,864796144030818462),(581,419247152002633912475140212972383449063430),(582,70126147105808735958007961),(584,123709957873821),(585,869283249305419806),(587,11363757328498919055401),(591,8560320691626237665413),(595,465525886129827612066691675434680695463940),(599,36573806527533662142373929),(600,9298194966416557285481),(601,262474421489161483201370275844),(602,1108007568822427798),(603,9076798001589674623108),(604,108311694327940),(605,109411205955716),(606,116008275722372),(607,124804368744580),(609,959367887847751827),(610,178125984538628),(616,1044961022799421573),(619,1031444175731146949),(620,1085473625350758577),(623,1139548160852983981),(624,8892344059559316627615),(625,1139547610292068540),(626,8892362068459999576233),(628,9298118379386314915936),(634,1035945575865442438),(637,9297807599672186118169),(640,127557309071495),(647,7121289990349184696495),(648,118211594346631),(649,14295670931),(650,959381083598143624),(651,9150670546281929171064),(652,224305472905220),(653,13208364209366676987945),(654,9076798001594171441302),(655,15053020595190753755202),(657,112709740839044),(659,93091014645392451370721300),(661,1085495068646228164),(662,1080987620258488526),(663,869294245563146388),(665,1004420928095289396),(666,84629271876933286239608852),(667,129660762420795607546511374),(668,1085489570416959660),(670,1108018015457779889),(671,609138438975003871658447847592),(672,139102516814029),(676,5679698661884438395457744580845590),(678,881448370804924729788666880045),(679,287233222680611878381157646344),(681,959372835784401053),(682,1108009218089869462),(684,39549238965584192134316546891953938440),(685,1135029716073283614),(686,178126320082948),(689,139104395632814),(690,139102583685172),(692,69663909487057382066737494571140376119899542522257648295794027765008041132038),(694,131402243891334),(697,76171219011327288455594156),(703,2454463747326441646688199405412374),(711,132506252222609),(712,103367511432038939214684179),(716,886454532439467932373360123908),(723,959367338091946117),(724,1085495067840979080),(728,84628054391811227068342280),(734,2040037),(736,70126147096801536703266948),(737,12617996333166656798742),(739,135254628614303),(740,12618009843414641926169),(746,122060220711062),(747,13872496542763081990185),(749,9150553435095270719608),(755,132506654974145),(756,981897982156251301),(757,9261373541367982907558),(758,13208332683068297371689),(759,2941239),(762,132506520756388),(763,123709957873817),(765,13245293703768039637030),(766,1108018014383866015),(769,1040435979809628329),(771,51177428023221085351112044226535464966),(773,124825944833784697097740310),(774,178128199131145),(775,1008928926440464542),(777,959372835650085017),(778,103367511418528140332621849),(779,122609238007904),(782,1013430326641557663),(783,9076811512392852299911),(787,1139543209829400757),(790,1108005919286091926),(793,1085495068646211720),(795,93393320049403090404974596),(798,1607818055877165076),(799,1085495069048840375),(800,1085495069048963248),(801,11400231966485950660616),(802,11474018942780788867080),(804,1013428126947483831),(808,9297920212204671410293),(816,15436906723),(818,123709488275606),(819,2040020),(821,1031430430090764457),(823,69823915520293541906776200),(824,959367885968556165),(825,132506655138011),(826,8449568153646822473861),(828,14698586308),(829,139100570443957),(831,1130531065322373289),(836,1013428127954010164),(837,8892380099902751432838),(838,125908376821907),(840,132504104681649),(842,108202919607636518030991401),(843,13909367482122682908708),(844,1076477972511776935),(845,16980386011),(848,1071984270166769830),(856,959374482568429700),(859,886468435123296014099766763527),(862,9298280545262623301845),(863,2150098842696874520912291057254404),(865,299612623073582792313586130969),(869,9113547359708362563741),(871,711652309847171095),(876,869295894897680544),(877,4564072054775780013995808852689030),(878,1130504673687797908),(879,299616552193145448315199102996),(880,108203214755541699262930991),(881,1108009218089869447),(882,20106967047813607907172984244184227860),(883,869295344537772182),(887,869295345141883030),(888,8377249254085287559378848803184665),(893,123709756547255),(896,12617996333166656675859),(897,132506520756400),(899,74356280566225577106915463),(900,1135039063399170220),(901,1135037413527748780),(903,201218077605934),(909,139103322202327),(912,36573843357952170841579545),(913,117112082473093),(916,106115154485383),(917,9335133491666540486862),(918,7859159753297432559769),(921,138003005079700),(925,1396180210076278806),(930,9076798001593969721415),(931,125731864331660682236395552),(932,16107970720),(933,8892199941622528712849),(939,108202698242201285109932073),(941,1031448573777354885),(950,11437373169107428777991),(957,1139547611030266004),(965,8458527440166083633178228056989732),(978,93696104915636158239940630),(979,16711688375),(982,131956026753228),(983,89464348038143194538647559),(987,14295539845),(993,16175079457),(997,74356059178275094559817878),(1001,1085495069049102512),(1003,869278299288141848),(1008,15973728446),(1017,1751936540138848260),(1018,3481897),(1019,1769950938648330244),(1020,8523265057399156080809),(1021,959376134184804486),(1024,1823994134176776196),(1025,1842008532686258180),(1026,9224480046622017282231),(1027,3514653),(1028,3547445),(1029,118211795525765),(1030,1769972931565568044),(1034,1044949476047986823),(1035,623994625993192159646647156905),(1037,11363757328497979400217),(1038,490930293943975942),(1039,107598678076773038438522948),(1040,3481873),(1041,127557309087877),(1042,117111143178387),(1043,127008694296791),(1044,11437373174605322559519),(1045,846777897163571333),(1046,9335178533160573640914),(1050,8412530502476195242009),(1052,3514649),(1053,3547417),(1054,2072637),(1056,138554572021825),(1057,3547421),(1058,138554572800097),(1059,3514655),(1060,8892375604550736126121),(1062,1085495067303870637),(1063,1085495065357164625),(1065,9224480054319941140686),(1067,252559716987521837668862312452),(1069,8892362082205639770281),(1070,999900284628385964),(1072,3547433),(1073,16711581748),(1074,968391029953339444),(1075,1783483730447679532),(1076,1126035162947633327),(1077,1819512527466643500),(1078,9076779987195460681878),(1079,126035018123768025208995866),(1080,16980517069),(1081,810733705035423879),(1082,136904768495797),(1083,8892344073304956895284),(1084,1035953266741813289),(1085,7932924209393097015348),(1087,7895918079571503816727),(1088,160950945671151468505186172948),(1091,9335137996364538290321),(1092,10367592619970448998420),(1096,3547447),(1099,881451091183166767883663024196),(1101,9076883569985748983965),(1103,127008023158934),(1104,72844901930781155305906355),(1106,869295345343078550),(1108,869295894964707481),(1109,16712081592),(1110,9298028307393566179382),(1112,215511728767022),(1113,12080578612),(1114,1135044007644438652),(1115,5111763977345377460464585245327517),(1117,136903627546777),(1118,139103322169534),(1119,2804215876716876439558),(1120,76171219038349435975893189),(1122,124825059259460919339827222),(1123,1085473625417703581),(1124,2454463750953809558977229491585032),(1125,262470492037476332793191841836),(1126,1085495069048963265),(1127,14698602694),(1128,9261337509272361509036),(1130,3383639),(1131,72846304058987637320040653),(1133,3514711),(1135,74659582035868850941395097),(1136,11437274089914821238809),(1137,9076879074634405470414),(1138,1135006070264569908),(1139,123708950970527),(1140,981897982156013608),(1141,1035950524204638342),(1142,7859141737249454227604),(1143,828761847977156741),(1144,8301904131263621701780),(1145,139104194322604),(1147,1085489568940482732),(1148,1139516820946346144),(1149,3514721),(1150,116558031536260),(1153,3416421),(1154,3481957),(1156,292187098531873319065309487142),(1158,3481959),(1162,9335137974922451017888),(1163,7932969247039242313876),(1164,869283245211238424),(1165,132506654875825),(1167,1134987379439861884),(1170,131951194325124),(1171,9076843046387410083975),(1172,1035944473803038825),(1173,9335178527112857051329),(1174,124826092412252981700476978),(1175,1035908187637710950),(1176,981897982155882520),(1177,1008886589873487968),(1178,810728206269186100),(1181,116008745582729),(1182,16980017204),(1186,1135012671898640540),(1187,130870499888153826834022420),(1188,13134545706772720951337),(1189,1139543211977121940),(1190,3416445),(1191,14942159953224739758086),(1192,139102516584605),(1193,8892199942722308776081),(1194,12080611380),(1196,864790092891234356),(1198,98964167204916),(1200,299617156656059775173943246868),(1203,74355727132375417971966087),(1204,136351521972276),(1209,16980361431),(1214,16980386007),(1215,14228070465),(1220,20106967047813608239245915414006587417),(1221,139104395894989),(1228,609136019684333933426464112808),(1232,40877939517238254298639882952757133456),(1233,7896017197252722999317),(1237,178125984538633),(1238,14295400582),(1242,16107143255),(1244,881482829618542753614930550825),(1245,139104731537623),(1249,127008022667411),(1250,74356059173770395689255078),(1254,14027448510),(1255,711649014467035166),(1259,11363757328498918924313),(1260,8265109703064537825376),(1261,123709488251015),(1265,136354877857879),(1266,84629271876933285769805832),(1267,7932955736241568268423),(1268,7859141737249454055461),(1269,123709756686490),(1270,1134992872366907445),(1272,959382182706978950),(1273,1396163716931960851),(1274,13872496536165005320245),(1275,16913473660),(1276,770029838001851637697752670233),(1277,19608202276097197868631411723912552470),(1279,299616552156256485209629073430),(1283,828750302635278471),(1284,1135022566966075516),(1288,9298127368441681617013),(1302,8486529193585601749044),(1305,132506654916774),(1310,828762947488784519),(1322,1031424932129874068),(1323,1117012568181407864),(1329,123709018349713),(1335,887309742174822532),(1336,8523224517305122979973),(1337,9150409303414520447096),(1339,106115355779241),(1343,1040457421293019305),(1344,123709756711066),(1345,8744801651410431770822),(1347,8892402627798036652237),(1349,123710025072775),(1351,1116972980930379896),(1353,2072749),(1359,132506251927705),(1367,855784546461073558),(1374,12819292332),(1380,959367336615452819),(1385,98964368818228),(1390,7121289988698641997972),(1398,1008923978503233625),(1399,12953575596),(1401,118211594543302),(1403,3383607),(1404,2547993),(1405,2393542229418190921537392270819348),(1406,7564052382712138514580),(1408,15973728467),(1410,2393557092557860895820887300947988),(1411,12617996333166656643094),(1413,138554572218465),(1414,11437512784544503603222),(1415,11437373172956055117855),(1416,2072812),(1417,122060220809366),(1419,123709488226454),(1420,117112082702469),(1421,117659958976631),(1424,833250051756654632),(1426,9297884160865784561694),(1427,132506251894929),(1428,7121271962204766388360),(1430,2072764),(1431,117112082702489),(1432,9150310206077084893214),(1433,11400380605617169367072),(1434,16175079646),(1435,2039992),(1437,2150128559605231334346751075393563),(1438,16980517093),(1441,6789122482486937452679),(1442,7121159369465303056526),(1443,16980123829),(1445,136353804632183),(1446,342311506240749574),(1449,2548021),(1451,828750302635262087),(1452,136355080085624),(1455,999900284628230297),(1456,8412679160296561352741),(1457,14698586260),(1458,1062975421309026473),(1460,69217792390001096586739844),(1462,833231906056503320),(1463,14295908557),(1465,123709487833223),(1466,123709487759495),(1467,8486529217774857560160),(1468,136905707921561),(1470,1112492474403037332),(1472,14295867540),(1475,16175079584),(1476,11363739315200122454036),(1477,139104396026044),(1479,131951664209972),(1483,1008926177124515936),(1484,1950091627557322772),(1485,959370087072440467),(1486,136905707823257),(1487,1139543209829376169),(1488,118210855846020),(1492,869295894964723865),(1493,11363739317949035880468),(1495,3088693),(1496,14430150804),(1497,855785096552530070),(1499,68915560935102388437680260),(1501,127557107761288),(1503,3416373),(1506,137455128600766),(1508,132506655170726),(1509,2040040),(1511,6641553030194527731764),(1512,7895931627206777421888),(1513,72846340790327503502999688),(1514,725165861937872960),(1515,8301904129064263073949),(1516,125908511531156),(1517,3383655),(1519,950360688727212182),(1523,1040432680804884615),(1525,125908377051289),(1526,8560158544446727987336),(1528,703187724824897537175839735820),(1530,8892199939422498898056),(1532,1121512867863363608),(1533,8377402724799867251619418779992086),(1535,1044961022799683748),(1536,139104731644126),(1541,11363716799950899028004),(1543,1139538264443338957),(1544,11437512784544503603238),(1547,89464348029142593159110694),(1548,8264965587876461969504),(1549,8892199939423438373021),(1551,1085498367650955437),(1552,76171219038349435975893196),(1553,16845750444),(1555,846763051944345621),(1557,869298093920936096),(1558,76171219038349435975631020),(1565,828761849185280148),(1566,1121531563320582328),(1567,13208945173718607781929),(1571,11363649242107862130708),(1573,139104731644094),(1576,11437512780696078565398),(1581,9076653869361651695667),(1582,125908376854661),(1587,1108007568553975958),(1590,106115557138606),(1591,623979815286658158755778363540),(1592,287228385649131817761157406740),(1595,11437445230550093045801),(1596,118211795779732),(1599,954848886466486293),(1600,1085498367650930864),(1601,113260906135695),(1603,7121298997548305088657),(1605,72845455265533977341075592),(1606,1013418780964036744),(1607,1067448230181314708),(1608,963857191877664901),(1610,7933050317332106633369),(1611,118210789040275),(1612,869294244623491205),(1613,1108003720128938134),(1614,7121271974300736553108),(1615,1126023616330735799),(1616,869298644079460476),(1617,954849988259815447),(1618,864795044384989340),(1619,8301994206005149507717),(1621,137453853221047),(1622,9076694401758298259591),(1625,14295441541),(1626,76167972019532010070442038),(1627,69521019982603231002017926),(1628,117111948624005),(1629,1013416031312748701),(1630,15101173920),(1632,8892199941622528737439),(1633,1085491220154278048),(1634,1013428127618293917),(1635,4990042272347147856988088550359193),(1636,37222603058978762911321896711393214600),(1637,828750302635278469),(1642,8523251547150365376687),(1644,75564874335441879278280861),(1645,869295895434641574),(1646,68009752068147399820951688),(1647,107601666485341776270606372),(1648,6936818032816711508116),(1649,138552693170293),(1650,819750800968704151),(1651,9335160519309470924981),(1652,1139548160853319868),(1653,137454927274174),(1654,846777897163456533),(1657,959382182505652377),(1658,11437373172956055117849),(1660,1022420481855627428),(1662,968391031027835033),(1663,1126035159524974767),(1664,1085498367449768112),(1665,1013430327111630998),(1667,7932955736791659626649),(1668,8486371569251938271392),(1669,1080989266169765993),(1671,9076667382909313130665),(1673,16980123805),(1674,619042864433913429815664640134),(1677,137455463809135),(1678,8265100695865148883040),(1681,950360688592978068),(1682,108203214782563847118823462),(1683,8523251547150365401238),(1684,1044962121102721159),(1685,123709488251030),(1690,14430150852),(1694,15369674962),(1695,810739199237718068),(1696,139101174472878),(1698,954848893111279751),(1700,1135011022027219100),(1701,8449437547607555735699),(1702,135255903682739),(1703,9113650940298956841093),(1704,1085494518889906311),(1707,9297978755151536250903),(1709,828762948696899734),(1710,1035925232349929606),(1711,16712081623),(1715,1085497268139516080),(1716,1085497268071956649),(1718,767595366621258963607364214815),(1719,8560113493055814828164),(1720,7859141737249454235781),(1722,138553766912117),(1723,16175079631),(1724,7859141725702904266899),(1725,125356406153333),(1729,9076870068535266394247),(1731,1139516820879122592),(1732,7047444454062500708488),(1733,1085497268139466928),(1735,9335079425378516115624),(1736,15101313231),(1738,15101255887),(1739,132506252460192),(1740,828750302635253896),(1741,123709689569415),(1742,1112492474403037348),(1743,93695551328666361425813529),(1744,10921269719486788083750),(1747,7933059319581075726472),(1749,9150589481488167305336),(1752,124809201172684),(1754,139102650900639),(1755,14295908485),(1756,1031430429688012936),(1759,117112082702493),(1760,139103724642493),(1761,84628054238689389493559318),(1763,886400735277397602011667947561),(1764,1013432525396541492),(1766,14430126287),(1768,11363649245956354228265),(1771,869298093987987615),(1772,132506050871471),(1775,139104396042430),(1776,93696104730988573316341785),(1777,123709756276891),(1782,14295474309),(1785,16175079639),(1786,14430150863),(1787,139104932765880),(1788,127558852821199),(1789,869298093987979421),(1790,16711606425),(1791,137455128600798),(1796,132506252337342),(1798,106115020169376),(1799,1062975419496824969),(1800,1639378441399271473),(1801,14905446628856175190060),(1802,15972687935),(1805,1135026966690889852),(1806,8560329682882506621097),(1809,8892330548760904376489),(1810,8818588628804915822788),(1811,869298644079050780),(1812,125908377288852),(1814,139104060186781),(1815,9298127387684947132540),(1819,8892344059559383851165),(1821,108203214755541699464142895),(1822,14430150789),(1823,1108003719927685270),(1824,9187325324955051303060),(1826,2040049),(1827,2474746160557239841457292338954259),(1828,93696104730988573517668377),(1829,15975272215088604815391),(1830,2040039),(1832,869283245211238428),(1833,1108007568553951367),(1834,981897982156111924),(1835,1080994217999245484),(1838,15100797085),(1840,13872496543862660726837),(1843,11363757332347545362452),(1847,118211795460249),(1848,1085495067438252168),(1850,124825059259460919809728537),(1851,58337386136381010359820311),(1852,84628054238688839737745430),(1853,15235457229),(1854,14899724399),(1855,1468229559052197894),(1857,2454463750953809558968432324689940),(1862,107598678076772488547999780),(1864,107598678058758090038738980),(1865,1085497267669303465),(1869,1130538761300140182),(1871,84628054391823321830498329),(1872,1139516819939524761),(1873,596756620472179851530843201705),(1875,1139516820879048857),(1876,1013398437112578076),(1877,9224480048821309071494),(1883,1085498367180931241),(1885,9334921800491069735086),(1886,106115691372716),(1887,8523251547150365376681),(1888,8523265057398753271955),(1892,1013422629388877957),(1893,72846340947958439605567645),(1894,574473699359187614263772512390),(1896,9150301217023463555192),(1899,9150598493085333971064),(1901,1117015316825890936),(1902,93091567993669817861308421),(1903,1035937327917416615),(1906,1860050971695439894),(1907,1085493419378598057),(1908,1117016417612955768),(1909,76171219011325635698483372),(1911,8560325195776425787526),(1913,9297983259302731743356),(1914,72846340956977184403488902),(1915,132506252320928),(1916,1085497268139303088),(1917,84628054391829918900232212),(1921,9150404802561591402519),(1935,139104731390142),(1936,4990042273254063605149242020479144),(1937,16712122597),(1939,574473094822490829554969542788),(1944,139104396042433),(1947,8412724196295184293984),(1949,70124818818631641123307656),(1952,139104395575453),(1961,472912742265432008751646507028),(1965,15237402452140222750751),(1966,9335160518762198188206),(1968,84628054391816724827807751),(1970,7084410015749225414812),(1973,8437739917780722073242583626604582),(1974,2231322579062277784231813463719958),(1975,1130507972356915350),(1976,1044949476048052359),(1984,1035953269896061033),(1986,1044958821762605192),(1987,1022421581367271574),(1989,1080990369707925609),(1990,16980402364),(1991,131956428709953),(1992,1080987620594008268),(1994,1139542662422683852),(1998,16980435137),(1999,1044961022799683717),(2000,1116958684728524830),(2001,9076653868810755031091),(2002,127008962683044),(2006,74961259836229473207877752),(2010,11363649245956488470569),(2011,337597993417555398603645537157751930953759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728368 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ec08582b30095 0x22d4575417b89d2 0xf8c0be810b02f6 0x281a085caa505ea) (w 0x14c1e3417b82a2 0x39a0bec6ef123e 0x2f2456c40e789a6 0x2a92159c27104f2)) (q (w 0x113217ac65117fe 0x6740bb43c7851a 0x152c385419d82e2 0x1f9c45943df8616) (w 0x372432943e392aa 0x13c440a43fd9dee 0x67445c89aa886f 0x33e7b08b4d019e))) (q (q (w 0x2da0cec4d50b65 0x159c61040b786ae 0x148438b8c2086af 0x134e41d811c889b) (w 0x383a26ac25b14e1 0x974160866f0602 0xa3453f86b51c3a 0xdf466d895889d3)) (q (w 0x28e470e84d5126a 0x13a449e86c1072e 0xe5e1468863146e 0x28dc1e6895d1441) (w 0x23921cbc39710c6 0x13564318a370aca 0x2884274c6b90c7d 0x208a26aca3509aa)))) (q (q (q (w 0x1ae427685330b06 0x13541cb8a35088e 0xf8e1f18a2a872f 0xe5c43d8a270cca) (w 0x218c4b4439789aa 0x57c31a8c66888f 0x219451444d58f2a 0x16441e884b28a67)) (q (w 0x18440ff85c9025a 0x1bbc27283bc8a97 0x98e04082628acb 0x5940718e29144d) (w 0xeec43d82b900be 0x98c27084330aca 0x3af42528d4909ca 0xd6c1e686a51092))) (q (q (w 0x111c51080511976 0x28bc3558a01145a 0x1e544318a37072e 0x139609685c289c3) (w 0x194c3128cbd1ca9 0x1d9427381e28acb 0x28d20f1cc9f0c92 0x1b4c71245a5966a)) (q (w 0x1bf461145cd898e 0x39542e687350fba 0x289c34485a50c4a 0xe5c1ad80391a92) (w 0x1bec43b84710f2a 0x28841158051146a 0x4b40eb4039888e 0x289c3448a290bc6))))) (q (q (q (q (w 0x258c01c8a0100d6 0x8841198983138e 0x28bc3be81f10462 0x28d4270876f072e) (w 0x111c51080511472 0x1bec2b28863146e 0xe61f184471442 0xe5e1ad86bb0c81)) (q (w 0x28a21fec3fd07c5 0x287c30486211cea 0x2882270c3e30072 0x1dc45694447888e) (w 0x15964318a370ede 0x28dc2f18533144d 0x1a241f1453390c6 0x8fe11f83e28b4b))) (q (q (w 0x34fa2e6cb3507c5 0x2154259828101a6 0x1fdc13885950a62 0x23142e185c51caa) (w 0x182430d84e10e02 0x75c1e880430b9a 0xf8c5118a311d06 0x16945148133047e)) (q (w 0x240c4a1883b1122 0x1e8449b88d51272 0x287c3c085650a66 0x1f0c4318a370072) (w 0x3894543403987c6 0x179c2638a2d0087 0x162459a861b1caa 0xf8c11f80390d4a)))) (q (q (q (w 0x218c51b84470b4a 0x2f3c1fe4039944e 0xf8c31d84470912 0x195201cc0391306) (w 0x238a069c629042e 0xe451a42178a52 0x32c2a280a08073 0x10e417f832f1b12)) (q (w 0x2e2c6c7423f98da 0xcbe1ed86268503 0x9cc44888610551 0xaa63128cc284e7) (w 0x115a1f1c4331561 0x16b42608aa901d6 0xff62ce8679167a 0x2aa2218c4310f99))) (q (q (w 0x10c437486f30172 0xda41fe84610af6 0x3cc45218a0d1556 0x3a9c75088710072) (w 0x2ad455887b3065e 0xf8e1f18aa70fce 0x2a521fec3db01d1 0x2e1c55343e387c6)) (q (w 0x296c55887ed0863 0x179421843e387c6 0xf8e55883e3131e 0xaf42a1869b08c1) (w 0x274a218cb110cb2 0x111e22984771bc2 0x2ac21fec3fd0071 0x186c6cb44b39dee)))))) (q (q (q (q (q (w 0x2ac425982a908c2 0x1f8423586908553 0x12ce31287170012 0x13862fa8da10e05) (w 0x114c23b8d9f13a5 0x197c357853e8a53 0x331a299c7910e22 0x13661e784ab09b2)) (q (w 0x137a2b2cc6d0071 0x1ecc23a8aef1a82 0x91e12389f489bf 0x10f44c78ce91069) (w 0x2cf4554432f865e 0x24dc4818bdb006a 0x1dcc4fa89431272 0x1aac3d9832f0072))) (q (q (w 0xbb201acddf1556 0xd7c4a1896d10c2 0x12a47308b61066e 0x263c017803919d2) (w 0x23e47538795078a 0x283435580351486 0x377c555877d0f66 0x1bc398403589be)) (q (w 0x268c4b086a50d4e 0x104c6a084430e32 0xe452184a906d2 0x3a845cf8d8706b6) (w 0x377c555877d006a 0x1f9c52d8ab509be 0xf8c1548aa70fda 0x202415840359562)))) (q (q (q (w 0x13042d5406f920e 0x1d74521806f103e 0x104c01788f30d4e 0x2cb437487191556) (w 0x2a4c58880ab1e62 0x2cf46bd8aa90072 0x1be5588a95168e 0xaa62c486b91199)) (q (w 0x290c03586450a51 0x1f6459a42b188e2 0x2aac1588a0d1d6e 0x8cc4b68ab10552) (w 0x11c4521812b0936 0x263c553822113a6 0x2ad424487e717a2 0xac601a81f100de))) (q (q (w 0xaa415582791555 0x614223888d0fea 0x914133836700d6 0x14bc1d0839b141a) (w 0x2c6c15880eb1346 0x11d42388aef1486 0x2ac43ce84950932 0x8ac2448bd1131e)) (q (w 0x1f9c553823312da 0x61601a806f156a 0x18942d984c708c1 0x2a54158cb350c36) (w 0x1f9c5538ab101d6 0xe2176c06f156a 0x3b9c17782e70cd6 0x28345548bbf1092))))) (q (q (q (q (w 0x1a9435586a71066 0x2ac40f88e8302e2 0x4ac3be822b1362 0x2a9c11089d305da) (w 0x12243f38bd1131e 0x1bc55a876f006a 0xf8e2c48ea2865f 0x203434785ed1161)) (q (w 0x11743a982eb1552 0xab415584e108b6 0x2f6c3fa8d9f012e 0x5b4418883715ee) (w 0xf8c506806b04f2 0x186c3128461098e 0xcbc3cf8a95166a 0x7c4556812b05da))) (q (q (w 0x12245e8898f1562 0x8cc4b6822113a6 0x1bc55a87e7154e 0xab63be8687006a) (w 0x92419f808d05f5 0xbae48186ed05e6 0x1ca408482db0db5 0xbb63ca83c51332)) (q (w 0x13d42828cb9010d 0x131c1f182ed10e6 0xac459a862508c2 0x2f44119822b152a) (w 0x1a1c0c280350912 0x16241568a430df6 0x2ad455887e7154e 0xaa4555403580de)))) (q (q (q (w 0x1f9c5538ab1006a 0xe2201ac06f156a 0x6161b4841b1666 0x21c434d8d7708c1) (w 0x1fa455a87ed154e 0xd601a8a5b1562 0x2a92156c43d0071 0x5f2158c0030fce)) (q (w 0x29542d382d30212 0xfba0bec66b14ee 0xa1c48f42d38d9a 0xe746b88ca10212) (w 0x9c41d883670732 0x1e844a1889105a6 0x267c09985e30efe 0x9841ec80030216))) (q (q (w 0x247c0848d4a85db 0x127c1f782c900aa 0x19ac53b82ed0d4a 0xbb61ec800304c2) (w 0x31b42978b9b0685 0x13e400342fb87b2 0x204350891f0ff6 0xbec11e82890e2a)) (q (w 0x12c4574835b17ce 0x25e2003c3d90d4a 0x19404181d7040a 0x72211ec6c11e76) (w 0xafc1a28a7718da 0x20ec0268549048a 0x1c56187a11286 0x16d409982ed045e))))))) (q (q (q (q (q (q (w 0x267c2f1877f053e 0x1361ec80030216 0x12ac11b8b6f102d 0x154c369835b07de) (w 0x27143ae810b05ae 0x120475e83b91de6 0x2ba42d383d906ea 0xc56c804d14a6)) (q (w 0x1341698d74809b 0x5f4529404d8006 0x5f6001826105da 0x1e820e4c6b507dd) (w 0xd32169cd75000e 0x2504169826119f2 0x25e410285351072 0x31b4297835901d6))) (q (q (w 0x267c1ec85e30efe 0xc0e589c10216 0x7260e4804c8397 0x986147828905f5) (w 0x72e36f81cb13c1 0x1c6ba810b133e 0x14bc08b89c101d6 0x12043fc42898006)) (q (w 0x72c4e042d786ea 0x35d429780eb022e 0x294c13081c9000e 0xc085899f05ae) (w 0x128c11e8e268397 0x13c42b83d103e2 0x170c15d870108a6 0x178c548877f0846)))) (q (q (q (w 0x4cc34383d9053e 0x13e46a810b133e 0x1c7c3f286c10cfd 0x13c304879108ea) (w 0xb6c170830f068a 0x250c49b883b0396 0x1c16b8a5305a6 0x1dfc13081c91aea)) (q (w 0xc085899f0bc6 0x15a44f48924809f 0xd9c5618d710c22 0x27cc304822f1c46) (w 0xaec00083b10756 0x24dc448883b1012 0x1c16980491286 0x178c1c0877f0b6a))) (q (q (w 0x9c456c83d9053e 0xc085899f0266 0x1341948287061e 0x42425f4001809e) (w 0x1b3417a826316d2 0xd14143800102fa 0x13c02683d90006 0xa2402a8db88003)) (q (w 0x134001800105f6 0xa2c17d4001809e 0x1340008a53050a 0x247a000c003009e) (w 0x31b45cd882b0e52 0x1e5298375078a 0x1c3a024c10514a5 0x1a4c347892309ba))))) (q (q (q (q (w 0x236441d890d038a 0x217430485c511ba 0x22b477989e103e6 0x1cfc6ba8675069e) (w 0x1dfc54883810e7a 0x3b402482710bc6 0x154c4e0810b133e 0x13652983c506ea)) (q (w 0x3bcc027c21d0189 0x3142618164818b 0x19419585b5115a 0x2184155806b12f2) (w 0xc8402687a11286 0x178c3bf830f0522 0x335456c804904e2 0x37c00382db08da))) (q (q (w 0xdd4075839d048a 0x42c4cf8a53078a 0x7c436c404d943a 0xaac42f883902ee) (w 0x130c48f40c584e2 0x13c4bc4105878a 0x314032806b020a 0x42c4cf8a1d048a)) (q (w 0xcac14880df078a 0x4241a1404f8642 0x314027839c818b 0x13e1e283750522) (w 0x13c4568c910209 0x1c0248291009a 0x294c085899f0bc6 0x1e9c57540078b6a)))) (q (q (q (w 0xe72003ca53000e 0x58471780c5007e 0x1c1e08ab506ea 0x3a0a003ca53078a) (w 0x3cc10488311dca 0x1e8201fc1330f02 0x20e457b89410e76 0x11a2024c7811062)) (q (w 0x2784057858b19ba 0x8140f9806512f2 0x2b0c024853513ca 0x114c09985e3007e) (w 0x2b0c5b989e0807f 0x1360b8820903e6 0x99c41a8b731585 0x11cc2348c6d0732))) (q (q (w 0x13e55a810b133e 0x4ac0f9804902e1 0xfc229804f13c2 0x386a027c10b133e) (w 0x13bc58b8b6f1a06 0x166c02785e51586 0x3144e0803f156a 0x42c4cf80eb022e)) (q (w 0x31e42668bb6809f 0x8fa079c59b1412 0x25e40328d89006e 0x114c024811d02ea) (w 0x4ac24a8ca10876 0x42c4cf8e2703e6 0x178c0798ab4806f 0x30ec23489e1006e)))))) (q (q (q (q (q (w 0x267c50e839b073a 0xde06f80070216 0x166c2f289db1585 0x45c4e0803f156a) (w 0x314085899f01d6 0x3ce00380df006e 0x3cc082c0490099 0x270401f8121156a)) (q (w 0x3ac08b80c5009e 0x267c50e8007006e 0xde22980df0216 0x2b0c00a80e71069) (w 0x278423486230c5a 0x414090812b1c7e 0x42c4cf80eb1ca6 0x319a027c5b508a6))) (q (q (w 0x99c41a8ac30c46 0x11cc2348c6d0742 0x39e2da810b133e 0x2bdc49b8a110f41) (w 0x39a079c7811bc2 0x13c07989e102ba 0xb2c229810b133e 0x31b413383a0809f)) (q (w 0x3272073c47308d2 0x2bbc56189790466 0x39c4f08611023a 0x39e55a810b133e) (w 0x3ac08b803f1381 0x1cfc6ba85c501ce 0x2bdc46d89370f42 0x4cc1d78049111e)))) (q (q (q (w 0x42c4cf804f156a 0x5201fc4530f02 0x2ad4371861f16de 0xfc2f285e31586) (w 0x247a01fc10b133e 0xde401f804f9412 0x1d7c1b387690ed6 0x1c06f8a1d006e)) (q (w 0x1dac1bc804e806f 0x19a429d80ce807f 0xdbc1d8404f8cda 0x184413c826908c6) (w 0x4cc3c085c5094e 0x1acc02d40cf80d2 0x228c2dd80ce80b7 0x253c44888d50576))) (q (q (w 0xec43a087a0819f 0x21643fa8af7127e 0x23b2073c7810556 0x5201fc0c5007e) (w 0x321a079c6e30c3e 0x41603589790466 0x2ad4277859b0669 0x267c2f285e31586)) (q (w 0xfa0bbc03f0216 0xec20bec59b13b6 0x1d045858af70566 0x1e040268e831062) (w 0x1e4c633404d8412 0x48409581c98ab6 0x3ac08b89c1009a 0x267c2da8ac3106a))))) (q (q (q (q (w 0x2b0c41a8bd90216 0x267c50e85b502fa 0xfc00380df0216 0x3b4067404d82ee) (w 0x3a0c18e8943126e 0x9a420a87a103ae 0x2a4413c816707fe 0x2b0c10481330f02)) (q (w 0xec4151804e819f 0x2edc25383670ea2 0x224441d890311aa 0x24dc03480eb01da) (w 0x75c74189431272 0x16c5678d75035a 0x2b0c10480cf15b2 0x1e0406f8a1d1522))) (q (q (w 0x13e085899f0266 0x33e0858105133d 0x162c03883770691 0x27844bc8bb7015e) (w 0x27942d8820501d6 0x250c41d80cf02ea 0x2b6402d8acf035a 0x4cc01b8a1d045e)) (q (w 0x2ad4027810b133e 0x340208177009a 0xfe2448007007e 0x13e251869115d1) (w 0x35d456c86c50075 0x39c0eb827915d2 0x7c4113897900d6 0xe841bb8245009e)))) (q (q (q (w 0x389c4e081170736 0x13455a8133007e 0x267c50e803702ee 0x1c3c080df0216) (w 0x75c3058830800f 0x1f7a01bc5e302ea 0x36aa01dc7910f72 0x235c0dc403f8c62)) (q (w 0x13e1b886be809b 0xe202dc0751685 0x1d7469e40af81ca 0x27e45658f231542) (w 0x1eb2067c2790762 0x85a064c2e30192 0x3a6c0e140df8c56 0xec44ee81210c6a))) (q (q (w 0x1e1413c89f9012e 0x2864200878d06d2 0x3c8c56583e707aa 0x33c50c40e58f1a) (w 0xf54099878706d2 0x39455887a7149e 0x2492067c3e71336 0x33a072c115020e)) (q (w 0x27ea057c0af07d2 0x15d432540cf84f2 0x41624e88b681cf 0x5b2057ce45015d) (w 0xca414e416783f6 0x5f6001899e82ef 0x33e1b48785019d 0x1c6c1528d950f59)))))))) (q (q (q (q (q (q (q (w 0x72e0018ab08387 0x1220e1c1c31541 0x24ac22983631f16 0x1ecc31088bd0e56) (w 0x7fc41e820c8093 0x27740958049157e 0x1260018ab11b6a 0x8be0758bb11541)) (q (w 0x1242f281c3157d 0x1260018ab1045e 0x37c1a38dcd0f59 0x1e4c310859b01bf) (w 0x17945588abf1542 0x188406f41c38bc6 0x37e2cd8793157e 0x1ee431581a71741))) (q (q (w 0x2a8458580de834f 0x162c4ba423d8092 0x814304823f8cae 0x2584106841f03e2) (w 0x3d4177842710fa 0x98609983690f02 0x9844de822b0e91 0x8f45588b0b157e)) (q (w 0x2b540248ae90386 0x1eb2024c0af15ce 0x3e3434f41c38c56 0x1a9457b809704e2) (w 0x7fc0b88e831062 0x8bc27689dd0256 0xc6e08ab11b6a 0x1dcc3c085e51616)))) (q (q (q (w 0x1e441b480af15ce 0x26ec558423d8092 0x2a82130c7910006 0x8fa04ec621013a) (w 0x20e46e181f1040a 0x12444de82ef110a 0x83421389bc847f 0x196407581f10456)) (q (w 0xb8c2c084c70b66 0x4cc2f18aa1047e 0x984574809d1562 0x2bc573823d157e) (w 0x2c2c57340498092 0x37340e1409d815e 0x1e4c152859b18ce 0x1e4c31584b4847b))) (q (q (w 0x2ac411e8aa0847f 0x2a8211ec09d0006 0x9860018ab1054a 0x1eb46e6859b1541) (w 0xc55888cf04c2 0x139c2e7885284c3 0x1ecc11e826109da 0x2740018ab10f26)) (q (w 0x32f417185f6813b 0x32211ecabf0462 0x8f2064cabf197a 0x1244cd823d813a) (w 0x130c5ab89248093 0x23bc5508b8f0c26 0x98601c83db0462 0x18ec0648de31501))))) (q (q (q (q (w 0x18240758b048193 0x98e26383470b66 0x9a61718d910f59 0x167455885e304c6) (w 0x7c43c085930b36 0xa2611089dd0256 0x140a151c06b03ad 0xec7c542b389d6)) (q (w 0x2ac40e086df08d6 0x3ac6ba89db13d6 0x34f45a38925002a 0xb8c2898d910b5a) (w 0x8844ee822b137a 0xe41448b6f1632 0x1d2455082611336 0xee0578ae70092))) (q (q (w 0x2bc5738b471615 0xec55f80490072 0x12604e8abe8077 0x62204ec6310385) (w 0x2a820e0ca3d03fa 0x7a20e1c3751ae2 0x3220f4c1eb0ad6 0x32da0f5caa10466)) (q (w 0x48458c846f1a4e 0x16c40ba803913ba 0x7f6102800d008e 0x2b5468587b71f49) (w 0x2ba43b785d70f42 0xf1401c4261853e 0x20ec02381fd0513 0x25d403582611286)))) (q (q (q (w 0x1446f689bd03d6 0x2a842f1877f053e 0x88406441eb95ce 0x2a842f18e9f13ba) (w 0x7f601c89431076 0x7f44de822b0191 0x1ca449240c99542 0x18c02a850483fb)) (q (w 0xf1426181fc84c3 0x2dba0fecaa1053e 0x37e426687ad0b82 0x1a9468586fb0cbe) (w 0x3242eb87a115aa 0x178c55081eb03fa 0x144574876f0efe 0x32614f8ae7149e))) (q (q (w 0x14320f5c1590cc9 0x32e401884ed0dae 0xc62678581033a 0xc43d6882701bd) (w 0x1eb2018c29f0c76 0x249401883f116de 0x166c05a851103d6 0x3245588aa10f36)) (q (w 0xdf45d94031949e 0xf341dc828b124a 0x21440c840c988e2 0x2fc1e8894f104a) (w 0x1c840f986df0072 0x240c5ed8255137a 0x250c49c89371076 0x2b2c7c5865d0f42)))))) (q (q (q (q (q (w 0x36475f8e2915aa 0x1dbc544837d01c6 0x2a843bf83cd15d2 0x78c55885e308e2) (w 0x2864064812100a2 0x37e2d68aa0817f 0x1b7c3018db91f15 0x3ac65d89bd0572)) (q (w 0xc7c14580f101be 0x2ba43b780bf124a 0x2ac423883cd02d2 0x2864064805103c6) (w 0x56c0aa8924817f 0x286406480bf13ba 0x3261108748817f 0x37e1e686c1078d))) (q (q (w 0x1d6c4de8f8b0e41 0x2a8401c8f871bda 0x2ac464881c308e2 0x3244ee80df03c6) (w 0x28641e680bf0102 0x293c57381690062 0x329c0a289248063 0xf3c51e8aa10382)) (q (w 0xc44cd40bf8462 0xec5278049017e 0x22847904031815e 0x12663f80388077) (w 0x2fe3bf877d1555 0x13d2064c3551099 0x14842c485070552 0xce265800d0066)))) (q (q (q (w 0x17d450586ad1531 0x2e62071c6a50066 0x2a644a18427049a 0x178c3d089af1416) (w 0xe04024876f0efe 0x1b1401985f48323 0xce0718a950322 0x37cc55283cd071a)) (q (w 0x37c76640e380a2 0x148400686d30102 0x38dc01940818996 0x2a942c4808101c6) (w 0x3b22019c0511be6 0x3403f86330d16 0x25aa040c4cb0a42 0x328c50589d1023a))) (q (q (w 0x38e2f18a9481bf 0xc541108c910781 0x2044c680330072 0x179c27a40339be6) (w 0x162429080331972 0x42019cdf3001a 0xcc23886fb1c12 0x3a7c01c40338062)) (q (w 0x250c68489cf1076 0x21c2eb8233043e 0x21e49781690bc6 0x21c498823109b1) (w 0x12ec1f1850511d2 0x64154876f0972 0x382400a8e1b002e 0x1443ca84710df6))))) (q (q (q (q (w 0x14c1dc40198b12 0xe3400c408780aa 0x660198031006a 0x56464b8555074d) (w 0x2c5c00a41c18f36 0x70e3cd81610dc6 0x1e6c0e08621096d 0x6601980190386)) (q (w 0x34aa0e0c16116e9 0x70429181590b46 0x70e0ac85228383 0x3645c082a91535) (w 0x354428a8a9a83c7 0x78c291806100a6 0x1ca40b241e38b12 0xa0c11880d90572))) (q (q (w 0x5961c68cbd1702 0x25b20fec45f0071 0x37c4e98a0d023a 0xd7c22040df81c6) (w 0x250449487a08597 0x1df434380df1072 0xf345fa40df81c6 0x14c4c682cb01be)) (q (w 0x53c0ad805f00b2 0x2a943b781210b12 0x64454a405980a2 0x1c0c01c8f810323) (w 0x8cc1af809b062a 0x144552876f01be 0x2a0c749409b8d0e 0x26c1ad86d310b6)))) (q (q (q (w 0x55407080d9131a 0x16429184f5028a 0x14842c481e30d0e 0x3a02cc1650242) (w 0x3e1e686d30192 0xf0401c838d0321 0x3e043818051154a 0x9c4484409b8e06)) (q (w 0x17d45578a0d1552 0x9ac386837b1946 0xd5429e869101be 0x2a6c04d833706be) (w 0x144552876f017e 0xf0401c84710f2a 0x43c2f38059001e 0xd54760829a817f))) (q (q (w 0x50c25583b90a46 0x11bc00783cf147a 0x1b2c4d040df8442 0x17d47c08191085e) (w 0xd7c1aa869104d6 0x2634154809b0696 0x88418a803901be 0x2a9400780bf08de)) (q (w 0x3e02c852100a2 0xf0408d859f16dd 0xe3465e8b810462 0x640e08059001e) (w 0xa02007c0310066 0x661e28327087a 0xd2c348842f19c1 0x40034033842a))))))) (q (q (q (q (q (q (w 0x267a000cab5154a 0x246c6ae40078216 0x24ca028c4a50806 0x31c307807b02b2) (w 0x1cd436283df0e16 0x2a5a02cc58d0e6e 0x8dc0bc809b8b5a 0xcac68a876300b2)) (q (w 0x31b468784a10e32 0x794028843b0872 0x117c1e0872919b6 0xf143ca847101d2) (w 0x1f9c085405986ea 0x183c03d81c2817f 0x1b141ef870b018e 0x8dc2c687370e6a))) (q (q (w 0x117c1e081e5017e 0x10e421d83c501d2 0xcac148842d0d22 0x336c02c8c6d065a) (w 0x336a02cc375078a 0x164238872900a2 0xdd41e2800f0062 0xc401c80190072)) (q (w 0x166001806e8033 0x22fa037c003154d 0x1834748407b8a76 0x161c32c40bf856a) (w 0x9345df878a81bf 0x43e0188a6681c3 0xe20aac845157d 0xc243854165906a)))) (q (q (q (w 0x6760ce80108323 0x384c09e80291001 0x27cc1c383890832 0x22444048c110762) (w 0x1e1c1b483a3000a 0xebc02783aa8053 0x181a027c3a3000a 0x224440482730eda)) (q (w 0x9341b483a3000a 0x249c694413d8f0e 0x70e72080388383 0x21fa0f1c2451815) (w 0x366c22542738266 0x348a140c5810af2 0xb2e58c81190f6e 0x300206fc22901bd))) (q (q (w 0x112a169c71d0c62 0x111473342d7802a 0xaf47c842e182e2 0xb8206fc0df0ca6) (w 0x26bc4e8842703e6 0xe2024c3810092 0x34f441642bd87c2 0xbb62678eee85c7)) (q (w 0xbd63da803d0b59 0x32e217dc43b0071 0x14947ca43159d56 0x1e2430d8216863f) (w 0x391450c42179c9a 0x2bcc2b38c008643 0x395a193c7930c62 0x16ac017862b09ae))))) (q (q (q (q (w 0x1f3c58883311526 0x28343c9859b064e 0x2872195c7b30006 0xc8450d832b0fce) (w 0x1a446fd432d9416 0xcd63c086e4865f 0x15f4474861b0ca5 0x8c419fcef70cb2)) (q (w 0xd0e1968a0f1432 0xc1c1a4cced0071 0x126439a80f9066a 0x114c577849b092a) (w 0x12cc70487170d4a 0x3e62f181f10b12 0x164c36f8d3d1f01 0x23a45c0826301d6))) (q (q (w 0x178c07c8b350c36 0x28743b78df3141a 0x4ac4d28a0b0656 0xcfc0f8847f0456) (w 0x280c3be83431302 0x2864154800f1426 0x286c244832d141e 0x2d4c17740f98642)) (q (w 0x133424642639c92 0xcb635c87d28657 0x193a08bc1170071 0x188416a88e90b0a) (w 0x1fa450e871b1432 0x281219fc3211436 0xcfe19f80f981f2 0x28321a1c7e901f1)))) (q (q (q (w 0xd0c50e8003067e 0x3e219fc3211436 0x3e619f8a0f0fda 0x3e607c83211435) (w 0x259a190c6350bf9 0x120c2e3433f87ae 0xd3e1ed80388687 0x227a1acc121160d)) (q (w 0x96401c436382a2 0xde61ce803884b3 0xe21ccc39b0071 0x10b401c439b8796) (w 0xf1621c8038873b 0xe2089c1130071 0xe0408d43a18742 0x47e1c0811e8237))) (q (q (w 0xe2084c1090071 0x46401c43938726 0xe561ca80388233 0xe21e3c3d90071) (w 0xf2401c425f84be 0xdd61ba80388793 0xe21e5c38108a1 0x99c01c437786ee)) (q (w 0xf5e1c083f684cf 0xfb21ecc38107e5 0xe0413543db8702 0x9be1c0826e84d7) (w 0xe21f0cb2f0071 0xf0401c43e397da 0xf9e67980388783 0xe21f6ccfd0071)))))) (q (q (q (q (q (w 0x31bc01c43ef9876 0xfde1c08d4887e7 0xe21ffcdbf0071 0x2c6401c44018986) (w 0x10665a380388807 0xe2211cce70071 0x2fac01c40e981d2 0x10e645d8038885b)) (q (w 0x17020dac1b50071 0x76401c443b8702 0x10f64f8803883b3 0xe2080c1010071) (w 0x1fec01c444192a2 0x111e43a8038888b 0xe2225c6130071 0x367401c44519932))) (q (q (w 0x11861c08ca488bf 0xe2231c8f10071 0x2df401c44699c1a 0x11b6268803888d7) (w 0xe2239c3811ec9 0x52401c447f91be 0x12062b180388293 0xae2246c67b0071)) (q (w 0x2b7401c42b98702 0x125639680388923 0xe224fc5130071 0x2e6c01c44a3904a) (w 0x12ce3948038894f 0xc121dac3b50071 0xe0443943058702 0x10162028038896f)))) (q (q (q (w 0xe225dc9c50071 0x1b7401c410b8216 0x1e0038038897f 0xe2000c0010071) (w 0x14401c40c5818a 0x10a6214803880a3 0xe2261cb790071 0xe0419540398596)) (q (w 0xcae01a8ab28597 0x21aa1c0c7e914b1 0x20bc09f845b08ba 0x3b72005c00b1002) (w 0x17ec28d413f81ee 0x9a2265c78504f2 0x9a65c08ae7042e 0x38a2268c5790a59))) (q (q (w 0x15c22283b50ece 0x15e25185030a1a 0x152a1dac7930a39 0x37b47d644458bc2) (w 0x1146118845089b3 0xc26fc7eb15d5 0x139e0018aea89c3 0x13e66f681070a45)) (q (w 0x14440078db7151d 0x141e0f587a70b36 0x193c2c582350ca5 0x32cc00886190a27) (w 0x1e6c05a82f91bda 0x2d615285070b36 0x144405a84b91a69 0xae205ac1eb0b36))))) (q (q (q (q (w 0xf400b41eb9b6e 0xae408d8b170baa 0xa942cd87591b6e 0xae659a8924807b) (w 0x3cc0b1855510d9 0x2c5c681801482c7 0xc428942f989de 0x12e417c85d1166a)) (q (w 0x166c0b18db70b56 0x12d2283c2a5016a 0x2c5c00b8619007a 0xa94009849f01b2) (w 0x166c6db82b8802f 0x5c283862316e6 0x12e40a882f8802f 0x166c65981030b56))) (q (q (w 0x1624662403d854a 0x1e4c0798163124a 0xf400b8ded020e 0x16b415280b50b36) (w 0x1d4c3ab40178b36 0x24dc4488bdb075a 0xbc42a6403d9286 0x1ee431587da816b)) (q (w 0x383c2e940d98f26 0x41e00b8a5881e7 0xf20b1c75f06f1 0x1a5201ec2790f0a) (w 0xf45ed84531cfa 0x22240b8403d926e 0x9dc09c83b08573 0x1bd4362867c84ef)))) (q (q (q (w 0xd2c25242f18992 0xaac010894885f3 0xeb67228ab28043 0xbfc398449f9562) (w 0xac2cc42ff9896 0xae1b48c471292 0x91a22ac455059d 0x91e3c0831b063a)) (q (w 0x961e780250075 0x19a45c4807b1d21 0xee32e86a70ee2 0x1ee55880350759) (w 0x3aaa18dc0af0655 0x141428686b309d6 0x166c346893b099a 0xa4a1d6c75d0ec6))) (q (q (w 0xc1437f810f0912 0x1b141d682d7085a 0x1334127850d0d92 0x1a3449d859d0ece) (w 0xb2c3648b58849f 0x55c2a18708860b 0xd345ce8b6504ba 0x16743b3875d099a)) (q (w 0x42182c305049e 0x1f9c55f40118abe 0xb2c3628390869b 0x1a342ce824f0502) (w 0x157c16b4281860a 0x1b345b285090a86 0x24ec2ce8767099a 0x42165c24f0d1a))))))))) (q (q (q (q (q (q (q (q (w 0x1d9c284843b181e 0x1b142cd81ca8023 0x24ec26682810022 0xb2c346859d049e) (w 0x2972008cd3d085a 0x3e7c08d41cb8fd2 0x16ac2d987670b3e 0x93e3628011099a)) (q (w 0xbc403b8e710029 0x1d9c2ce843b097a 0x13342d58c5d04aa 0xaca127c24f0d8a) (w 0x1ac2140c0150af6 0xace266824f0946 0xa0614085830a01 0xb2e23687670805))) (q (q (w 0xb2c26682810565 0x290a127c6c5049e 0x93a139c3b304e6 0x267a127c4cd0cf2) (w 0x167416b42b389f6 0x7ec4ea42cb8b3e 0xbc609982e085af 0x1c1a182cabd0fb9)) (q (w 0xc559406180c2 0x109c07a82f08723 0x93c57342f18412 0x9e418b816c875b) (w 0x185422243178266 0xe6c24643b38bc2 0x10ee3c48330885b 0x2e22222c8130125)))) (q (q (q (w 0x43a236c9f5175e 0x12f2246c4891be6 0x12dc3ae859f062a 0x295c2a08b8116de) (w 0x3e746a0869b03da 0x2a8c5968d130832 0x1640b480af0f66 0x2f4421841ed891a)) (q (w 0x122431d8003131e 0x3e20f6c1ed12fa 0x11843e7431587ca 0x1462218c7b31eba) (w 0x116c58744619006 0xf961f28bd2891b 0x3e21c0c3811549 0x1a411c437f86fe))) (q (q (w 0x391455844a381ee 0x27642778c9a896b 0x100c00b84b909d7 0x112c008847f0802) (w 0xc6c2cd83ed069e 0xb2616480f887db 0x1144200c3ed152d 0x4041fe89248807)) (q (w 0xe62080c34f0462 0x40454b43fd855a 0x406201831b07da 0x5ea1f6c4bf0fb9) (w 0x404200834f0462 0x42a080c7e70636 0x1d5a080c1010832 0x6d4551417b8bde))))) (q (q (q (q (w 0x2a8a080c1010636 0x10e40804401875a 0x1d941cc41018636 0xe663f3810a8637) (w 0x12542318403952e 0x12921fec34f07fa 0x10e657782e719fe 0x2a8a225c34f166d)) (q (w 0x70e1a781c3092a 0x70c3b583e11545 0x132c55c41c38896 0x1f9c55b444b948a) (w 0x11ac211839888a3 0x1c4422581c3069e 0x129422983670e1a 0x96407c84510d22))) (q (q (w 0xc6c1bb843904ce 0xd3c23584230216 0x118c0e183fd06ea 0x13f40a442678922) (w 0x100c13387310e6a 0x108c3488439060e 0x118c1a7831b08d6 0x70c1fe83770922)) (q (w 0x99e3f38a968293 0x118c20c834d0215 0x2a8a0a4c1490386 0x10cc01841c384ce) (w 0x1ee438581a884cf 0x376438c88690c1e 0x70a0d4c789187a 0x159438c8c2d049e)))) (q (q (q (w 0x524156810b078a 0xe74348844704ce 0xf840e1431b8292 0x70e4e686390be2) (w 0x1c2c33b816307d9 0x6a430781c30e6a 0x159457787191bb2 0x42c1e281010b6a)) (q (w 0xc6c1338149055a 0xe74348834f1752 0x9e420a410b8292 0x42e085823c8293) (w 0x2e3a0b1c3ad1599 0x16a0d4c10b0866 0xac454b41c38432 0x44c08083e9071e))) (q (q (w 0x3e2080c1a90216 0x2e8464d407380e6 0x3e2085c1510f26 0x369c08541a9858a) (w 0x8f60ea8c168217 0x18c41d487611bfd 0x1aec2a18b970563 0x36448d8d69072e)) (q (w 0x339435142c58e22 0x11d423887610bba 0x13cc1508dff1602 0xc6e3c887110c62) (w 0x12ac1de8153046d 0xc6c2f38b96869b 0xb1638882c501b2 0x264403281f10ab1)))))) (q (q (q (q (q (w 0x114c08083e308d2 0xc6e2388a4515de 0x7ec12b8c271365 0x2b0c553877f04c6) (w 0x2141f2425780de 0x9c412b899104c7 0x236c2e184db1466 0x3e418d8b0d111e)) (q (w 0x4ec229877f08ca 0x11c45228aa713aa 0x198c037819107be 0x2bbc3888731060e) (w 0x16344b78e4d1582 0x11dc30486b90c82 0x1ee46ff85f3058a 0x179c48d80a7172e))) (q (q (w 0x14fc12680d684af 0x240c13180f91e6e 0x26440808b0d1116 0x1ba418382570bc6) (w 0x1c4433186b90e62 0x1dbc3bf891b0f22 0x2bbc229806f1586 0x4ec23a8e4d1582)) (q (w 0xb14553847713aa 0x14ca06bc471148a 0x11c406b8ab7073e 0x27345cb40d788ea) (w 0x1ee448d8c810c82 0x1c443c880d70fba 0x95e09d88c481af 0x341a06bc6b901ad)))) (q (q (q (w 0xbd41d34263879e 0xb16277859b054a 0x2c3c09d8537111d 0x2bbc25442f58c22) (w 0x2d2c7268aaa8637 0x2cda1a7c3a30f0a 0x81c4ce43778736 0x16ac47e438f937e)) (q (w 0x20721cbc4b9097a 0x12bc2368125025e 0x179412680b90376 0x3e2092c6ad02ca) (w 0x1e1c1a7412f8da6 0xe662c484d0869f 0x1f5a1cdc0030969 0x1e541a1439d8202))) (q (q (w 0xe7e3c08b0c8687 0xb4a08ac1150339 0x1e04628419d8f22 0xbe623a82f885a7) (w 0x1af21d1c47510d1 0xdd425d43a9849e 0xc863c98320877b 0xc1219fc78f067d)) (q (w 0x179416643058f2a 0x37e11480de859b 0xda114c4791341 0x1de401440378efe) (w 0xbae3ba82ea8053 0xeca1f0c7811311 0x8c00543b38f06 0x8e36880f88017))))) (q (q (q (q (w 0x3e21a8c35101f1 0x96407c425b84b6 0xd161a280f884b3 0x3e21adc35b01f1) (w 0x1b1c07c43e38daa 0xfb635d80f887cb 0x3e21e6c3cd01f1 0xd7407c43c7878e)) (q (w 0xade15b80f886bb 0x3e2041c08301f1 0x1f407c4085810a 0x1e603c80f880fb) (w 0x3e203bc07701f1 0xf4c07c425f84be 0xa1614280f887a7 0x3e2143c28701f1))) (q (q (w 0xa3407c428f851e 0x97612e80f8851b 0x3e2145c28b01f1 0xb0407c42bd857a) (w 0xafe15f80f88583 0x3e2163c2c701f1 0xa7c14c40f98586 0xa6e14f829a8533)) (q (w 0x9aa136c29f04d9 0xa7c1b0426b853e 0xd8614f83f48587 0xf621ebc29f07ad) (w 0xa7c1ed43d9853e 0x1a04183826a853f 0xd6c163426b8cfa 0x4bc04180c087b7)))) (q (q (q (w 0x9623880248183 0xfd63ca8d4d0775 0xd6c1fec3151151 0xca619482988807) (w 0x10661ba83c90929 0x130a211c0230f55 0xf3425544398f12 0xc4427a852a888f)) (q (w 0xb601683aa8897 0x4cc13c851b0d86 0x1e8402c8d7488a3 0x118e1e3800080b3) (w 0x2b3c3d0819f02d5 0xb22234c77d1aea 0x9341ad846b825e 0x2a941278acf0002))) (q (q (w 0x9c412b4479848a 0x4bc1e680f914a6 0xa24529447f86b6 0x11e423f8451049a) (w 0x22e402580bf048a 0x7409885911006 0x18440eb8e8300ca 0x2b3c0968a9103fe)) (q (w 0x24e448189431122 0x1e8449b8bdb11aa 0x35d434384b10bc6 0x1e0c2da8aa5049e) (w 0x1ac5318978803b 0x3bdc70d40bf8b12 0x278459288e70c3a 0x250c41d80bf0b62))))))) (q (q (q (q (q (q (w 0x162456789c1035a 0x1224552824f071a 0x2b0c4fb8aeb0bc6 0x2ad4000828914a6) (w 0x27dc5758463000e 0x5cc00f838a8003 0x97407c401f81ee 0xf341ed40bf86a2)) (q (w 0xf6e1838d6682e7 0x43c0578d5f14b5 0x11fe1e384a488f3 0x142a176c00d05d9) (w 0xa6a248c085025e 0x40c0c4449587ee 0x6340a783968313 0x5140c4418d9b32))) (q (q (w 0x63404383968313 0x71c07f8396810f 0xf3c11189171996 0x96c15f40ff82a6) (w 0x42e039810a831b 0x71e14581610771 0x118225ac011152d 0xe2a168c6ad05a2)) (q (w 0x111a1b6c0ef06da 0x29741ad838b88e2 0x69c46744478fd2 0xa945cb41a79bda) (w 0x2a9c6fa81a708c3 0x2e5a25cc5e3152e 0x297225dc1a71bea 0x1fa425ecabf01ae)))) (q (q (q (w 0x2e045b18b96897f 0xc540c744cb821a 0x2143f48a5d17aa 0x13460378ac3021a) (w 0x306a279c0d7157d 0x2d4c7da44fb879e 0x9e409d87c705a6 0x275427d8a450172)) (q (w 0x12fc55c8abf0166 0x13443f48a5d17aa 0x2b0c5538011156e 0x4345c084bb00de) (w 0x1fa456144cb8996 0x12ec27ec06f09a3 0x40452e810d1702 0x12e625c89910996))) (q (q (w 0x1f7c38684531ed9 0x2914355827901b2 0x13b409081531572 0x8fc31587b909b6) (w 0x2a5a25dc793119e 0x18c42ea44b98972 0xe9e11f83a7172e 0x12e4276c3651581)) (q (w 0xec42dc87568973 0x9e43c18af717b6 0xc9c4388b968a0f 0x166c3f48ac31f1e) (w 0x12f626884bc864f 0x2b046fa84bb08c1 0x1bc25e44619c9a 0x11867268ac108c2))))) (q (q (q (q (w 0x160c14084f50a05 0x1b9a25ecb97098e 0xa6c2a78a4514de 0x142c260871900ca) (w 0x2adc28188c11046 0x35bc45244d19572 0x4f46e88a4506ce 0x13fc4dc89071012)) (q (w 0x1aa455d84c1099e 0x16bc0088ab71572 0x93468e84f509a2 0x1fa452e84270ef2) (w 0x2a9c55f84bd0b3a 0x4f60088ab71586 0xda47da850710f9 0x5aa268c6a90cba))) (q (q (w 0x9c4070870d1216 0x1d46b786e70fba 0x12f43dc813d001a 0x1e5455f84270d52) (w 0x2ae43f48a5d08e2 0x4f60088ab71586 0x11c409e89cd0899 0x2afc52e84d1148a)) (q (w 0x2a9c0088ab70fd2 0x2b0c21384611572 0x2b0403784b91366 0x34742d9413d9796) (w 0x2e5c2638abf0502 0x2b0409e8df50976 0x4455b413d9796 0x36dc2758d1c889b)))) (q (q (q (w 0x11863c9859b0b5a 0x9c43b28d1b02d5 0x11c43ca86e7114a 0x3844858c190977) (w 0x12f60088ab71966 0x1d9445281790b59 0x12f452244eb8ec6 0x12fc52e8ab909a2)) (q (w 0x442138ab70fd2 0x1184553806f1586 0x4f435284b91366 0x167c19f8396827b) (w 0x4f4276433f8ed6 0x118614d83ba827b 0x10644b383f3128a 0x4043ca83c906ea))) (q (q (w 0x6d427e43c98226 0x40452e84391582 0x1a8209eca97027a 0x2b0a0dac4f1051e) (w 0x1fa4467862b058a 0x2b02147c4fd064e 0x2a5c09e828f06fe 0x53c14586e6851f)) (q (w 0x34942f78c10858b 0x114c238870d148a 0xc0c18384a50e62 0xb1c164826f04e2) (w 0x4bc55c8b7705da 0x2adc55f80d706b6 0x2bb43bf8011010a 0x4f418a8101154e)))))) (q (q (q (q (q (w 0xa3c52e83e91582 0x3240a883a6864f 0x11c45778475053a 0x13bc14e43e981ae) (w 0x10245cb834d1776 0xfdc29c83cb0c56 0x12ac0178303045a 0xb1c16483e9094a)) (q (w 0x404042812f0012 0xd6c5d480d70f26 0x4f425c834d862a 0x2afc193828f14ba) (w 0x233c5b78b96827b 0x10f2147cdf50b36 0xa3e2cd828f09de 0xa941d381eb1761))) (q (q (w 0x4f425c828f0b36 0x2a9c2f184ec83d7 0x2a5c09e899103d6 0x1cd461f812e827b) (w 0xc5408541eb8e72 0x5ec63b410b801a 0x9ae3b3826a82f7 0xee41df8435058d)) (q (w 0xee414282e6851f 0xc9e6ad8abd06f6 0x11321d3c3510591 0xd945608a9702d6) (w 0x4bc1768d6e82d7 0xc540428abf0316 0x2292162c2c51a3a 0x203417b43cb86fa)))) (q (q (q (w 0x9c468d816a85ef 0x11c445286e70eca 0x175c49b8bdb0f2a 0x1dbc2798ab9027a) (w 0x2b042da806f1586 0xac22643e986ca 0x2a5c09083e9148a 0x240c4a1880910c2)) (q (w 0x175c49b8bdb1272 0x13cc55c813d0202 0x16d40378ac30ede 0x12aa015c3651582) (w 0x2afc29e87dd09d6 0x2f6c54b816b0e1a 0x11c41e78795126e 0x224401587a5148a))) (q (q (w 0x1dbc09e85d71286 0x2ae42da806f1586 0x2b043bf810109e6 0x3c4391416b86ca) (w 0x514499816b04e2 0xf3c23883e9029e 0x224401587a5148a 0x4f42eb8943152e)) (q (w 0x1bc561876f0efe 0x4041b28ac10b6a 0x2dda015c4f31572 0x13cc1b28ac1096a) (w 0x109c122869681e3 0x26cc164836913ea 0x132c1ad812f148a 0x3c454b8abf058a))))) (q (q (q (q (w 0x2b0c3b7813d010a 0xd9456085b500de 0xac18a84f30202 0x3c60a283ca8057) (w 0x72a07dc79501f5 0x2b040378ac30056 0x6a2015c5b506ca 0xa2c03b8145851e)) (q (w 0x133413585aa829f 0x944334416b8d92 0x1f220d4c7770dda 0x240c4a686690706) (w 0x72e3a8874d0e7e 0x9ae5bb824f157d 0x2e5c37c82ff0fa1 0x1e446ff87110c56))) (q (q (w 0x1bc55f819d0f66 0x67635284bf1586 0x6760ce826b152d 0x1c9c38a8d410f99) (w 0xa3e3158b9684d7 0xba162c1211f45 0xe0e03782ff8f26 0x2cb204dc0eb0135)) (q (w 0xafa1c1cabf0706 0x1f4138835b062a 0x4844ec83b10f4a 0x2e5a1e5c10106d2) (w 0x8fc71f83e98336 0xf2c54b87930b36 0x2eac1c380eb048a 0x27d44a188911012)))) (q (q (q (w 0x1df43b7813d06d2 0x40420980d71572 0x2a5c26b86828797 0x24dc5ed84bb156e) (w 0x3e1c3be813d0f42 0xc0c18483cf08e2 0x32ac173862b0c62 0x22943b2837b0746)) (q (w 0x1dbc1e58a4502a6 0xf2e3c980d71572 0x93420cc24f156d 0xe141b38bb3079a) (w 0xfa21c2c4710712 0xe8c6ec87b90c62 0x3ac07a89b3085e 0x1e4c54b859b070a))) (q (q (w 0x2a5a1c4c4710826 0x37643dc8631022a 0x39e44d9842f0746 0x5840af893313aa) (w 0x20241c4812102b2 0x4f473089431076 0x35c55c877d0ede 0x11c41e589910f26)) (q (w 0x26c19a41158032 0xe8c4ea81f30ec6 0xbec2b283211366 0x1e4c3b7813d078a) (w 0xf2c4c88115148a 0x94455b409b9586 0x6ec22d83e506a6 0x2e5c0958e491902)))))))) (q (q (q (q (q (q (w 0xc843dc863113aa 0x11d41d187191bb2 0x10bc21f830f0696 0x302c07780f71366) (w 0x26c733836905de 0x1e844a188911012 0xf2c4c88115148a 0x4f455d8a750826)) (q (w 0x2ae43be8ac30ede 0x3e204dc79301ae 0xd4c097842503c6 0x75c22d80ef00ca) (w 0x12a40f88493066a 0x114c1ad82710632 0x2c340dd82d3003e 0x1df43b78abb14ea))) (q (q (w 0x275c4d9883b1122 0x4f44fa89431012 0x226c4ea401f86d2 0x275c4d9801f0256) (w 0xda43c980d71572 0x4f44fa89431012 0x5663c9889a822b 0x2c12581df08d9)) (q (w 0xda413c8c77092e 0x250c40488611122 0x2e09a813913ea 0x2aec0ac89d50806) (w 0x16d406b8ab9027a 0x2c1a641359322 0x4d454b814d13aa 0x16d406b8ab91576)))) (q (q (q (w 0x1292005c991027a 0x1e94229835b062a 0x4544c8800b073e 0x4f44fa89431122) (w 0x2e06b8ab90efa 0x275412c83490669 0x3a423b8aef03e2 0x4f41ad83c708fe)) (q (w 0x1fda08ac1011322 0x24840f883d103b6 0x114c29e870f0952 0x1c342ab831d06e2) (w 0x27fc0a483b10756 0x1e844a1883b1122 0x1d1209ac2790efa 0x11dc3ef803d0ec6))) (q (q (w 0x48409589d50c6a 0x26443d08115026a 0x4f453a800b0202 0x35c55c877d0ede) (w 0x1441dd400b8f26 0x11c414483750966 0x1f2c02f829a807b 0xd6c348835501f6)) (q (w 0x14623884a505f2 0x26cc07dc95312dd 0x250c41d857f023a 0x31e209ac13d1cc2) (w 0x93454b8ab709ae 0x1ac04782ab01d6 0x250c430895312de 0x4e64c8813d1cc2))))) (q (q (q (q (w 0x4e44d984270915 0x7c44ea81350252 0x30ac19087b90c62 0xb6c18783a31bb2) (w 0x2aec53a82710536 0x250c40487930ede 0x35c55c877d1cc2 0x275a094c991027a)) (q (w 0x250c404857f058a 0x7345cb41bb9cc2 0xb9c3158631072e 0xe8c655837d06f6) (w 0x11c43c98f6f0786 0x48408e41cd82b2 0x23c07581cd13aa 0x5644a9896f00d6))) (q (q (w 0x20ec3b781bb1366 0x2ae43be8e611286 0xf340948991027a 0x1e4c012803d00a2) (w 0xb5a094c47101ae 0xd7c1aa896f0642 0xcea0ddc1f10952 0xa4446482e707f2)) (q (w 0xe8c17341cd84e2 0x7344f38f6f06f6 0x7360b084710f26 0x6cc5cb8afd18f1) (w 0x3dbc655862b0c62 0x6ce0b0801308e2 0xed420886310271 0xb740d9827100c6)))) (q (q (q (w 0x26cc0758a97039a 0x2aec0358047011e 0x275409a812302c2 0xf3423881bb03c2) (w 0x39844a1883b00a2 0x4f455c877d007a 0x1e4c012899114ea 0xe1454b404781ae)) (q (w 0x20243b7842701ea 0x2ae43be8e611286 0x25ba031c13d01ae 0x26cc0ac8953008e) (w 0x6ec094816100c6 0x11c40128991007a 0x1e4c04d800b148a 0x2e06b8ac30ede))) (q (q (w 0x39440598229065d 0x1ac0eb812d13aa 0x18c4d9895312de 0x2ae43be876f027a) (w 0xac4c8803d08e2 0x35c3ca8051079a 0x275466c89b2808f 0x308c1bd81fb040a)) (q (w 0xd2c348835512de 0x11c40f884a906be 0x26cc03580fa80c7 0x11c090857f03ae) (w 0xf402883cd00c6 0x1dbc09e84710f2a 0x264406b8ab90efa 0xb4462403d8056)))))) (q (q (q (q (w 0x24dc13c81491122 0x7c3d081151286 0x4f401e8a450266 0x35c55c877d0ede) (w 0x159200fc02b1322 0x26cc17783c51dd6 0x11441ad812f1d96 0x20245ed824f156e)) (q (w 0x1e844a189371122 0x2ae43be876f027a 0xac4c88a9701ae 0xef2016cac3003e) (w 0xf61e28565050a 0x1941c3824508d5 0x18240908037160e 0xf341ad88f7064e))) (q (q (w 0x24dc46a89431012 0x35c55c877d1cc2 0xde0158991027a 0x3d42bf81210709) (w 0x202401b843f1366 0x7c401e8e611286 0x1df43b7813d088e 0x264454b80d71572)) (q (w 0x1e5400f84130056 0x2c553802d148a 0xe0c0ce8abf1586 0x2adc3818b96806f) (w 0x275412680b30686 0x10fc4d987211036 0x250c404801f06aa 0x4f406b8ab90bae)))) (q (q (q (w 0xf63b7802b1322 0x4f45838dd10831 0xe8c3b1819a808f 0x3d430b89b3085e) (w 0x4b41c289d501d6 0x23dc30480470242 0x7c2098a97007a 0x23544a188090f2a)) (q (w 0x35c55c85d7126e 0x2a9c0158991027a 0x291401b80190ede 0x2b0c0058aa7005a) (w 0x2e55f819d0706 0xcc200fc62b0661 0x1e4c16a8871051e 0x29743f48ac300de))) (q (w 0x6e2005cabf0016 0xb543c98871003e 0xae1e68050803f 0x7c016c2ff1659) (w 0x2a6c0a48a40803f 0xc00f8034806f 0xfc00b0fda 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,76171218930241597462020148),(1,2072663),(2,1491011),(3,138546787024920),(4,132506722099376),(5,15033376864),(7,123708011634809),(8,15369674905),(10,119860593524871),(11,15101255893),(12,106115153993780),(14,5111763944700321484170644601167897),(15,139104395985017),(16,59156649663194098976360092661241380869),(17,136905372803112),(18,74357830272877252033568921),(20,8782545832198088765692615363829798),(21,74357830272877252033568808),(22,139104395911361),(23,1139545961829769405),(24,1966273),(25,8892199935573537038484),(26,14362288214),(27,4665479150427130598729029706391574),(28,117110337478708),(29,59156893094199304132117123171017236486),(31,1117015317564457080),(33,4888635188179965238673355136671940),(34,51177732271744540592822693277680771078),(36,4300262072179287357379657932677142),(37,138551350992993),(38,596756922851226724925772922944),(39,6287839163020111044943508718927876),(40,74357830272877252033577143),(43,72544109497569378330771508),(44,930999826210399725391243444312),(45,828750303037956231),(48,9076694405056833142919),(54,19948751844240868136501252),(57,84121834545192),(59,9195020328),(60,79723788017704),(61,1753174),(62,84121834528808),(64,8892344071105664983173),(65,9731907624),(66,10268778536),(67,57430765657760713921413252),(72,959354692231700628),(73,1207024624592855044),(74,76171551115762211568451614),(75,93696104699460626340372505),(78,131956362371276),(79,8892267504963593543837),(83,132506654990512),(84,1085494518219407496),(85,139104395731118),(86,13208413748962578186278),(87,2040001),(88,8892267488467496304775),(89,132505044263071),(90,107598678058756990325628973),(91,132503634845841),(92,3984960646211910934569),(95,72846340952451042572828712),(96,1085476375001964584),(98,9298118361792853803060),(100,1085495067304009901),(103,31133566345106709893292054),(104,869298094525046960),(105,123709018071197),(108,15973703895),(109,299616552193145467007030992916),(110,10367493556174091345942),(111,131956496113809),(112,126038375476230382342807593),(113,963886876610732057),(114,1080981019094589574),(115,871539107576435633693263134737),(116,1085473625417711668),(120,106115154256019),(121,609137834401373061459521863817),(124,8560081975006121230376),(126,262466260464953687277568049156),(127,968380035038945433),(128,12953264180),(130,5111763977345377460464585245401245),(131,123709488103488),(132,117107988783156),(133,7933059324528877953064),(135,1966144),(137,117108257234996),(139,117108525670452),(140,117107988668468),(141,5756068780064155664437),(142,84628054184645643940839441),(143,7822122130718134927413),(145,14647012049144898576388),(146,4624689002255654452962536005640217),(147,287228688692211925017509961747),(151,16175145000),(152,103366958029716727928135687),(155,14647106643980540108804),(158,15033172057),(159,93091567993669817861349381),(160,869298093987979417),(161,869295345141801113),(162,609136623815170812868958421032),(163,9298127371192272715900),(166,118211795476633),(167,74357498024312842293927976),(170,138554573062336),(171,1117025213370474616),(172,1085485720649588893),(177,136353737015396),(178,8412152194057900466201),(179,84625951183758698876117000),(181,9187509990128871710761),(185,72846340790326953545629736),(187,1035932929870848134),(189,257522661627091298389806456873),(190,83571205922840),(194,2352920464969080453205648971374612),(196,7859182270744404107411),(198,55617081735400891926749224),(200,1135037413527748797),(203,14631420108),(204,1032473428561901739074327486470),(207,3088743),(208,1085473625686139025),(210,120410818732189),(211,120410953392285),(212,107599010100150317097590829),(214,13872496534515737878569),(215,15369691349),(218,1071984270166253608),(219,16712122609),(220,981897982156210240),(224,9076843046387410665607),(225,869295893823824007),(226,65968618583419216146528560072083316754),(227,7932955736791659372584),(228,9298127404177554374686),(229,8458074322377402419131193340895253),(234,4575283464424686755886),(235,2454463750953809558968432324689928),(236,139104395567156),(240,84628054238694337497210885),(243,2048763556934763688188181169250326),(244,7637807818416556556438),(245,886437914616764106512886702135),(246,16980385985),(251,6247232244784786599469680049668102),(254,1085489568940482612),(256,711654512695975969),(257,16980107447),(261,2454421654342791547861161648398367),(262,2454389457624683023001919437324308),(264,64382089120540983049650308),(265,614081130122138649675026276472),(267,136905305628891),(269,132506251944089),(271,15100797073),(276,4989982850318530796942535959953552),(279,16107888661),(284,217895582757038166813528195080),(285,71633319388158909175210025),(286,402914927679365975791050091122586361864230),(287,14698602646),(288,11437373174605322534943),(289,26296534901074886576562205),(291,36574101688949639504896047),(295,16175112405),(297,126034501659974902866935813),(298,14295474323),(299,124825059259460919339827231),(300,95118829191208),(301,95118829854760),(302,125905692565544),(303,90718635196456),(304,114362363994247),(305,7932969250889076621465),(306,16175079643),(307,15101075609),(308,1080987619922444408),(309,76473782548161067415642305),(310,1026915284114505769),(311,1026915284114505781),(313,963870386418819095),(314,2150190453584585897409895756611588),(315,93696104699460626541699079),(317,108203325431501441642864647),(320,1085495068176449671),(321,132506252222623),(322,100617059360808),(323,96218475716648),(324,106115288719412),(325,100616522227752),(326,127005875298344),(329,138555110064320),(330,8781695141206178521223),(331,1080969473349263401),(332,819750800901324841),(333,1035923583015108649),(335,7084382990301290471465),(336,132506655113406),(337,20106967047813607907109933848998363153),(338,14430150861),(340,132506655137985),(342,139101174472756),(343,2109588490735310581555671108599816),(344,1085495069049020623),(345,9297843639466133823521),(346,4464598511229095051300),(347,97317987360808),(348,2352977409606350870395089460576276),(349,124825059259460919339827225),(350,136901613223976),(351,6789194543930004275240),(352,8560118009300832780328),(353,7084346957107567919145),(355,8560118009300832550952),(356,8560118009300698333224),(357,117112150016204),(358,299617156656100303720688066582),(359,886396201694690895436865437737),(360,402914429056538945304408870666864053862406),(361,11437526291494960676886),(362,139104395911375),(364,15089733919008555704326),(367,33249260523575288963399721),(368,2535519096039289704697708442468372),(369,1139548160786079954),(370,8783169758512061568340150718996521),(371,12483674284),(373,8458074321168365905515481684746257),(374,8560325195777566638213),(376,309514329519489523862856769561),(377,107598678058756990325727277),(378,240186664045584383773675610126),(379,32038895686787773401235486),(380,1085473625686343855),(381,106115556941876),(382,1022569605757963434224976732191),(386,137454926880940),(392,9298244508218461790415),(393,36573806464465124410597401),(394,106115288473640),(395,17282053248811273806551123588829839368),(397,869298093988085920),(399,139104328909019),(400,132505580961951),(403,828762948294066216),(404,860287595594170409),(405,16644751446),(406,132506655137968),(407,8892199941622662946973),(408,16980558046),(413,14610298719827592028177),(415,75263491534346203352432772),(417,14698340511),(418,106114751782952),(419,15101313229),(423,14362271799),(424,132503030833192),(425,3456759802610970293228846808983953707041439748),(427,623994626140779625236309573831),(428,12618253041644019048499),(429,132504104607784),(430,132503030603816),(432,9150449853405433364521),(433,1040449725718012039),(434,16711942240),(438,11363716796101333032979),(441,292184982837694851586086641686),(442,12282388532),(443,16711606324),(444,828760198978109492),(447,2039848),(448,138552693751929),(453,869295345208918056),(454,132506252222621),(455,9150287705672744706081),(456,139104865665144),(457,103916265185332),(458,101715899752500),(459,9798992004),(460,15101280465),(461,16980582614),(462,106111194005528),(464,846777896022474804),(465,1126035162947657903),(466,5679698654328172285917706078986265),(467,72846340749789059206938664),(468,1135044011872788693),(469,1396149973036613654),(470,136354811519096),(473,6937277362911205783907758458003481),(474,999917329072046230),(476,855785096552431766),(480,106115154231348),(482,106115557072948),(483,106115287646248),(484,623991300893596719630957051945),(486,106115288719400),(488,10330573015638421454853),(489,101717107744808),(490,16712073318),(491,9150449853403419287593),(492,9150418326556760252457),(493,8892375605646959419557),(494,1117009262330716185),(495,138554371768461),(496,2454458795566616587105469020233753),(497,16712015912),(499,959382182505422900),(501,11363649242107862032389),(502,132506789404712),(503,828760199582089268),(504,15369724117),(505,623979815286658157105034461236),(506,1071961177268347046),(507,1135011021691519029),(509,287234733911821991750637297705),(510,869291495643095080),(511,117112082505780),(512,16644874360),(513,1085473623605714984),(514,120410818682932),(515,14295793843),(518,139104395731117),(519,93997782959210404992327709),(520,120410953269398),(522,299614738804488115303301300246),(527,1022570210552941657016003649558),(529,136905372401704),(532,117111746928692),(533,9076883573834039681181),(534,139104932519988),(535,106115557081245),(536,626472017671781807653949505589),(537,132506252222617),(539,1044962121102794887),(540,16711360564),(541,16980582622),(544,139102516387892),(546,1783485376896278532),(548,8486529200182671515712),(549,5111763977345340566994031690154118),(551,1135012122142826652),(552,7261870197505461475076664931459097),(554,7261357684283166105865730734260265),(555,31133566403653505653219348),(559,1112492474402897972),(560,4990042272347147856988088348753961),(561,76170222711448091618607144),(562,2454421654342791547861161648398358),(563,132506655170695),(564,5111731758259300095812543980437542),(569,7084410015748688412725),(572,16710811712),(574,84628386433217748785111057),(575,7121298999746991915048),(576,139104395575348),(578,1139547610292068500),(579,864796144030818462),(582,11437373171306787676191),(584,1085481872694386728),(586,623991300008080946497585586217),(591,14362280022),(593,217895582757060687011158106117),(595,959370087072161844),(599,36573806527533662142373929),(600,9298194966416557285481),(601,106115154108468),(603,702645114753835061),(605,886423405551326146877629194341),(609,136905707692084),(610,178125984538628),(616,255046176753645897292802596905),(617,130869466784905209873350673),(618,118211795673247),(620,9150544413602230616184),(623,1135043453593067585),(624,1116958684795822145),(625,1139547610292068540),(626,103366625961301252495368217),(627,136347764326487),(628,132506654875831),(629,9261224897837979148441),(630,15033368672),(634,1035945575865442438),(636,959379431109075078),(637,8892199938872139030681),(640,127557309071495),(647,7121289990349184696495),(648,118211594346631),(651,9150670546281929171064),(653,13208364209366676987945),(655,15053020595190753755202),(659,93091014645392451370721300),(668,1085489570416959660),(670,1108018015457779889),(684,39549238965584192134316546891953938440),(685,1135029716073283614),(686,178126320082948),(690,106115557081140),(694,131402243891334),(697,76171219011327288455594156),(703,2454463747326441646688199405412374),(711,132506252222609),(712,103367511432038939214684179),(724,1085495067840979080),(734,2040037),(739,135254628614303),(740,12618009843414641926169),(747,13872496542763081990185),(749,9150553435095270719608),(755,132506654974145),(756,981897982156251301),(757,9261373541367982907558),(758,13208332683068297371689),(759,2941239),(778,103367511418528140332621849),(793,1085495068646211720),(795,93393320049403090404974596),(798,1607818055877165076),(799,1085495069048840375),(800,1085495069048963248),(801,11400231966485950660616),(816,15436906723),(819,2040020),(824,959367885968556165),(825,132506655138011),(840,132504104681649),(844,1076477972511776935),(859,886468435123296014099766763527),(869,9113547359708362563741),(871,711652309847171095),(879,299616552193145448315199102996),(880,108203214755541699262930991),(883,869295344537772182),(888,8377249254085287559378848803184665),(897,132506520756400),(901,1135037413527748780),(903,201218077605934),(912,36573843357952170841579545),(913,117112082473093),(921,138003005079700),(931,125731864331660682236395552),(933,8892199941622528712849),(939,108202698242201285109932073),(957,1139547611030266004),(978,93696104915636158239940630),(983,89464348038143194538647559),(987,14295539845),(1008,15973728446),(1017,1751936540138848260),(1018,3481897),(1025,1842008532686258180),(1026,9224480046622017282231),(1027,3514653),(1028,3547445),(1029,118211795525765),(1030,1769972931565568044),(1037,11363757328497979400217),(1040,3481873),(1044,11437373174605322559519),(1052,3514649),(1053,3547417),(1056,138554572021825),(1057,3547421),(1058,138554572800097),(1059,3514655),(1062,1085495067303870637),(1063,1085495065357164625),(1072,3547433),(1075,1783483730447679532),(1079,126035018123768025208995866),(1080,16980517069),(1084,1035953266741813289),(1088,160950945671151468505186172948),(1091,9335137996364538290321),(1096,3547447),(1099,881451091183166767883663024196),(1103,127008023158934),(1106,869295345343078550),(1108,869295894964707481),(1109,16712081592),(1120,76171219038349435975893189),(1123,1085473625417703581),(1125,262470492037476332793191841836),(1128,9261337509272361509036),(1130,3383639),(1133,3514711),(1136,11437274089914821238809),(1141,1035950524204638342),(1149,3514721),(1153,3416421),(1154,3481957),(1158,3481959),(1162,9335137974922451017888),(1164,869283245211238424),(1165,132506654875825),(1174,124826092412252981700476978),(1176,981897982155882520),(1187,130870499888153826834022420),(1188,13134545706772720951337),(1189,1139543211977121940),(1190,3416445),(1191,14942159953224739758086),(1193,8892199942722308776081),(1200,299617156656059775173943246868),(1209,16980361431),(1215,14228070465),(1221,139104395894989),(1237,178125984538633),(1238,14295400582),(1242,16107143255),(1249,127008022667411),(1254,14027448510),(1259,11363757328498918924313),(1265,136354877857879),(1270,1134992872366907445),(1274,13872496536165005320245),(1275,16913473660),(1305,132506654916774),(1323,1117012568181407864),(1337,9150409303414520447096),(1347,8892402627798036652237),(1349,123710025072775),(1351,1116972980930379896),(1353,2072749),(1359,132506251927705),(1374,12819292332),(1380,959367336615452819),(1399,12953575596),(1403,3383607),(1404,2547993),(1405,2393542229418190921537392270819348),(1408,15973728467),(1411,12617996333166656643094),(1414,11437512784544503603222),(1415,11437373172956055117855),(1416,2072812),(1417,122060220809366),(1424,833250051756654632),(1427,132506251894929),(1428,7121271962204766388360),(1430,2072764),(1432,9150310206077084893214),(1434,16175079646),(1435,2039992),(1437,2150128559605231334346751075393563),(1438,16980517093),(1442,7121159369465303056526),(1445,136353804632183),(1446,342311506240749574),(1455,999900284628230297),(1462,833231906056503320),(1463,14295908557),(1472,14295867540),(1475,16175079584),(1488,118210855846020),(1492,869295894964723865),(1496,14430150804),(1497,855785096552530070),(1503,3416373),(1506,137455128600766),(1508,132506655170726),(1509,2040040),(1515,8301904129064263073949),(1517,3383655),(1519,950360688727212182),(1528,703187724824897537175839735820),(1532,1121512867863363608),(1533,8377402724799867251619418779992086),(1541,11363716799950899028004),(1549,8892199939423438373021),(1551,1085498367650955437),(1552,76171219038349435975893196),(1555,846763051944345621),(1558,76171219038349435975631020),(1571,11363649242107862130708),(1573,139104731644094),(1581,9076653869361651695667),(1587,1108007568553975958),(1592,287228385649131817761157406740),(1595,11437445230550093045801),(1600,1085498367650930864),(1601,113260906135695),(1605,72845455265533977341075592),(1606,1013418780964036744),(1607,1067448230181314708),(1608,963857191877664901),(1610,7933050317332106633369),(1613,1108003720128938134),(1622,9076694401758298259591),(1625,14295441541),(1626,76167972019532010070442038),(1628,117111948624005),(1630,15101173920),(1632,8892199941622528737439),(1636,37222603058978762911321896711393214600),(1647,107601666485341776270606372),(1649,138552693170293),(1653,137454927274174),(1658,11437373172956055117849),(1664,1085498367449768112),(1682,108203214782563847118823462),(1690,14430150852),(1696,139101174472878),(1698,954848893111279751),(1703,9113650940298956841093),(1704,1085494518889906311),(1707,9297978755151536250903),(1709,828762948696899734),(1711,16712081623),(1718,767595366621258963607364214815),(1722,138553766912117),(1723,16175079631),(1724,7859141725702904266899),(1729,9076870068535266394247),(1733,1085497268139466928),(1743,93695551328666361425813529),(1747,7933059319581075726472),(1752,124809201172684),(1763,886400735277397602011667947561),(1766,14430126287),(1768,11363649245956354228265),(1771,869298093987987615),(1772,132506050871471),(1775,139104396042430),(1782,14295474309),(1785,16175079639),(1786,14430150863),(1787,139104932765880),(1789,869298093987979421),(1790,16711606425),(1791,137455128600798),(1796,132506252337342),(1800,1639378441399271473),(1802,15972687935),(1805,1135026966690889852),(1810,8818588628804915822788),(1814,139104060186781),(1821,108203214755541699464142895),(1822,14430150789),(1826,2040049),(1827,2474746160557239841457292338954259),(1828,93696104730988573517668377),(1829,15975272215088604815391),(1830,2040039),(1838,15100797085),(1840,13872496543862660726837),(1843,11363757332347545362452),(1847,118211795460249),(1851,58337386136381010359820311),(1853,15235457229),(1855,1468229559052197894),(1862,107598678076772488547999780),(1871,84628054391823321830498329),(1876,1013398437112578076),(1885,9334921800491069735086),(1886,106115691372716),(1893,72846340947958439605567645),(1896,9150301217023463555192),(1899,9150598493085333971064),(1901,1117015316825890936),(1903,1035937327917416615),(1908,1117016417612955768),(1914,72846340956977184403488902),(1916,1085497268139303088),(1917,84628054391829918900232212),(1921,9150404802561591402519),(1935,139104731390142),(1937,16712122597),(1939,574473094822490829554969542788),(1944,139104396042433),(1952,139104395575453),(1961,472912742265432008751646507028),(1965,15237402452140222750751),(1968,84628054391816724827807751),(1973,8437739917780722073242583626604582),(1976,1044949476048052359),(1986,1044958821762605192),(2000,1116958684728524830),(2010,11363649245956488470569),(2011,337597993417555398603645537157751930953759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728368 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250c49b8bdb05c9 0x11e12c8aee807b 0x14e402986f71e4d 0x2e8400a862b0822) (w 0x1c9c3928013001a 0x179c06c801480a7 0x8ec39a40638e22 0x160c0978ad9159e)) (q (w 0x5464080630e06 0xf340e3406381b2 0xec4cf406f88e2 0x3e41638245062a) (w 0x1ec09b8922811f 0x91c2ab80630e1e 0x11a416980ad0e1a 0x2f6c1f5808f04e2))) (q (q (w 0x24dc44888091206 0xda44fa89431272 0x2403b80411522 0x2b3c353835b025e) (w 0x4bc145817280c7 0x42c01a409b80ee 0x1f9c2f285df133e 0x9c404b40ad8096)) (q (w 0x267c6fd808f13c2 0x3b2c44888091206 0x27044a1893907fa 0x104353806313ea) (w 0x2b3c03b812f06b6 0x26c52983690f02 0x4bc38881b480c7 0x2e8402f8c9a811f)))) (q (q (q (w 0xf1c23182c70f26 0x1dc0478ad900c6 0x34009824f025e 0x964164405f86b6) (w 0x156143805505ce 0x7ba031c61104ad 0x1eec1da81b100ba 0x11dc0ac85c702ba)) (q (w 0x4c4f080950ab6 0x2b402f405d8f26 0x17e3f3804b154a 0x18ac03d85df0415) (w 0x18242b089e11b62 0x1f746ff845308ee 0x18fc640876114a6 0x1e4438886411b06))) (q (q (w 0x23e2338acf1236 0x11c45298d5708c9 0x1ae4047409588a6 0x2f6c2288006811f) (w 0x250c49b803d1122 0x2b63b88ae3035a 0x7543f9836b027d 0xb447088e3b1226)) (q (w 0x12ec4cf80d786da 0x24dc430880917b6 0x175c15a85311286 0x56c12684af002a) (w 0x2b452984b30686 0x1df40208a910ee2 0x93c56740158d56 0x1ec2ef801501f7))))) (q (q (q (q (w 0x12c4f0805d0166 0x5602f87e7154a 0x176202ec0fb1549 0x4c4cf81511742) (w 0x384208ac59b001a 0xdb440182d1123a 0x2184404853b03c2 0x9344a182b51076)) (q (w 0x5940ff84af0bae 0x16d43c981150bca 0x198c55280411522 0x67c02c40418ee2) (w 0x5f45298cb50976 0x1ec2ef801d015a 0x5402e86630082 0x23c56c877d0d56))) (q (q (w 0x1f9c009800d00be 0x56005801f0096 0x202425d83591ba1 0x24dc5ed88d51286) (w 0x104c07d87730bae 0xbf45298795004a 0x175c49b86870c22 0x1b9a020c7730bbe)) (q (w 0x1760a581430536 0x17452980ad01f5 0x177c343804113c2 0x50430480948083) (w 0x1ee418487dd1bfe 0x2b3c70d85730e62 0x93c05385e70d72 0x2b6448d87910e22)))) (q (q (q (w 0x2a940be839d0082 0x35c15a40418bbe 0x386c12684af0a62 0x294c05983430032) (w 0x74056827b13c2 0x250c40488611522 0x35d43d0893717b6 0x2b3c35685df0efe)) (q (w 0x294a00ccaa5049e 0x308431f858d074a 0x2b6438885e70d72 0x1e844a1883b0032) (w 0x93c5678d750d5a 0x1ec3bf85df0082 0x7c55280150096 0x386a00cc00b0fce))) (q (q (w 0x10638885e701b2 0xbcc6238e3b01f9 0x6645a682d103c2 0x27843d7836d03fe) (w 0x2184404890317b6 0x24dc29d84d51076 0xad452989431272 0x93409285d7095e)) (q (w 0x2a945718a9102ca 0x1df43568d750b6a 0x12ea02ecacf0cba 0xf45ed8a5302a6) (w 0xe744cf85d7126e 0x35d40208ad900ba 0x2b8c1278df5159e 0x11dc150403d954a)))))) (q (q (q (q (q (w 0x1174430823c80bb 0x1d5c0bd891108b6 0x176470d84db0a62 0x9e432e8793047e) (w 0x32cc0a3405f8172 0x27846fa859b00be 0x3fc24a405f829a 0x294c238802504c6)) (q (w 0x2b3c0208ad900be 0xe744cf824f1bea 0x1e4c01e85e50f3e 0x12c3f38aa50032) (w 0x6600a800b003e 0xe8c3ee87110535 0x98c0a988a50eca 0xb0201ec79308e2))) (q (q (w 0x11fc14e8aef04b2 0xd6c1e385650056 0x48462d89608057 0x1062f282cd01ea) (w 0x17e38c828507e9 0x104047c24f0961 0x104c217877d1382 0x18fc028805f15b2)) (q (w 0x1063ca8471079a 0x4cc09581c90069 0x3b2a028c7e70242 0x83407a89c1049e) (w 0x1294255841303e2 0xb241ed817680bf 0x20e40ba8065058e 0x2c344f0888f03fe)))) (q (q (q (w 0x17c2298aef08ee 0x294c3c085e506b6 0x323c398405f8082 0xa7405f84b0812b) (w 0x5d403280950e22 0x3d41f088391382 0x2bec4f0888f01d6 0x11dc23a8499161a)) (q (w 0x17941ad845315de 0x294c1b487810ee6 0xec56740a78082 0x240c07c8245049e) (w 0x24e4032827f1012 0x39840eb84151286 0x1c4456c829d011e 0x17941ad870d0e32))) (q (q (w 0x10452987810ee6 0x33ac00e8ad88077 0x18ac3dc89e100f6 0x1f844e68e1b0c5e) (w 0x29c01d87371902 0x1c64640401d86b6 0x6940d08e1b085e 0x7fc4e089e10166)) (q (w 0x17c00e82090566 0x4bc0208a5300a2 0x64552816906b6 0x1f9c00f804b002a) (w 0x11c1d0401d8016 0x118a01dc3c708fe 0x2a9400e80c51762 0x12c00c80150fce))))) (q (q (q (q (w 0xbe200ec00b003e 0x4bc398404187ee 0xc541ad84a50fb2 0x1460a38b12808f) (w 0x2940518bbf0089 0x1ec58782f51116 0xe5c2cf804700a2 0x2a44122830704b6)) (q (w 0x2ea44f081f915c6 0x2bbc22983fd1382 0x294c256822d12f2 0xc541ad84a508e2) (w 0xc342a28734808b 0x21416440478dfa 0x540228051825e 0x744cf8315073a))) (q (q (w 0x1f9c025801906b6 0x14200ac01f0016 0x116025831506b6 0xc0c12787b704dd) (w 0x644cf8015008a 0x12c3f3801d073a 0x7c552801f0016 0x3be200ac00b0fce)) (q (w 0x540874019825e 0x2962005c00b0fda 0x5c005897f03da 0x560058003006a) (w 0x5c005401d8702 0x2cd4005401f803a 0x11600a879d0526 0x9341a08f530771)))) (q (q (q (w 0x31c4097826114a6 0x27b44bc85a9072e 0x5e40bf81810206 0x1c5938081153e) (w 0x3ac0f880db133e 0x386c5c08cbd098e 0x18a4312861b13c2 0x1fa40478acf008a)) (q (w 0x2c2c4801f006a 0x1e74149824f1aea 0xb0a025c015003a 0xa042254051864a) (w 0x1f1c070405f849e 0x9342eb82b51272 0x28ec5ef8b6e811f 0x109c1cb84d104c2))) (q (q (w 0x3aa40bc81810206 0x23c2f189870102 0x29ac6ba8589006a 0x93c52f844914c2) (w 0x17c0978b81170e 0x189402581b9098e 0x7400f80450c36 0x2c00a879d0526)) (q (w 0x261c36f89a880bf 0x3ac02f8429022e 0x186c4e581b91702 0x112402286290c4a) (w 0xd41278d750096 0xa4c005801d003e 0x270200ec0150f3a 0x13e40f880c5030a))))))) (q (q (q (q (q (q (w 0x32f40e08d7501d6 0x386c1278b811cf6 0x114c3128a53154a 0x23445e287db060a) (w 0x1ae41968c1f066e 0x2c33987e90b12 0x1e443ce82930e22 0x2a1a00fc015003a)) (q (w 0x307c46840458d5e 0x17e38886410097 0x143434e8299056d 0x6e44608e7b0382) (w 0xc8c3128a59009a 0x17c5e287db060a 0x162435c832d183e 0x19cc3888791003e))) (q (q (w 0x2c3ce8293003a 0x7e018801d802a 0x38243ef87b9032d 0xe8a026c7930c42) (w 0x151c2d5875d0ec6 0x186c32689310e6a 0x38242b287191bb2 0x15602a82c080bf)) (q (w 0x65a047c61b0ca9 0xd6c3208c810afa 0x28e388867307da 0x346a7837b08c1) (w 0x12ac043835b0d22 0x65a006c189079e 0x23c043c6570c4a 0x2c65e801f0b12)))) (q (q (q (w 0x189430d8196811f 0x2902052ccbd0ca6 0xb02053ca9b0626 0x14c026829d0932) (w 0x188429c80c9060e 0x1c640048d8b0552 0x4bc2c4835b0e6e 0x9cc2f18048809b)) (q (w 0x13401a8aa5131a 0x5400f800f1482 0x23c11882210456 0x65a024c00b003a) (w 0x1cdc71284c704ca 0xaa4097835b0012 0x12400b801f0b12 0x2a024c01d0016))) (q (q (w 0x2632026c01f1be6 0x3c0268035014e 0x23c118801f0552 0x14e024800b003a) (w 0x26144e48721134d 0x26541b98992814f 0x15fc4db40ad92f6 0x1b3c05685e30626)) (q (w 0x1dfc0078879014e 0x7c01a82a9049e 0x7c40248053002e 0x23c11882210456) (w 0xaa024c00b003a 0x11fc01d87d51a8a 0x1cdc38c856517ae 0x1624097835b0146))))) (q (q (q (q (w 0x40400583c7003e 0xeaa01dc01d0092 0x224415d80539c2a 0xdc4a189370e1a) (w 0x2a6c13c86ab0bae 0x38c52081330552 0x3c0268035131a 0x404005803b003e)) (q (w 0x54671801d0092 0x117c02a802a806f 0x1c2c0c882dd04b2 0x28c38c8e25098e) (w 0x162439b824f078e 0x43c097835b1b16 0x540058037002e 0xae00e84890092))) (q (q (w 0x25942f18e770545 0x124080863b130a 0xac00b80350efe 0x2c007823303e2) (w 0x7c1278d75003a 0x95a01dc015006e 0x24dc386889100a6 0x1dfc02c84151286)) (q (w 0xd4367801f049e 0x8840248101002e 0x29401d8279003a 0x136015800b006e) (w 0x232c59d85ff10dd 0x1d5429885cb09ba 0x65c22e845b0e9e 0x182430d83ab0762)))) (q (q (q (w 0x2cd444882eb11b6 0x1a3c488890b121e 0x9e44cb870d0e2e 0x14e12789930cba) (w 0x1bf4577805f0949 0x2cd4312861b032e 0x7402481010e6a 0xdc052801f0b12)) (q (w 0x17a42d540558016 0x1d7422f861b16de 0x14f42508e090fc2 0x12400e80550936) (w 0x2c01b80a5003e 0x1d743b187dc80ab 0x1f8430d819716de 0x126402a40599c12))) (q (q (w 0x25ec4ad805300b2 0x8ac3bf89951232 0x5431d80010466 0xec367800f000a) (w 0x7c127802b10f2 0x1240808017006a 0x7401b80a50442 0x1344af40018016)) (q (w 0x178c0eb806b12e2 0x21e401d86cf0002 0xd43bf80490202 0x8840f8802b002e) (w 0x93c6ba801d0466 0xdc00580a5003e 0x2c00f82a9002a 0x1f41cb4001803a)))))) (q (q (q (q (q (w 0xc1c164400b80e6 0xdf4005400f8602 0x5637c81968017 0xb2200ec259074d) (w 0x14e412e86f701e6 0x1c0c0cb862b0b42 0x1e4c097835b0012 0x171c4268196803f)) (q (w 0x1e4c00484770642 0x31c1ef87388057 0x2f411b858d0106 0xd6c004802b003e) (w 0x18bc11b401f825e 0x1cdc68081970b1a 0x1c646ec8c2d1902 0x240748565089e))) (q (q (w 0xf1417d82ad0202 0xde1cc8658806b 0x1c4406c82b1032d 0xd6c38883ed1902) (w 0x116c22e88668077 0xdbc17b4049809e 0x12a026c3ab0762 0x1c445e2832d0d72)) (q (w 0x119c194404b8b12 0x1140cb404f9792 0x1442022c7110ce6 0xf6238803d192a) (w 0x14e09780850b51 0x350202ac44312a5 0x21c401f405f850a 0x2b9c039c7930662)))) (q (q (q (w 0x1e3401187a280fb 0x34d2047c07d0047 0x10ec550809d0a8e 0x23e03e808f1622) (w 0x2c4421d862b0029 0x1c14239401585aa 0x10ec596809d0862 0x543c68e4d1622)) (q (w 0x13645c08a56802b 0x166c28b8dcd034e 0x28e04784de813b 0x28c011808f1081) (w 0x93431e89488047 0x28e03e8aea811f 0x357c1ea80a78fd6 0xda422b40ad814e))) (q (q (w 0x6bc2888acb149e 0x34d45d880e50982 0x5205ecaa10b36 0x8bc05e8ae90912) (w 0x2b405387eb0046 0xd9200ac0a71abe 0x546af8aa1002e 0x2b600b8aa08047)) (q (w 0x2b0405ec0171545 0x11e200ac023002a 0x143a011c0150b6a 0x2b9a05fc345079a) (w 0x8c03e40c58046 0x105c22e88ca8193 0x147c16c82e115f6 0x109417040d78256))))) (q (q (q (q (w 0x4ac28f80d705b2 0x181404e89be81af 0x2b040648aeb1546 0x2f4062c023018a) (w 0x540628107015e 0x295c37e8018802b 0x11dc05983210b8e 0xae4095879313be)) (q (w 0xb45758777084e 0x26fc07a820906b6 0xfc4b9401986d2 0x234036402d854a) (w 0x64c0b6801b06a6 0x4ac13e827f08b6 0x25c72481bd037e 0x2bdc41c880713be))) (q (q (w 0x275c43e88850056 0x4bc0168aeb084e 0xda43c2801907ba 0xd6c5468adf002a) (w 0x664df80f50412 0x6e1dc805f0949 0xae1e6815f08de 0x3af200dc3cd0035)) (q (w 0x6e1ad801b081a 0x3504142880b057d 0x176c03c83cd06b6 0xedc0c6402d8036) (w 0x1e401684a51d7a 0xf341ad801b0bb6 0xd6c01582371546 0x3aea00dc3cd122a)))) (q (q (q (w 0x5cc44382851d7a 0xd6c097858d0106 0x10400f402b879a 0xf341ad838b00de) (w 0x2b5c00c8a510036 0xec573899d1582 0x274551401995ce 0x6600c801b95ce)) (q (w 0x2baa00fc24f1545 0x29a4016c7eb00e6 0x6600c8ac115ce 0x22e44a485311355) (w 0x319c4018ad7007e 0x163409080d50152 0x201c4bb8171037a 0x1ac03389051072))) (q (q (w 0x128c441888500ca 0x2b34126881b0472 0x3d45468015075a 0x2bac5518793084e) (w 0x824573801900fa 0xee4ce89bf1582 0xd5437e81eb15ad 0xa84528815714ae)) (q (w 0x135431a85c70642 0x1e4c1d68acd08ee 0x74c19d80c2807f 0x1ac045816d0246) (w 0x9c13a405f832a 0x1aa404781a90556 0x48444f8ad70cba 0x9345468adf02da)))))))) (q (q (q (q (q (q (q (w 0x3a32037c3ad159a 0x1fcc56b88110126 0x19403480670152 0x17c4bb858d00de) (w 0xfc4ef81950326 0x20e440381bd037e 0x2f6c41087f5120a 0x21f444188851b9a)) (q (w 0x1f457584271036 0x2a3456f801514d2 0x26fc07a820915ce 0x9343bc859b0c8e) (w 0xec1ee83ad159a 0xb400c899d1582 0x5600d8ae71582 0x109c07a86431ccd))) (q (q (w 0x6e03581668033 0x5200cc12b0031 0x1c8c1cb4015817a 0x2a8c2cd810b1b4e) (w 0x5a45b68015010a 0x2b32016ca69002a 0x242c167401f803e 0x31dc13b819908b6)) (q (w 0x1aa421386eb0dda 0x277c57580b9081e 0x93c0a68073159a 0xda457389bf002a) (w 0xf45288aa30f0a 0x545738a69005a 0xb656080a715ae 0xd8c2cd8723151d)))) (q (q (q (w 0x540168aa31386 0x39bc551402d817a 0x3e1200ac015005a 0x8c00a402d8106) (w 0x542738ab2802b 0x68c0f482288047 0x854237835f0d22 0x294417884e68077)) (q (w 0xf600a8ab30bc2 0x11dc5738ecb0951 0x93c01e89bf042a 0x29a41ad812f133a) (w 0x33c566403d95ce 0x2b9c551824f007a 0x2acc4ce8a510266 0x7447d08ad7002a))) (q (q (w 0x231c0828dd6807b 0x93c35c835b042a 0xbc44df8ae71546 0x17840018aeb14a2) (w 0xfe00a8ab3133a 0x26fc01f83d9118d 0x267452885e105e2 0x2acc0018aeb15ce)) (q (w 0x2cc45c3403f802a 0x2b9c01e803f1582 0x140a01ec1d114d2 0x13d40ab8a57098e) (w 0x5405987950b8e 0x29a404d812f08de 0xfe551803d15ce 0x3a340e2844517e1))))) (q (q (q (q (w 0x241441c880700d6 0x220c44282390946 0x49c07a881b084e 0x1de42f0824d0412) (w 0x545598a8d0046 0x17e01f8ad7133a 0x1ac01d8121055d 0x12744bb86cb041e)) (q (w 0x11bc19b835f0d22 0x83c03582388077 0x84c399897701d6 0x3b6c3ee8157098e) (w 0x376438c87950b8e 0xec2548413085e 0x26742f0846f118e 0x93435480151566))) (q (q (w 0x2b2410a824f159a 0x2b3402f89bf15ce 0xf45348ae7049e 0x13a4551803f15ae) (w 0xee5738a69007a 0x2b9c01d82831581 0x2fc7a0403b94d2 0x3dc129403d8886)) (q (w 0x137406b83530dd6 0x18542c8827d0352 0x107c24685c90d6e 0x2bdc46a8bdb04ae) (w 0x4b441988311206 0xda430881ff0bc2 0x15d43a3403f8cba 0x1804375806d0396)))) (q (q (q (w 0x107c1d986b70b8a 0x5d430888d517b6 0xfc0b880ef07a2 0x17e0ff812d0bc2) (w 0x4c430080e700d9 0xf440ba86110766 0x19e0ff85e1025a 0xd4c21282511815)) (q (w 0x22442468cf508ba 0x21f447a806711ba 0x5c41e880ef00be 0x2b343bc8023007e) (w 0x2a341b48aa3049e 0x17840968ae715be 0xec4ef899d03fe 0x5455989e315ae))) (q (q (w 0x24540158236807f 0x29a41e68aeb007a 0x1f24427864a8057 0xf63bb84270c0a) (w 0x26fc02fcecb01a1 0x23fc2e2874d007a 0x20c441d894d11aa 0x7fc2f0812d1066)) (q (w 0x4bc4ef8611133a 0xf3455989e306b6 0xfc528802b14d2 0x54573803b0c76) (w 0x304267826e807b 0xe2c16482370606 0x3d40b780d100ca 0x7fc2f0812d137e)))))) (q (q (q (q (q (w 0x4bc55989df133a 0x18ec53483cd06b6 0x2b9c12780150076 0x26742e484db00be) (w 0x2acc1ad812f13be 0xfc5288a69079a 0x93c01e80150076 0x320c664406795ce)) (q (w 0xe2c044857102e6 0x6fc32580650012 0x3d4213860502de 0x7fc2f0812d137e) (w 0x2acc4ef8611133a 0xac534835b025e 0x54573803b0c76 0x235442188f500be))) (q (q (w 0x93c01e806711ba 0x29a41e6835b025e 0x2a8c573803f14a2 0x17cc6138afa8057) (w 0x1ee45e28dff08a6 0x3b2c52b87310616 0x179c38880090ae6 0xbc455189bf049e)) (q (w 0x17840968a511696 0xec4ef899d03fe 0x2b9c534835b025e 0x2acc015800315d6) (w 0x4bc015863f002a 0x3a7a015ca6915ce 0x178409681e701ba 0x134c4bb403d8c22)))) (q (q (q (w 0x3af47468055120e 0xfe716840d0dd2 0x4c458386eb03ed 0x240c46a89491d1a) (w 0x1de44198831177e 0xccc2174055849a 0x3af41af89530e6a 0x334065809907be)) (q (w 0x25dc2c6835f044e 0x1540ba811d00ca 0xf44df803f15d6 0x33c1268a51024e) (w 0x2a8c1278acd0ef2 0x4b45348ae715ae 0x18444ce81ff0bc2 0x54559803b13be))) (q (q (w 0x1ac2ac403d8056 0x1d2c252897708a6 0x93c48d87111d96 0xf641788aa3137e) (w 0x7fc2f08a6914a2 0xac01d89df133a 0xc5758ae70d72 0x18fc00a8ab3007a)) (q (w 0x29a4573803d0d72 0x3e476f850a8057 0x7cc528801900ca 0x641e680d08033) (w 0x1c2c0c882db060e 0xec4ef8e25098e 0x26fc12781ed15d6 0x1cdc6c58aa3071a))))) (q (q (q (q (w 0xac560858906b6 0x54573812f14d2 0x2b0457382a9133a 0x25da00cca690056) (w 0x221441c801b0b1e 0x3d400c824d1036 0x93c1c68acd137e 0x2b040f68aeb1546)) (q (w 0xec4ef812d0056 0x267400a8ab314d2 0x541c8401995ce 0xee00c802b89be) (w 0x23aa016c12f0059 0x1942868c8d0d72 0x149c442883902da 0x2e04096802d096e))) (q (q (w 0x3ba44ef8235098e 0x2b340528b350c52 0x2b042c48aa3049e 0x26fc1c780f50076) (w 0x122457380151566 0xeea01ec99d0032 0x9843ca812f07ae 0x294455e8501080e)) (q (w 0x2e04638809f09b2 0x34c77489df098e 0x2b042c48aa3166a 0x8c3bb841d0076) (w 0x122457380151566 0x2cd200cc03d0032 0xfe5c0803d9dd2 0x3ac551803b1582)))) (q (q (q (w 0x3b4200ccae70032 0x864594818f0222 0x1e5401780248077 0xbe01d8aa2804b) (w 0x1c442b9800f0e61 0x6ac2fc405586b6 0x11c43ec829d0026 0x3c1818731094a)) (q (w 0x154176826f05ba 0x14c52b82cb0f72 0xb241638015075a 0x4bc1ad8009010a) (w 0x2a8c00c84030082 0x2c845738085005e 0x8c3df8a690032 0x4e304805c801f))) (q (q (w 0x2efc029cfb5003d 0xf3c52887a51116 0x278c56b80558032 0x2a8a02ec0151566) (w 0xcdc16f805f82c6 0x1745af8ba914a2 0x1c340098ad70032 0x18444ef84770fc2)) (q (w 0x4e00a8ab30c12 0x11dc2f38edb0541 0xbf443e805280bb 0x306a029c0151566) (w 0x2d2c02a40678446 0x15600a8019079e 0x17e3d2840f00bd 0x17c528814b1ab5))))))) (q (q (q (q (q (q (w 0x26fc34883550812 0x1544638cc11752 0x86402e8ad713c6 0x15600a8ab30032) (w 0x2f14229804f1f6d 0x179c0048a570f72 0x14c56b86b91236 0x2acc1e78a5106d2)) (q (w 0x2442027c019002a 0x84469280eb128e 0x1b9c03a836704e2 0x32cc5398a8f114a) (w 0x93435487dd0e1a 0xeb40068acd09d6 0x2acc4f18ad71546 0x3c42388795002a))) (q (q (w 0x1efc006c0410032 0x14c528804f0eee 0x4c02a89df15ae 0x2b5c0298a5100ce) (w 0x1544ef804f0032 0x392c47f40418026 0x18145e2864b08a6 0x16344df82010f72)) (q (w 0x22a452b8a510ae2 0x179c31f86410012 0x13c02086b91236 0x2acc009805513be) (w 0x2f12004c019002a 0x114c38887910bd6 0x1ae41d883af04e2 0x134443e8ad715ee)))) (q (q (q (w 0x29445a583691f6a 0xeb45668019079e 0x5455980091546 0x3b446bc8a8e8027) (w 0x86401d81c300fe 0x2944033800c8077 0x545598ad709a2 0x6455183ad159a)) (q (w 0x21f42298f5a8083 0x29441848fb5094a 0x246c31f85730e62 0x277c02086b90e22) (w 0xeb456680130076 0x3c57380091546 0x2acc01187bf0eee 0x265348019002a))) (q (q (w 0x2a3c528809b15cd 0x62c4ef81030276 0x2acc551802f0ce2 0x640428121002a) (w 0x2453480191642 0x2ac1358294801f 0x13c47b881570f6a 0x61c0818111072e)) (q (w 0x60c04840138d72 0x18da009c2190026 0x2b5c13c86a90042 0x1fd44828ae70026) (w 0x2b341268fb51106 0x4845758aa3075a 0x294409d89df001e 0x2400c8a69079e))))) (q (q (q (q (w 0x1d5a009c0151566 0x1f045ed892d0b7e 0x2e432e86a910fa 0x7c3bb83691f6a) (w 0x4c573805d15ae 0x29445a5813b13be 0x6400a8ab3079e 0x4e007800914d2)) (q (w 0x3cc4012803b1e05 0x7e5598aeb1546 0x102c5a2805b0175 0x33041af86910696) (w 0x8610c8ba90166 0x2f1434888a90019 0x2294238876506f6 0x844ef813b14a2))) (q (q (w 0x2b9c00f87bf0eee 0x24090800f0026 0x29a400c80151566 0xcbc365842a8013) (w 0x182430889df08ee 0xb3c2f787a4801b 0x4e0198dd6801f 0x1c4448d80950ae5)) (q (w 0x4ec0078ad70d72 0x434566801313be 0x29442018ab3075a 0x6411184fb1696) (w 0x10944df8aa3002a 0x8c3df8427082e 0x29a4004841315ce 0xefc00581448013)))) (q (q (q (w 0xf4c3cc83ed051a 0x198440282e68017 0xb2c38c8b3d1526 0x1e546ef8f1f1896) (w 0x22007c8710f66 0x80c00740098056 0x642198ae6801f 0x7e53480091582)) (q (w 0x24560821b15cd 0x159c34c40218032 0xcdc12288c101f2 0x106c1218c0b0006) (w 0x8e414888b177e 0x1de40118a9f137d 0x1434248824f159a 0x2b9c09780850b12))) (q (q (w 0x277c0048ac10032 0x2acc528801f0042 0x3bd200fcaa3002a 0x1e54193814f06a2) (w 0x7c1e980150016 0x2b9c2c48491025e 0x2e0048ac10032 0x2c53984cf1545)) (q (w 0x2b9c042812f0c66 0x245608019003e 0x3e0078aa28017 0x2944121826714d1) (w 0x2b0400c80151566 0x2cd4573401f8012 0x8e0048ac10043 0x1dac1be8b6f023d)))))) (q (q (q (q (q (w 0x60444084531766 0x2e04551402581d6 0x106c0fa824d004a 0x8c774808114e6) (w 0x29a41a0801f002a 0x86c4ef800b0462 0x26fc0048ac115ce 0x114021400b8032)) (q (w 0x2c56686c50992 0x540118ee90c4a 0x245608ae70b12 0x2e0048ac1014a) (w 0x640058b2712ed 0x2a7c0048ac115ce 0x640048ac115ce 0x2e00a8ab08013))) (q (q (w 0x1e8c3ac875d05c5 0x2e4da800a8033 0x2afc00587eb021d 0x60418f8036803f) (w 0x1dec00c829f0d92 0x32e408d40239bee 0x12dc2d588eb0b3e 0xe646fe84c10c9e)) (q (w 0x2b2c18f8023011e 0x6407586c907c6 0x106c56a8aa10ef6 0x544fb810f0912) (w 0x6600f80091c9a 0x22011c3a91e45 0xa7c3d4402586fe 0x4636480110752)))) (q (q (q (w 0x1bb463b891108a9 0x9e405c840f0052 0x2b6c5588a4f1596 0x393400a801115aa) (w 0x6421387bf0012 0x2a84012810f0912 0x1fcc2cb8e468023 0x6fc01384c5115e)) (q (w 0x19a437587c10f8a 0x1fd448288070f5e 0x149c0478883110a 0x1a94565865d049a) (w 0x3d41038bcb0046 0x1ddc3df8dfd1336 0x2b543c18a89084e 0x445588aa11c9a))) (q (q (w 0x5400c810f004a 0x5aa008c9bd0012 0x37b419f40199bda 0x6a011c10d0b5a) (w 0x27740758975025a 0x9672e826901be 0x8c0488d6d13b9 0x944cd810d044a)) (q (w 0x1aa4070888b1066 0x10741bf80191596 0x2b545588783021e 0x247268015003e) (w 0x2e550800b0022 0x22008c5bd1531 0x4f2004c00b1c8a 0x4004400b8bc2))))) (q (q (q (q (w 0xd1c70481968013 0x5631483430906 0x2ba200cc099039d 0x41d6401f849e) (w 0x37dc1c984e28047 0x7c0118009090a 0x96000899c803f 0xffa013c0ad1561)) (q (w 0xfc41cc40298012 0x8c26686c900ae 0x7a011cabf0012 0x2bdc5fd401f8fd6) (w 0x93c00f80228057 0x2a8a00fc24f021e 0x241bc40238002 0xce0048288805f))) (q (q (w 0x45a01bc0090741 0x24084403b8012 0x10e00483928083 0xe52022c0090231) (w 0x241ba404f8012 0x1560048bf880a7 0xf0202bc0090ac9 0x241f3405b8012)) (q (w 0x19e00483ee80bf 0x7f2034c00907e5 0x240b2406d8012 0x1ce00480e880df) (w 0x110203ac00903b1 0x2424040798012 0x206004842c80ff 0x12ca042c009094d)))) (q (q (q (w 0x2400340898012 0x22e0048428800f 0x130a046c0090809 0x24089408f8012) (w 0xe600480388123 0xaf2049c00905f5 0x2408040958012 0x26600483c6812f)) (q (w 0xdda04dc00904bd 0x2421c409d8012 0x29e004847e813f 0x7201ac0090069) (w 0x241e4401d8012 0x198c00884008013 0x2b02008c001003e 0x4534401f8002))) (q (q (w 0x10402283968153 0x11404d80368083 0x65a01bc085072e 0x19c136404586ae) (w 0x21602089ac80cf 0x3b5c11a80a10161 0x21459a8b870072 0x1d403c85891316)) (q (w 0xba01ccaa300fe 0x22aa017c01100ce 0x114248405580aa 0x4bc2c4808d0116) (w 0x25c4ce40458022 0x4573406794d2 0x403e849e80eb 0x2aca003c0070006))))))))) (q (q (q (q (q (q (w 0x139a03cc0010146 0x31a03cc0790002 0x230439c856d07be 0x8d4041802d06ba) (w 0xb60088589025e 0x11600f804515cd 0x1efc02287eb00f1 0x8c000899d00f2)) (q (w 0x9a45458b34808b 0x95401d83971702 0x131c280407d9bda 0x4bc052802d1dd2) (w 0x12245738589166a 0x82016c7bf00fa 0xb456040218c52 0x2b02016c1690fd6))) (q (q (w 0x1e401687eb0042 0x860118001008a 0x82016c4db1465 0x74577402186fe) (w 0xd401b80a700ee 0x29a404c835b025e 0x8c010810f0002 0x2542118a66803b)) (q (w 0x72010c021003a 0x266a00ec021015e 0x1c3c481b7011e 0x8c02a8aa0800f) (w 0xeac370804c8043 0x7a01ac01d04f2 0x7e00380a90fd6 0x24c01d82150025)))) (q (q (q (w 0x122400080668027 0x39140aa401f803e 0x1c3df801f015e 0x22c1cc8086800f) (w 0x15ba00fc225011a 0x1c2c27b873500a2 0xc44580848700be 0x2c9c10d8e090e2e)) (q (w 0x65c3128399012e 0x4400e808d0116 0x2201bc0911296 0x252c18880370d72) (w 0x22c0cb809f15ce 0x244046801f0002 0x1e008801d000e 0x37b41b0876b005d))) (q (q (w 0x741c6803b0052 0x1c3422980588013 0x266c7228024803f 0x15a003c021000e) (w 0x860d0821d1916 0x9600e801100dd 0x1c0128e4509c1 0xd7c00c831a806f)) (q (w 0xec23e8977044e 0x2b5a00cc01d0126 0x1394016c271005a 0x20c446a82bb05fa) (w 0x4c00689df0032 0x3600e8e450126 0x4e00886b90ae5 0x2b5c74682fd1201))))) (q (q (q (q (w 0xba437682490026 0x7456687750f7e 0x1aa444b40138022 0x39fc2ae85510aee) (w 0x13942e2864b0ea2 0x223c48188db11f6 0x184400980491116 0x4cc2da834f15be)) (q (w 0x234c4bb835f000e 0x4400e8acd0eea 0x4c01089de8027 0x22e446187ef0c0a) (w 0x16340e2880312ae 0x25dc076894f00ca 0x3d841e8817102ea 0x26fc104813308fa))) (q (q (w 0x1c7228a69001a 0xb42e4400d803a 0x2354308806305fa 0x1bb41fd4013803a) (w 0x1aa432e8035016a 0x4c4ef805d15ae 0x2f6c0018aeb0eea 0x20cc418890315ee)) (q (w 0x4cc01b8a69001a 0x942da8005069e 0x39145668adf000e 0x39145288011003a) (w 0xc41cd88448007 0x16d4005800315ce 0x13b40008007004a 0x3c57540038002)))) (q (q (q (w 0x20457440059c8a 0x43f5800515ce 0x38f464840058006 0x1cc02081e5005e) (w 0xcc02d808900da 0x14c0878e4514d2 0x14276400b803a 0x5a400180010016)) (q (w 0x5c1954003800e 0x24840ca880c800b 0x17b42db870f03ba 0x24344238dc70a36) (w 0x1aa46cf888d111e 0xcf419c832d15ae 0x4cc5668adf066e 0x36008801d08b2))) (q (q (w 0x1ae421b804100d1 0x367c1b38ad70096 0x123c4538af70482 0x277c11a8459001a) (w 0x108405281f10b12 0x5a4244803915d6 0x3600e8e45137e 0xfa007c6291669)) (q (w 0x354437840139c8a 0x10477d80711062 0x3422c801301d6 0x294400789df046a) (w 0xd8400480050002 0x5a472280a51696 0x12240018017000e 0x337c2824005803a)))))) (q (q (q (q (w 0x5b424784db054e 0x243441c88a71b8e 0x22344478af71206 0x116447080711ed6) (w 0x12240b489dd046a 0x9e4565865d0266 0x26008801d03e2 0xa5c4ba806b062d)) (q (w 0x2be4470400d803a 0x87c4ee80091df6 0x27dc3ba8421001a 0x26f4596827903e2) (w 0x2b5405286a50732 0x3ac01d80410086 0x393459b8bcb042e 0xd3c0008ae704d2))) (q (q (w 0x145658a4f004e 0xc00b80070912 0x367a002c011003a 0x20c457b802b003e) (w 0x9e400980eb0036 0x8cc56b89770d52 0x2cc453481330552 0x2d2c0008a51159a)) (q (w 0x43c03d8e45014a 0x5c31d8007000a 0x16008801d0006 0xa45c08d770595) (w 0x27401f40098076 0x3e263803c801b 0x3ba43ec80b7008d 0x11ec55e8043009e)))) (q (q (w 0x32340308cad166a 0x340208071001e 0x2400a82350002 0x14c0038169014a) (w 0xc002809d0f2a 0x1404e80750912 0xc000800a8007 0x60038169000a)) (w 0x86670045 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h28 h36 h42 h56 h64 h81 h100 h108 h110 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z786,Z4017,Z786,Z786⟩,(R u21 Z1462 21),Z2343⟩,⟨⟨(R u100 Z183 100),Z3566,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z959,Z4091,Z959,Z959⟩,(R u127 Z1597 127),(R Z2591 u122 122)⟩,⟨⟨Z488,Z3775,Z488,Z488⟩,(R u85 Z1106 85),(R u100 Z1860 100),Z2797⟩,⟨⟨Z603,Z3922,Z603,Z603⟩,Z1288,(R u100 Z2048 100),(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z813,Z4035,Z813,Z813⟩,Z1516,(R u127 Z2414 127)⟩,⟨⟨(R Z298 u69 69),Z3610,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z990,(R (R Z4120 u42 42) u56 56),Z990,Z990⟩,Z1646,Z2645⟩,⟨⟨Z512,Z3820,Z512,Z512⟩,(R u85 Z1156 85),(R u101 Z1889 101),(R u127 Z2852 127)⟩,⟨⟨Z645,Z3940,Z645,Z645⟩,(R Z1340 u122 122),(R u121 Z2102 121),(R Z3076 u28 28)⟩⟩,⟨⟨⟨Z88,Z3456,Z88,Z88⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4054 u42 42),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1541,(R u64 Z2443 64)⟩,⟨⟨Z375,Z3647,Z375,Z375⟩,⟨Z1037,Z4138,Z1037,Z1037⟩,Z1712,(R u100 Z2683 100)⟩,⟨⟨Z538,Z3863,Z538,Z538⟩,Z1199,(R u101 Z1932 101),(R u57 Z2918 57)⟩,⟨⟨Z698,Z3959,Z698,Z698⟩,Z1392,Z2191,(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3515,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z924,Z4072,Z924,Z924⟩,(R Z1576 u63 63),(R Z2537 u81 81)⟩,⟨⟨(R u65 Z443 65),Z3735,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1066 85),Z4157,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1785,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z558,Z3898,Z558,Z558⟩,Z1229,(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨Z749,Z3979,Z749,Z749⟩,Z1435,Z2230,(R (R u127 Z3261 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3339,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z790,Z4021,Z790,Z790⟩,(R u85 Z1478 85),Z2382⟩,⟨⟨Z247,Z3572,Z247,Z247⟩,⟨Z969,(R Z4095 u56 56),Z969,Z969⟩,Z1606,Z2604⟩,⟨⟨Z495,Z3784,Z495,Z495⟩,(R u85 Z1111 85),(R (R u100 Z1868 100) u108 108),Z2803⟩,⟨⟨(R Z614 u108 108),Z3926,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1311 u28 28),(R u100 Z2054 100),(R u127 (R u121 Z3026 121) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3418,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z818,Z4040,Z818,Z818⟩,Z1522,(R u127 Z2418 127)⟩,⟨⟨Z318,Z3615,Z318,Z318⟩,⟨(R Z1011 u28 28),Z4125,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R Z1656 u128 128),Z2651⟩,⟨⟨Z517,Z3825,Z517,Z517⟩,(R u85 Z1166 85),(R u101 Z1895 101),Z2889⟩,⟨⟨Z660,Z3946,Z660,Z660⟩,Z1358,Z2152,(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3467,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z896,Z4058,Z896,Z896⟩,Z1545,(R u64 Z2454 64)⟩,⟨⟨Z403,Z3665,Z403,Z403⟩,⟨Z1041,Z4143,Z1041,Z1041⟩,(R u100 Z1750 100),(R u100 Z2687 100)⟩,⟨⟨Z543,Z3868,Z543,Z543⟩,Z1216,(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨⟨(R Z719 u110 110),Z3965,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1423,Z2195,Z3183⟩⟩,⟨⟨⟨Z155,Z3522,Z155,Z155⟩,⟨Z929,Z4076,Z929,Z929⟩,Z1582,Z2563⟩,⟨⟨Z455,Z3750,Z455,Z455⟩,⟨Z1076,(R Z4163 u56 56),Z1076,Z1076⟩,(R u100 Z1797 100),Z2753⟩,⟨⟨Z565,Z3905,Z565,Z565⟩,(R u57 Z1239 57),(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨⟨Z771,Z3987,Z771,Z771⟩,Z1439,(R u37 Z2285 37),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z796,Z4026,Z796,Z796⟩,Z1496,Z2389⟩,⟨⟨Z265,Z3579,Z265,Z265⟩,⟨Z979,Z4099,Z979,Z979⟩,Z1633,Z2617⟩,⟨⟨Z500,Z3792,Z500,Z500⟩,(R u21 Z1130 21),(R u37 Z1874 37),(R u127 Z2837 127)⟩,⟨⟨Z618,Z3931,Z618,Z618⟩,Z1325,Z2061,(R u127 (R u121 Z3036 121) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z822,Z4044,Z822,Z822⟩,Z1530,(R u127 Z2425 127)⟩,⟨⟨Z332,Z3633,Z332,Z332⟩,⟨Z1016,(R Z4129 u56 56),Z1016,Z1016⟩,(R u37 (R u1 Z1666 1) 37),Z2675⟩,⟨⟨Z521,Z3840,Z521,Z521⟩,(R u85 Z1170 85),Z1905,(R Z2907 u128 128)⟩,⟨⟨(R Z669 u69 69),Z3951,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1365 u28 28),(R (R Z2168 u110 110) u122 122),(R Z3129 u63 63)⟩⟩,⟨⟨⟨Z113,Z3495,Z113,Z113⟩,⟨Z901,Z4062,Z901,Z901⟩,Z1551,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨(R u1 Z411 1),Z3690,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1049 21),Z4148,(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R u100 Z1754 100),Z2691⟩,⟨⟨Z547,Z3881,Z547,Z547⟩,Z1221,(R u37 Z1959 37),(R u57 Z2926 57)⟩,⟨⟨Z724,(R Z3970 u42 42),Z724,Z724⟩,Z1427,Z2215,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3545,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z936,Z4083,Z936,Z936⟩,(R u127 Z1586 127),Z2567⟩,⟨⟨Z465,Z3756,Z465,Z465⟩,(R u21 Z1080 21),(R u100 Z1801 100),(R Z2777 u56 56)⟩,⟨⟨(R Z588 u28 28),Z3911,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u57 Z1251 57),Z2011,(R u57 Z2948 57)⟩,⟨⟨Z777,Z3997,Z777,Z777⟩,Z1443,(R u101 Z2313 101),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3385,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z809,(R Z4030 u56 56),Z809,Z809⟩,Z1511,Z2409⟩,⟨⟨Z287,Z3604,Z287,Z287⟩,⟨(R Z983 u81 81),(R Z4116 u42 42),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1638,Z2639⟩,⟨⟨Z505,Z3814,Z505,Z505⟩,(R u21 Z1140 21),(R u37 Z1880 37),(R u127 Z2841 127)⟩,⟨⟨Z630,Z3935,Z630,Z630⟩,(R Z1336 u122 122),(R u57 Z2083 57),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3437,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z826,Z4048,Z826,Z826⟩,Z1537,Z2430⟩,⟨⟨(R Z348 u69 69),Z3641,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1027,Z4134,Z1027,Z1027⟩,(R u101 (R u65 Z1692 65) 101),(R u100 Z2679 100)⟩,⟨⟨Z529,Z3859,Z529,Z529⟩,Z1187,(R u37 Z1910 37),(R Z2911 u128 128)⟩,⟨⟨Z688,Z3955,Z688,Z688⟩,Z1388,Z2179,(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3508,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z920,(R Z4068 u42 42),Z920,Z920⟩,Z1559,(R (R (R Z2487 u108 108) u110 110) u128 128)⟩,⟨⟨(R u65 Z434 65),Z3721,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4152,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1763,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z554,Z3892,Z554,Z554⟩,Z1225,(R u37 Z1971 37),(R u121 Z2935 121)⟩,⟨⟨Z745,Z3974,Z745,Z745⟩,Z1431,(R Z2220 u108 108),(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z179,Z3550,Z179,Z179⟩,⟨Z945,Z4087,Z945,Z945⟩,Z1591,Z2583⟩,⟨⟨Z476,Z3760,Z476,Z476⟩,(R u21 Z1086 21),(R u100 Z1848 100),Z2793⟩,⟨⟨Z592,Z3916,Z592,Z592⟩,(R u121 Z1271 121),(R u100 Z2042 100),(R u57 Z2955 57)⟩,⟨⟨Z781,Z4006,Z781,Z781⟩,Z1447,(R Z2325 u110 110),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,Z4018,Z787,Z787⟩,(R u21 Z1467 21),Z2344⟩,⟨⟨(R u100 Z186 100),Z3568,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z962,Z4092,Z962,Z962⟩,(R u127 Z1598 127),(R Z2592 u122 122)⟩,⟨⟨Z489,Z3776,Z489,Z489⟩,(R u85 Z1107 85),(R (R u100 Z1865 100) u108 108),Z2798⟩,⟨⟨Z605,Z3923,Z605,Z605⟩,Z1305,(R u100 Z2049 100),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z815,Z4036,Z815,Z815⟩,Z1517,Z2415⟩,⟨⟨Z305,Z3611,Z305,Z305⟩,⟨Z992,(R Z4121 u42 42),Z992,Z992⟩,Z1653,Z2646⟩,⟨⟨Z513,Z3821,Z513,Z513⟩,(R u85 Z1157 85),(R u101 Z1890 101),Z2855⟩,⟨⟨Z647,Z3941,Z647,Z647⟩,Z1341,(R u121 Z2106 121),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4055,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1542,(R u64 Z2445 64)⟩,⟨⟨Z378,Z3651,Z378,Z378⟩,⟨Z1038,Z4139,Z1038,Z1038⟩,Z1731,Z2684⟩,⟨⟨Z539,Z3864,Z539,Z539⟩,(R Z1206 u56 56),(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨Z700,Z3961,Z700,Z700⟩,Z1393,Z2192,(R u64 Z3162 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z925,Z4073,Z925,Z925⟩,(R Z1577 u63 63),Z2541⟩,⟨⟨(R u65 Z447 65),Z3739,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1068 85),Z4158,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R Z1787 u36 36),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z559,Z3901,Z559,Z559⟩,Z1231,(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨Z751,Z3981,Z751,Z751⟩,Z1436,Z2233,(R (R u127 Z3262 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3341,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z792,(R Z4023 u42 42),Z792,Z792⟩,(R u85 Z1481 85),Z2383⟩,⟨⟨Z258,Z3574,Z258,Z258⟩,⟨Z970,(R Z4096 u56 56),Z970,Z970⟩,(R u64 Z1615 64),Z2610⟩,⟨⟨Z497,Z3786,Z497,Z497⟩,(R u85 Z1112 85),(R (R u100 Z1869 100) u108 108),Z2804⟩,⟨⟨(R Z615 u108 108),Z3927,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1312 u28 28),(R u100 Z2055 100),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3424,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z819,Z4041,Z819,Z819⟩,Z1526,(R u127 Z2420 127)⟩,⟨⟨(R Z323 u5 5),Z3616,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R Z1013 u28 28),Z4126,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R Z1657 u128 128),Z2656⟩,⟨⟨Z518,Z3830,Z518,Z518⟩,(R u85 Z1167 85),(R u101 Z1896 101),Z2891⟩,⟨⟨(R Z665 u69 69),Z3947,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1362 u28 28),(R (R (R Z2164 u108 108) u110 110) u122 122),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3488,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z897,Z4059,Z897,Z897⟩,Z1546,Z2457⟩,⟨⟨Z404,Z3668,Z404,Z404⟩,⟨(R u21 Z1044 21),(R Z4144 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u100 Z1751 100),Z2688⟩,⟨⟨Z544,Z3870,Z544,Z544⟩,Z1217,(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨(R Z720 u110 110),Z3966,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1424,Z2196,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨Z158,Z3524,Z158,Z158⟩,⟨(R Z930 u81 81),Z4077,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u127 Z1583 127),Z2564⟩,⟨⟨Z459,Z3752,Z459,Z459⟩,⟨(R u21 Z1077 21),Z4165,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u100 Z1798 100),Z2770⟩,⟨⟨Z567,(R Z3907 u42 42),Z567,Z567⟩,(R u57 Z1242 57),(R u101 Z1999 101),(R u121 Z2944 121)⟩,⟨⟨Z773,Z3989,Z773,Z773⟩,Z1440,(R u37 Z2290 37),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z805,Z4027,Z805,Z805⟩,Z1500,Z2391⟩,⟨⟨(R Z270 u5 5),Z3593,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z980,Z4100,Z980,Z980⟩,Z1634,Z2618⟩,⟨⟨Z501,Z3810,Z501,Z501⟩,(R u21 Z1131 21),(R u37 Z1875 37),Z2838⟩,⟨⟨Z619,Z3932,Z619,Z619⟩,Z1326,Z2064,(R u127 (R u121 Z3037 121) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z823,Z4045,Z823,Z823⟩,Z1532,Z2426⟩,⟨⟨Z333,Z3635,Z333,Z333⟩,⟨Z1018,Z4130,Z1018,Z1018⟩,(R u37 (R u1 Z1672 1) 37),(R u100 Z2676 100)⟩,⟨⟨Z522,Z3841,Z522,Z522⟩,(R u85 Z1171 85),(R u37 Z1906 37),Z2908⟩,⟨⟨(R Z670 u69 69),Z3952,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1366 u28 28),(R (R (R Z2169 u108 108) u110 110) u122 122),(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z903,Z4063,Z903,Z903⟩,Z1553,(R (R (R Z2484 u108 108) u110 110) u128 128)⟩,⟨⟨(R u1 Z415 1),Z3691,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u21 Z1050 21),Z4149,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1755,(R u100 Z2692 100)⟩,⟨⟨Z548,Z3887,Z548,Z548⟩,Z1222,(R u37 Z1962 37),(R u57 Z2927 57)⟩,⟨⟨Z735,Z3971,Z735,Z735⟩,Z1428,(R Z2217 u108 108),(R u127 Z3252 127)⟩⟩,⟨⟨⟨Z175,Z3546,Z175,Z175⟩,⟨Z941,Z4084,Z941,Z941⟩,Z1587,Z2568⟩,⟨⟨Z470,Z3757,Z470,Z470⟩,(R u21 Z1081 21),Z1808,Z2790⟩,⟨⟨(R Z589 u28 28),Z3913,(R Z589 u28 28),(R Z589 u28 28)⟩,(R u57 Z1254 57),Z2020,(R u57 Z2950 57)⟩,⟨⟨Z778,Z3999,Z778,Z778⟩,Z1444,(R u101 Z2317 101),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3386,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z810,Z4031,Z810,Z810⟩,Z1512,(R u127 Z2411 127)⟩,⟨⟨Z288,Z3606,Z288,Z288⟩,⟨(R Z985 u81 81),(R Z4117 u42 42),(R Z985 u81 81),(R Z985 u81 81)⟩,Z1640,Z2641⟩,⟨⟨Z506,Z3816,Z506,Z506⟩,(R u21 Z1142 21),(R u37 Z1882 37),Z2842⟩,⟨⟨Z631,(R Z3936 u56 56),Z631,Z631⟩,(R Z1337 u122 122),(R u121 Z2093 121),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z827,Z4050,Z827,Z827⟩,Z1538,Z2435⟩,⟨⟨(R Z349 u69 69),Z3642,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1028,Z4135,Z1028,Z1028⟩,(R u101 (R u65 Z1698 65) 101),Z2680⟩,⟨⟨Z531,Z3860,Z531,Z531⟩,Z1188,(R u37 Z1911 37),(R u57 Z2914 57)⟩,⟨⟨Z692,Z3956,Z692,Z692⟩,Z1389,Z2181,(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3509,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z921,Z4069,Z921,Z921⟩,Z1565,Z2488⟩,⟨⟨(R u65 Z437 65),Z3722,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1060 85),(R Z4154 u56 56),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1765,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z555,Z3895,Z555,Z555⟩,Z1226,(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨⟨Z746,Z3976,Z746,Z746⟩,Z1432,(R Z2221 u108 108),(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3551,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z946,Z4088,Z946,Z946⟩,(R u127 Z1592 127),Z2586⟩,⟨⟨(R Z481 u42 42),Z3762,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1102,(R u100 Z1854 100),Z2794⟩,⟨⟨Z596,Z3918,Z596,Z596⟩,(R u121 Z1274 121),(R u100 Z2043 100),Z2999⟩,⟨⟨Z782,(R Z4009 u56 56),Z782,Z782⟩,(R u21 Z1449 21),Z2332,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3328,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z788,Z4019,Z788,Z788⟩,Z1470,Z2345⟩,⟨⟨(R u100 Z187 100),Z3569,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z967,Z4093,Z967,Z967⟩,(R u127 Z1599 127),(R Z2593 u122 122)⟩,⟨⟨Z491,Z3780,Z491,Z491⟩,(R u85 Z1108 85),(R (R u100 Z1866 100) u108 108),Z2799⟩,⟨⟨Z608,Z3924,Z608,Z608⟩,(R Z1309 u28 28),Z2051,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3403,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z816,Z4037,Z816,Z816⟩,Z1518,(R u127 Z2416 127)⟩,⟨⟨Z308,Z3613,Z308,Z308⟩,⟨Z995,(R Z4122 u42 42),Z995,Z995⟩,(R Z1654 u128 128),Z2647⟩,⟨⟨Z515,Z3822,Z515,Z515⟩,(R u85 Z1158 85),(R u101 Z1891 101),Z2886⟩,⟨⟨Z648,Z3943,Z648,Z648⟩,Z1352,(R u121 Z2109 121),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,Z4056,Z883,Z883⟩,Z1543,(R u64 Z2449 64)⟩,⟨⟨Z400,Z3661,Z400,Z400⟩,⟨Z1039,Z4141,Z1039,Z1039⟩,(R (R Z1734 u36 36) u42 42),(R u100 Z2685 100)⟩,⟨⟨Z541,Z3866,Z541,Z541⟩,Z1213,(R u101 Z1935 101),(R u57 Z2920 57)⟩,⟨⟨Z709,Z3963,Z709,Z709⟩,Z1421,Z2193,(R u64 Z3172 64)⟩⟩,⟨⟨⟨Z141,Z3519,Z141,Z141⟩,⟨Z926,Z4074,Z926,Z926⟩,(R Z1578 u63 63),Z2560⟩,⟨⟨(R u65 Z449 65),Z3741,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 Z1073 85),Z4159,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R Z1788 u36 36),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z560,Z3902,Z560,Z560⟩,Z1232,(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨⟨Z757,Z3983,Z757,Z757⟩,Z1437,Z2242,(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3347,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z793,Z4024,Z793,Z793⟩,(R u85 Z1487 85),Z2386⟩,⟨⟨Z261,Z3577,Z261,Z261⟩,⟨Z971,Z4097,Z971,Z971⟩,(R u64 Z1622 64),Z2615⟩,⟨⟨Z498,Z3789,Z498,Z498⟩,Z1128,(R (R u100 Z1870 100) u108 108),Z2806⟩,⟨⟨(R Z616 u108 108),(R Z3929 u42 42),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1313,(R u100 Z2056 100),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3425,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z820,Z4042,Z820,Z820⟩,Z1527,Z2421⟩,⟨⟨(R Z326 u5 5),Z3620,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1014 u28 28),Z4127,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R Z1658 u128 128),Z2662⟩,⟨⟨Z519,Z3833,Z519,Z519⟩,(R u85 Z1168 85),(R u101 Z1901 101),Z2901⟩,⟨⟨(R Z666 u69 69),Z3948,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1363 u28 28),(R (R (R Z2166 u108 108) u110 110) u122 122),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z898,Z4060,Z898,Z898⟩,Z1547,Z2470⟩,⟨⟨Z405,Z3670,Z405,Z405⟩,⟨(R u21 Z1046 21),Z4145,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u100 Z1752 100),(R u100 Z2689 100)⟩,⟨⟨Z545,Z3874,Z545,Z545⟩,Z1218,(R Z1957 u110 110),(R u57 Z2924 57)⟩,⟨⟨(R Z722 u110 110),Z3967,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1425,Z2209,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3525,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z932 u81 81),(R Z4081 u42 42),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1584,Z2565⟩,⟨⟨Z460,Z3753,Z460,Z460⟩,(R u21 Z1078 21),(R u100 Z1799 100),Z2771⟩,⟨⟨(R Z586 u28 28),Z3908,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u57 Z1245 57),(R u101 Z2000 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z775,Z3990,Z775,Z775⟩,Z1441,(R u37 Z2291 37),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z806,Z4028,Z806,Z806⟩,Z1506,Z2395⟩,⟨⟨(R Z272 u5 5),Z3595,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z981,(R Z4114 u42 42),Z981,Z981⟩,Z1635,Z2619⟩,⟨⟨Z503,Z3811,Z503,Z503⟩,(R u21 Z1132 21),(R u37 Z1878 37),Z2839⟩,⟨⟨Z621,Z3933,Z621,Z621⟩,Z1328,(R u57 Z2076 57),(R u127 (R u121 Z3038 121) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z824,(R Z4046 u56 56),Z824,Z824⟩,Z1533,(R u127 Z2427 127)⟩,⟨⟨Z334,Z3637,Z334,Z334⟩,⟨Z1019,Z4131,Z1019,Z1019⟩,(R u37 (R u1 Z1677 1) 37),Z2677⟩,⟨⟨Z524,Z3854,Z524,Z524⟩,Z1180,(R u37 Z1908 37),(R Z2909 u128 128)⟩,⟨⟨Z671,Z3953,Z671,Z671⟩,Z1372,Z2170,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z904,Z4065,Z904,Z904⟩,Z1554,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨(R u1 Z417 1),Z3716,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1052 21),(R Z4150 u56 56),(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z1756,(R u100 Z2693 100)⟩,⟨⟨Z550,Z3888,Z550,Z550⟩,Z1223,(R u37 Z1969 37),(R u57 Z2928 57)⟩,⟨⟨Z736,Z3972,Z736,Z736⟩,Z1429,(R Z2218 u108 108),(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3547,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z943,Z4085,Z943,Z943⟩,(R u127 Z1588 127),Z2579⟩,⟨⟨Z471,Z3758,Z471,Z471⟩,(R u21 Z1083 21),Z1817,Z2791⟩,⟨⟨(R Z590 u28 28),(R Z3914 u56 56),(R Z590 u28 28),(R Z590 u28 28)⟩,(R u121 Z1265 121),Z2026,(R u57 Z2951 57)⟩,⟨⟨Z779,Z4001,Z779,Z779⟩,Z1445,(R u101 Z2320 101),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3388,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z4032,Z811,Z811⟩,Z1513,Z2412⟩,⟨⟨Z292,Z3608,Z292,Z292⟩,⟨(R Z988 u81 81),(R Z4118 u42 42),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1643,Z2642⟩,⟨⟨Z507,Z3817,Z507,Z507⟩,(R u21 Z1144 21),(R u37 Z1885 37),(R u127 Z2849 127)⟩,⟨⟨Z634,Z3937,Z634,Z634⟩,(R Z1338 u122 122),(R u121 Z2096 121),Z3052⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3445,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4051,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1539,(R u64 Z2438 64)⟩,⟨⟨(R Z352 u69 69),Z3644,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1031,Z4136,Z1031,Z1031⟩,(R u101 (R u65 Z1703 65) 101),(R u100 Z2681 100)⟩,⟨⟨Z532,Z3861,Z532,Z532⟩,Z1193,(R u37 Z1913 37),(R u57 Z2916 57)⟩,⟨⟨Z694,(R Z3957 u56 56),Z694,Z694⟩,Z1390,Z2183,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z922,Z4070,Z922,Z922⟩,Z1570,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z440 65),Z3724,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u85 Z1062 85),(R Z4155 u56 56),(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1782,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z556,Z3896,Z556,Z556⟩,Z1227,(R u37 Z1973 37),(R u121 Z2937 121)⟩,⟨⟨Z747,(R Z3977 u56 56),Z747,Z747⟩,Z1433,Z2222,(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨⟨Z181,Z3563,Z181,Z181⟩,⟨Z954,Z4089,Z954,Z954⟩,(R u127 Z1595 127),(R Z2588 u122 122)⟩,⟨⟨(R Z484 u42 42),Z3763,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1103 85),(R u100 Z1856 100),Z2795⟩,⟨⟨Z597,Z3919,Z597,Z597⟩,(R u121 Z1277 121),Z2045,(R u57 Z3001 57)⟩,⟨⟨Z783,Z4011,Z783,Z783⟩,(R u21 Z1452 21),Z2333,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3337,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z789,Z4020,Z789,Z789⟩,(R u85 Z1475 85),(R Z2354 u42 42)⟩,⟨⟨Z188,Z3570,Z188,Z188⟩,⟨Z968,Z4094,Z968,Z968⟩,Z1600,Z2594⟩,⟨⟨Z492,Z3783,Z492,Z492⟩,(R u85 Z1109 85),(R u100 Z1867 100),Z2802⟩,⟨⟨(R Z613 u108 108),Z3925,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1310 u28 28),Z2052,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z817,(R Z4039 u42 42),Z817,Z817⟩,Z1519,Z2417⟩,⟨⟨Z309,Z3614,Z309,Z309⟩,⟨Z1001,Z4124,Z1001,Z1001⟩,(R Z1655 u128 128),Z2649⟩,⟨⟨Z516,Z3823,Z516,Z516⟩,(R u85 Z1159 85),(R u101 Z1892 101),Z2888⟩,⟨⟨Z651,Z3945,Z651,Z651⟩,Z1355,Z2112,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z894,Z4057,Z894,Z894⟩,Z1544,(R u64 Z2452 64)⟩,⟨⟨Z402,Z3663,Z402,Z402⟩,⟨Z1040,Z4142,Z1040,Z1040⟩,(R u100 Z1749 100),Z2686⟩,⟨⟨Z542,Z3867,Z542,Z542⟩,Z1215,(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨Z711,Z3964,Z711,Z711⟩,Z1422,Z2194,(R u64 Z3173 64)⟩⟩,⟨⟨⟨Z149,Z3521,Z149,Z149⟩,⟨Z927,(R Z4075 u56 56),Z927,Z927⟩,Z1580,Z2562⟩,⟨⟨(R u65 Z450 65),Z3746,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z4162 u56 56),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,(R u100 Z1796 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z564,Z3903,Z564,Z564⟩,Z1235,(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨Z763,Z3985,Z763,Z763⟩,Z1438,(R u37 Z2284 37),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z4025,Z795,Z795⟩,(R u85 Z1493 85),Z2387⟩,⟨⟨Z262,Z3578,Z262,Z262⟩,⟨Z972,Z4098,Z972,Z972⟩,(R Z1627 u28 28),Z2616⟩,⟨⟨Z499,Z3791,Z499,Z499⟩,Z1129,(R u37 Z1873 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R Z617 u108 108),Z3930,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1314 u28 28),Z2057,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3427,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z821,Z4043,Z821,Z821⟩,Z1529,(R u127 Z2424 127)⟩,⟨⟨Z331,Z3632,Z331,Z331⟩,⟨(R Z1015 u28 28),Z4128,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1659,Z2674⟩,⟨⟨Z520,Z3835,Z520,Z520⟩,(R u85 Z1169 85),(R u101 (R Z1904 u69 69) 101),(R Z2906 u128 128)⟩,⟨⟨(R Z668 u69 69),(R Z3950 u42 42),(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1364 u28 28),(R (R Z2167 u108 108) u122 122),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z899,(R Z4061 u56 56),Z899,Z899⟩,Z1550,(R (R (R Z2482 u108 108) u110 110) u128 128)⟩,⟨⟨(R u1 Z408 1),Z3689,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1048 21),Z4146,(R u21 Z1048 21),(R u21 Z1048 21)⟩,(R u100 Z1753 100),(R u100 Z2690 100)⟩,⟨⟨Z546,Z3875,Z546,Z546⟩,Z1219,Z1958,(R u57 Z2925 57)⟩,⟨⟨(R Z723 u110 110),Z3968,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1426,Z2214,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨Z173,Z3528,Z173,Z173⟩,⟨(R Z934 u81 81),(R Z4082 u42 42),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1585,Z2566⟩,⟨⟨Z462,Z3754,Z462,Z462⟩,(R u21 Z1079 21),(R u100 Z1800 100),Z2772⟩,⟨⟨Z587,Z3909,Z587,Z587⟩,(R u57 Z1248 57),Z2009,(R u57 Z2947 57)⟩,⟨⟨Z776,(R Z3995 u42 42),Z776,Z776⟩,Z1442,Z2299,(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z807,Z4029,Z807,Z807⟩,Z1507,(R Z2408 u63 63)⟩,⟨⟨Z284,Z3601,Z284,Z284⟩,⟨Z982,(R Z4115 u42 42),Z982,Z982⟩,Z1637,Z2620⟩,⟨⟨Z504,Z3813,Z504,Z504⟩,(R u21 Z1133 21),(R u37 Z1879 37),(R u127 Z2840 127)⟩,⟨⟨Z622,Z3934,Z622,Z622⟩,Z1331,(R u57 Z2080 57),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3436,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z825,Z4047,Z825,Z825⟩,Z1536,(R u127 Z2428 127)⟩,⟨⟨Z345,Z3639,Z345,Z345⟩,⟨Z1021,Z4133,Z1021,Z1021⟩,(R u37 (R u1 Z1678 1) 37),Z2678⟩,⟨⟨Z528,Z3858,Z528,Z528⟩,Z1182,(R u37 Z1909 37),(R Z2910 u128 128)⟩,⟨⟨Z678,Z3954,Z678,Z678⟩,Z1384,Z2175,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z906,Z4066,Z906,Z906⟩,Z1558,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z429,Z3718,Z429,Z429⟩,⟨(R u21 Z1057 21),Z4151,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1758,Z2695⟩,⟨⟨Z551,Z3891,Z551,Z551⟩,Z1224,(R u37 Z1970 37),(R u57 Z2929 57)⟩,⟨⟨Z742,Z3973,Z742,Z742⟩,Z1430,(R Z2219 u108 108),(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3548,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z944,Z4086,Z944,Z944⟩,(R u127 Z1589 127),Z2580⟩,⟨⟨Z473,Z3759,Z473,Z473⟩,(R u21 Z1085 21),(R u100 Z1847 100),Z2792⟩,⟨⟨(R Z591 u28 28),Z3915,(R Z591 u28 28),(R Z591 u28 28)⟩,(R u121 Z1268 121),(R (R Z2034 u36 36) u56 56),(R u57 Z2953 57)⟩,⟨⟨Z780,Z4003,Z780,Z780⟩,Z1446,(R u101 Z2322 101),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z812,Z4034,Z812,Z812⟩,Z1514,Z2413⟩,⟨⟨Z293,Z3609,Z293,Z293⟩,⟨Z989,(R Z4119 u42 42),Z989,Z989⟩,Z1644,Z2644⟩,⟨⟨Z510,Z3818,Z510,Z510⟩,(R u21 Z1145 21),(R u37 (R Z1888 u5 5) 37),(R u127 Z2850 127)⟩,⟨⟨(R Z643 u5 5),Z3938,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1339 u122 122),(R u121 Z2100 121),(R u64 Z3069 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4052,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1540,(R u64 Z2441 64)⟩,⟨⟨Z363,Z3645,Z363,Z363⟩,⟨Z1036,(R Z4137 u56 56),Z1036,Z1036⟩,(R u101 (R u65 Z1704 65) 101),Z2682⟩,⟨⟨Z534,Z3862,Z534,Z534⟩,Z1194,(R u37 Z1915 37),(R u57 Z2917 57)⟩,⟨⟨Z697,Z3958,Z697,Z697⟩,Z1391,Z2185,Z3158⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3514,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z923,Z4071,Z923,Z923⟩,(R Z1575 u63 63),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z441 65),Z3733,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1064 85),Z4156,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1784,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z557,Z3897,Z557,Z557⟩,Z1228,(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨⟨Z748,Z3978,Z748,Z748⟩,Z1434,Z2229,(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3564,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z956,Z4090,Z956,Z956⟩,Z1596,(R Z2589 u122 122)⟩,⟨⟨Z486,Z3764,Z486,Z486⟩,(R u85 Z1104 85),(R u100 Z1857 100),Z2796⟩,⟨⟨Z602,Z3920,Z602,Z602⟩,(R Z1282 u81 81),Z2047,(R u57 Z3002 57)⟩,⟨⟨Z784,Z4013,Z784,Z784⟩,(R u21 Z1461 21),Z2339,Z3324⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
