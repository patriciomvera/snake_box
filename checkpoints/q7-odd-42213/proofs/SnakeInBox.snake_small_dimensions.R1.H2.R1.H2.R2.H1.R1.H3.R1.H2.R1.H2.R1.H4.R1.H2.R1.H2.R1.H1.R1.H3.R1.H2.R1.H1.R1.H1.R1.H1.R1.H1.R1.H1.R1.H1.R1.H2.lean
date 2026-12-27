import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s801280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (lf 10920688686960707141640) (lf 9445602264933595545760) (lf 15906676909)) (node (node (lf 918828891648401540) (lf 3539321) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622121) (lf 6241755149) (lf 16712130743)) (node (node (lf 10256632915856673882118) (lf 136351522422836) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 105015777091751) (lf 136903761928345) (lf 3195139)) (node (lf 35736342732817) (lf 106115557138589) (lf 131407277777063) (lf 3522863))) (node (node (node (lf 11074084997) (lf 3277149) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 5302198343) (lf 132507192058031)) (node (node (lf 44532435656713) (lf 86871619387416) (lf 44532435656713) (lf 44532435656713)) (lf 97318524493969) (lf 7449862223) (lf 1153058409375531192)) (node (node (lf 32437673631771) (lf 125357748158536) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297241) (lf 6241869853) (lf 3244301)) (node (lf 29140078370853) (lf 35738356146207) (lf 62129454243881) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3359079) (lf 11208351879) (lf 11208351879)) (lf 90673421238059478307602444) (lf 44535120437257) (lf 13577312605488510992464)) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 62127843385361) (lf 140754267504860)) (node (lf 33537319477269) (lf 4228358203) (lf 122610177917086) (lf 3244315)) (node (lf 125905692565637) (lf 140200686117047) (lf 128108608659657) (lf 3440961))) (node (node (node (lf 92919001325703) (lf 3441009) (lf 92919001325703) (lf 92919001325703)) (lf 3154436111) (lf 647245) (lf 9445818464106941382832)) (node (node (lf 99516339658901) (lf 100066832859176) (lf 99516339658901) (lf 99516339658901)) (lf 1387137825643986964) (lf 186923151458372) (lf 9445881521099733975230)) (node (lf 4228128799) (lf 1548349) (lf 130307766132901) (lf 3309863)) (node (lf 96218610196615) (lf 35738356260913) (lf 132506789159081) (lf 3424585)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (lf 10920940892388331913224) (lf 5167980613) (lf 69826572574823)) (node (node (lf 9961593105864873598982) (lf 3309947) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62126769446959) (lf 14832738501) (lf 2039929)) (node (node (lf 2214797321) (lf 1490998) (lf 2214797321) (lf 2214797321)) (lf 1107986675685277862) (lf 1794139) (lf 3293443)) (node (lf 10625612834976808796176) (lf 12953559197) (lf 9076870068535266394278) (lf 3227955))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 5302181895) (lf 140203773452495)) (node (node (lf 82209907429036952849072140) (lf 105563317338136) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030849681) (lf 16040730831) (lf 8255135803)) (node (node (lf 10404368998033204142098) (lf 139651399532616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973658265) (lf 14832738461) (lf 3326223)) (node (lf 55528088969221) (lf 69823216705567) (lf 66528037642341) (lf 3178813))) (node (node (node (lf 40134925950983) (lf 3539303) (lf 40134925950983) (lf 40134925950983)) (lf 12684992677) (lf 99135754527527676485861384) (lf 13577312605488242360368)) (node (node (lf 1946361877) (lf 131951865233436) (lf 1946361877) (lf 1946361877)) (lf 12550840499) (lf 132505178595529) (lf 140753327849660)) (node (lf 51129237020685) (lf 4228341811) (lf 15504023779) (lf 3178785)) (node (lf 1026919682631049348) (lf 105015911309471) (lf 132506789404841) (lf 3178821))) (node (node (node (lf 92919001325701) (lf 3539313) (lf 92919001325701) (lf 92919001325701)) (lf 91277957943850287122137102) (lf 1695949) (lf 811059)) (node (node (lf 810733705035423890) (lf 125355600674856) (lf 810733705035423890) (lf 810733705035423890)) (lf 103915996881045) (lf 186923151294484) (lf 17249067257)) (node (lf 4228112399) (lf 35738221977645) (lf 1062975421309026468) (lf 3424553)) (node (lf 127004935774343) (lf 11806208975238779502624) (lf 1941613) (lf 3162443)))) (node (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 5167947781) (lf 69826438291535)) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (lf 35737416605713) (lf 15906480269) (lf 206716307046488)) (node (node (lf 119307280490633) (lf 139650191573046) (lf 119307280490633) (lf 119307280490633)) (lf 101717107974313) (lf 8255168603) (lf 3416479)) (node (lf 88521357631633) (lf 12684992669) (lf 9076870067985174806694) (lf 3424565))) (node (node (node (lf 73735) (lf 3228003) (lf 73735) (lf 73735)) (lf 4094042157) (lf 127007083520135) (lf 1144046262788341934)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 16040845519) (lf 2056379)) (node (node (lf 102815008792731) (lf 2031736) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184553) (lf 6376087583) (lf 3227927)) (node (lf 10773348927599370608644) (lf 96114251527134608856891438) (lf 66527500738601) (lf 3309885))) (node (node (node (lf 22541666230281) (lf 3342701) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 119310502125705) (lf 132507192107185)) (node (node (lf 1946329093) (lf 100066161770526) (lf 1946329093) (lf 1946329093)) (lf 837769598330101906) (lf 132505178546321) (lf 69826438225983)) (node (lf 121506840682645) (lf 8254873627) (lf 55531981545509) (lf 3326241)) (node (lf 56628540153895) (lf 140200551833775) (lf 136905372803301) (lf 3342661))) (node (node (node (lf 110512261177481) (lf 3539315) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 1679437) (lf 2023635)) (node (node (lf 253977) (lf 139649252048936) (lf 253977) (lf 253977)) (lf 846776247694688404) (lf 188022797303878) (lf 141304358969537)) (node (lf 999887088878043278) (lf 11658630518499585654812) (lf 61029808365639) (lf 3195179)) (node (lf 819750800968704134) (lf 1441187619047604256) (lf 1639371844329504812) (lf 3293515)))) (node (node (node (node (lf 4630618117) (lf 3440987) (lf 4630618117) (lf 4630618117)) (lf 8560118005452542083208) (lf 125907571875973) (lf 13503584177088541343790)) (node (node (lf 26939175854089) (lf 3506559) (lf 26939175854089) (lf 26939175854089)) (lf 62125695639569) (lf 6376005711) (lf 1153058410315186392)) (node (node (lf 972878685320454292) (lf 131954281152576) (lf 972878685320454292) (lf 972878685320454292)) (lf 106115288719513) (lf 14967070875) (lf 3178761)) (node (lf 88521223381137) (lf 35738356244511) (lf 57731273498697) (lf 3359031))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (lf 3020201997) (lf 44535120453701) (lf 1974385)) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 1712209) (lf 16846266589)) (node (node (lf 1286173) (lf 139653278580836) (lf 1286173) (lf 1286173)) (lf 9150449853405433594024) (lf 12913288357382577569822) (lf 3424537)) (node (lf 125906229469349) (lf 106115691405471) (lf 62129453998121) (lf 3309887))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 8560226109437932765320) (lf 9445818464107210014928)) (node (node (lf 86321931657363) (lf 126454441230366) (lf 86321931657363) (lf 86321931657363)) (lf 29140480991253) (lf 14698569875) (lf 1720444884026638398)) (node (lf 8117414157133615890572) (lf 12819325083) (lf 13134568226422340206628) (lf 3162407)) (node (lf 10847144907794660253702) (lf 9371810785588751548590) (lf 136904835899561) (lf 3293511))) (node (node (node (lf 9887797121271134789636) (lf 3424633) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819226767) (lf 6241755205) (lf 1859763)) (node (node (lf 450579) (lf 1474612) (lf 450579) (lf 450579)) (lf 3691405351) (lf 729113) (lf 17248952513)) (node (lf 1318945) (lf 12953559227) (lf 13208364209916567371846) (lf 3326251)) (node (lf 26940786663461) (lf 141300197728441) (lf 16175177933) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (lf 10920940892388331929636) (lf 9445602264933327044768) (lf 15906480301)) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (lf 26941189333009) (lf 14027432133) (lf 17114783975)) (node (node (lf 1253401) (lf 139650057355316) (lf 1253401) (lf 1253401)) (lf 855785096552530086) (lf 16644776136) (lf 3227907)) (node (lf 35736342700049) (lf 12953559221) (lf 128108608413863) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3293533) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 6912811079) (lf 140203907735759)) (node (node (lf 82208726765350394861289480) (lf 92369177608216) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132503030849705) (lf 6375989263) (lf 2056315)) (node (node (lf 50029859676187) (lf 126457259802696) (lf 50029859676187) (lf 50029859676187)) (lf 106115288703145) (lf 6241755165) (lf 3211535)) (node (lf 55528357437477) (lf 69823350956079) (lf 66527500755017) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3408231) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 99135754527527676485877828) (lf 13577312605488510992432)) (node (node (lf 1677893651) (lf 1277980) (lf 1677893651) (lf 1677893651)) (lf 3959873587) (lf 12396716465226540220488) (lf 140754267504828)) (node (lf 51129505521685) (lf 4094124083) (lf 1859683) (lf 3277083)) (node (lf 125906229436549) (lf 106115691307167) (lf 128108608659625) (lf 3473729))) (node (node (node (lf 110511187370119) (lf 3457393) (lf 110511187370119) (lf 110511187370119)) (lf 7449468967) (lf 745549) (lf 9445818463007429755056)) (node (node (lf 99516071190661) (lf 105564391079976) (lf 99516071190661) (lf 99516071190661)) (lf 11363464594523139899412) (lf 1531274456746983444) (lf 9445881521099197104318)) (node (lf 6375612447) (lf 35738222026805) (lf 1062977070778040516) (lf 3326247)) (node (lf 127005338443943) (lf 35738356260897) (lf 136904835670185) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 6778593349) (lf 62129856897071)) (node (node (lf 87420906365063) (lf 3342715) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605737) (lf 15906480325) (lf 206716307046488)) (node (node (lf 10330573015638421438472) (lf 125356540198966) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1107989974287311014) (lf 6376104027) (lf 3318163)) (node (lf 10625612834976808763408) (lf 103915996946589) (lf 8781695141208057757862) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (lf 12483674284) (lf 6912794631) (lf 140203773452463)) (node (node (lf 82209907429036952849055752) (lf 109961363914776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766697) (lf 14966972615) (lf 1702429936633724986)) (node (node (lf 10404369013426366930962) (lf 1867876) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614280873) (lf 121510666272924) (lf 3522833)) (node (lf 55528894341157) (lf 69823216672815) (lf 62129454227529) (lf 3195197))) (node (node (node (lf 22541666164741) (lf 3178861) (lf 22541666164741) (lf 22541666164741)) (lf 11611185293) (lf 114912455614661) (lf 13577312604388730732592)) (node (node (lf 29138736029701) (lf 139648446742556) (lf 29138736029701) (lf 29138736029701)) (lf 12148170899) (lf 114912858284177) (lf 2089087)) (node (lf 51131384569877) (lf 4228341787) (lf 15436906723) (lf 3211553)) (node (lf 1368103) (lf 140200551866551) (lf 136904835915977) (lf 3227973))) (node (node (node (lf 110511187370117) (lf 3359091) (lf 110511187370117) (lf 110511187370117)) (lf 11879702695) (lf 1794253) (lf 203417839222834)) (node (node (lf 810733704834072708) (lf 126455112319016) (lf 810733704834072708) (lf 810733704834072708)) (lf 846777897163571364) (lf 6376071239) (lf 17249067249)) (node (lf 6375858207) (lf 35738221977629) (lf 1062977070777794724) (lf 3457321)) (node (lf 127005875364007) (lf 1441187619047702576) (lf 62129722662989) (lf 3195211)))) (node (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (lf 128105521160329) (lf 6778560517) (lf 69826438291503)) (node (node (lf 927837190414786694) (lf 3408255) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446957) (lf 8707854109071898083468) (lf 206716307046488)) (node (node (lf 119309428072601) (lf 109964048269376) (lf 119309428072601) (lf 119309428072601)) (lf 101717107974297) (lf 8255135771) (lf 3514795)) (node (lf 106113677910173) (lf 7084401006900703232156) (lf 1908841) (lf 3473717))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (lf 3288702989) (lf 113263121064070) (lf 1080995317645164718)) (node (node (lf 172051) (lf 131951596797976) (lf 172051) (lf 172051)) (lf 132504104607917) (lf 14966972559) (lf 17114816699)) (node (node (lf 120407194837147) (lf 2080894) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184537) (lf 8523604047) (lf 3277079)) (node (lf 99517413531813) (lf 96114251527134608856825886) (lf 57731139051561) (lf 3211583))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 40134926016521) (lf 40134926016521)) (lf 15906218125) (lf 119311039013061) (lf 132507192074417)) (node (node (lf 3557007381) (lf 105563719991326) (lf 3557007381) (lf 3557007381)) (lf 1482805) (lf 1080978823360118984) (lf 1720444884832075870)) (node (lf 8117288054694580748428) (lf 94905178124558541550665754) (lf 57731139018789) (lf 3178789)) (node (lf 56627600613383) (lf 140200551833759) (lf 132506789388489) (lf 3162439))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 5436448837) (lf 2023603)) (node (node (lf 204807) (lf 100067638165556) (lf 204807) (lf 204807)) (lf 846777897163456660) (lf 1777753) (lf 141304358904001)) (node (lf 999903581619609754) (lf 11658617006051033448476) (lf 61029808365607) (lf 3244331)) (node (lf 1035923583082487942) (lf 1441187618913386528) (lf 1639370194458083372) (lf 3342667)))) (node (node (node (node (lf 2483200005) (lf 3178845) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 112163609419908) (lf 13503584176538181550126)) (node (node (lf 44531361898505) (lf 3539327) (lf 44531361898505) (lf 44531361898505)) (lf 62126769446929) (lf 6375989319) (lf 1153058410315186360)) (node (node (lf 972878684850651272) (lf 136352327729216) (lf 972878684850651272) (lf 972878684850651272)) (lf 136902151184567) (lf 16846119067) (lf 3211529)) (node (lf 106113677893785) (lf 69823350956091) (lf 57731273498665) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3457381) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 57729259987013) (lf 62129856946257)) (node (node (lf 14161191059) (lf 98966515908636) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 62127843434569) (lf 17248919773)) (node (node (lf 18143888236565) (lf 131956831289446) (lf 18143888236565) (lf 18143888236565)) (lf 9150449853405433495704) (lf 140202699612319) (lf 3473689)) (node (lf 125905424130181) (lf 140200686117051) (lf 66527500509225) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719375) (lf 8560262138234951729288) (lf 9445818464107210014896)) (node (node (lf 99516071190675) (lf 131951999451166) (lf 99516071190675) (lf 99516071190675)) (lf 33538661720085) (lf 14631461010) (lf 14093884496544365527102)) (node (lf 1302559) (lf 16845889723) (lf 13134550210374361710628) (lf 3211559)) (node (lf 10847144912192706764806) (lf 9371810785588751483038) (lf 128108474212521) (lf 3342663))) (node (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 7315497029) (lf 1126035161941164210)) (node (node (lf 253959) (lf 125356405981236) (lf 253959) (lf 253959)) (lf 4228309031) (lf 8120901705) (lf 1157564758855909568)) (node (lf 35736342749213) (lf 103916399665309) (lf 13208364209916567371814) (lf 3391789)) (node (lf 22542605918217) (lf 141300197728433) (lf 16175177901) (lf 3293521))))) (node (node (node (node (node (lf 155655) (lf 3473749) (lf 155655) (lf 155655)) (lf 10920940888539839889416) (lf 9445602263833815416992) (lf 1080994217999302828)) (node (node (lf 9961593097067841052678) (lf 3219847) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 62125695688745) (lf 14832771277) (lf 17114783927)) (node (node (lf 2214797333) (lf 105565330604086) (lf 2214797333) (lf 2214797333)) (lf 9076653869361651925158) (lf 14564262040) (lf 3252619)) (node (lf 10625473221738958618640) (lf 106115557073053) (lf 131407143297191) (lf 3244337))) (node (node (node (lf 11074117765) (lf 3342685) (lf 11074117765) (lf 11074117765)) (lf 163831125229612) (lf 4899528711) (lf 140203907735727)) (node (node (lf 82209907356971112272592904) (lf 98966247473176) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751783057) (lf 100949364644900102929432590) (lf 8523833435)) (node (node (lf 50031738740763) (lf 131954818023496) (lf 50031738740763) (lf 50031738740763)) (lf 106115288703129) (lf 1567303803656044572) (lf 3244303)) (node (lf 29139809902597) (lf 69823350956063) (lf 66527500754985) (lf 3359035))) (node (node (node (lf 891803995215036551) (lf 3424615) (lf 891803995215036551) (lf 891803995215036551)) (lf 12685025453) (lf 99135754527523827993837576) (lf 111225344864161882050265136)) (node (node (lf 1946329107) (lf 125354795368476) (lf 1946329107) (lf 1946329107)) (lf 11289668611578937106450) (lf 12396576851988690042896) (lf 140754267373756)) (node (lf 51131384602653) (lf 4094124059) (lf 6913040483) (lf 3522845)) (node (lf 810742502202318980) (lf 140200686117039) (lf 136905372803303) (lf 3522881))) (node (node (node (lf 110512261111943) (lf 3482023) (lf 110512261111943) (lf 110512261111943)) (lf 4228243471) (lf 745551) (lf 1007715)) (node (node (lf 99516339626117) (lf 109962437656616) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136010772) (lf 186923151458324) (lf 9445881518900173848766)) (node (lf 52231030448159) (lf 35738222026781) (lf 1062977070778040484) (lf 3375401)) (node (lf 100616656707719) (lf 35738356162593) (lf 8855486620552901755048) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (lf 101716705222823) (lf 4899512325) (lf 69826572574799)) (node (node (lf 113810124972175) (lf 3416479) (lf 113810124972175) (lf 113810124972175)) (lf 26941055115281) (lf 13758931085) (lf 25233924200)) (node (node (lf 88520954912905) (lf 126456051843126) (lf 88520954912905) (lf 88520954912905)) (lf 1107989974220161190) (lf 8255152219) (lf 3326211)) (node (lf 10625612834976674545680) (lf 12685058221) (lf 9076843046387410583718) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 12027736546106405347334) (lf 131407143362735)) (node (node (lf 7674638256168252850312) (lf 1245208) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 16040714439) (lf 2089211)) (node (node (lf 10404369013426501148690) (lf 1884262) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136901614280857) (lf 1826911) (lf 3178773)) (node (lf 55528894275589) (lf 69823216607263) (lf 62129454227497) (lf 3244349))) (node (node (node (lf 40133852209157) (lf 3244397) (lf 40133852209157) (lf 40133852209157)) (lf 15906218149) (lf 119310502125765) (lf 132507192107241)) (node (node (lf 1677893637) (lf 92369580261406) (lf 1677893637) (lf 1677893637)) (lf 12550856883) (lf 132505178579145) (lf 69827243663455)) (node (lf 85835946946058649289785356) (lf 8254906427) (lf 1876069) (lf 3244321)) (node (lf 30239724216359) (lf 140200551866527) (lf 136904835915945) (lf 3260741))) (node (node (node (lf 92919001391241) (lf 3391859) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 1794255) (lf 2056439)) (node (node (lf 810733705035423876) (lf 131952670539816) (lf 810733705035423876) (lf 810733705035423876)) (lf 846777897163571348) (lf 778329) (lf 17249067201)) (node (lf 86441664369572614550798350) (lf 35738221912093) (lf 1892455) (lf 3522857)) (node (lf 127005338427527) (lf 1441187619047702560) (lf 62129722662957) (lf 3244363)))) (node (node (node (node (lf 2483101701) (lf 3539287) (lf 2483101701) (lf 2483101701)) (lf 6789194545579406164104) (lf 11953940561512800755716) (lf 13503584177088541540430)) (node (node (lf 9346855575561) (lf 3441023) (lf 9346855575561) (lf 9346855575561)) (lf 35737416572945) (lf 1695823) (lf 136905775325369)) (node (node (lf 828750302635262088) (lf 1572928) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614297269) (lf 12765696389844770185242) (lf 3547567)) (node (lf 88521357598865) (lf 1564735) (lf 62129454243941) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 126457663250566) (lf 1144046262788145326)) (node (node (lf 221203) (lf 136349643374616) (lf 221203) (lf 221203)) (lf 106114751733905) (lf 16040714383) (lf 17249034477)) (node (node (lf 120407060603027) (lf 126459138850916) (lf 120407060603027) (lf 120407060603027)) (lf 136901614182553) (lf 6375989279) (lf 3293463)) (node (lf 125905692598437) (lf 96114251522628260181950494) (lf 66528037642313) (lf 3244351))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 119310502109321) (lf 132507057856689)) (node (node (lf 3556941829) (lf 1294366) (lf 3556941829) (lf 3556941829)) (lf 33538661834789) (lf 941365585509941392) (lf 1720444884832075838)) (node (lf 8117414157133615939732) (lf 12819341499) (lf 59930162274341) (lf 3309861)) (node (lf 56628540203047) (lf 140200551768223) (lf 132506789388457) (lf 3211591))) (node (node (node (lf 7379454313395251101828) (lf 3375481) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745419407) (lf 6241787981) (lf 2056419)) (node (node (lf 450585) (lf 105565196386356) (lf 450585) (lf 450585)) (lf 1499191) (lf 729161) (lf 17249018097)) (node (lf 999903581619609742) (lf 106115557187765) (lf 56631493189671) (lf 3260715)) (node (lf 1035927981531652230) (lf 106115691421873) (lf 16175177957) (lf 3359055)))) (node (node (node (node (lf 4630683653) (lf 3195229) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 125358017388676) (lf 140203907735783)) (node (node (lf 18143082815497) (lf 1179664) (lf 18143082815497) (lf 18143082815497)) (lf 91882494649641645491191824) (lf 7449731143) (lf 1153058410315055288)) (node (node (lf 972878685320454280) (lf 139650862661696) (lf 972878685320454280) (lf 972878685320454280)) (lf 101717107875993) (lf 9224371956933029675162) (lf 3326217)) (node (lf 106113677861009) (lf 35738356211759) (lf 66528037642343) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3506533) (lf 11208302727) (lf 11208302727)) (lf 4094009357) (lf 40136939708425) (lf 62129856946225)) (node (node (lf 12013756563) (lf 100066027552796) (lf 12013756563) (lf 12013756563)) (lf 3691421747) (lf 62127843418185) (lf 17248919741)) (node (node (lf 33537051025429) (lf 139653412798566) (lf 33537051025429) (lf 33537051025429)) (lf 9150449853405299277976) (lf 140202699514015) (lf 3490073)) (node (lf 99517413499013) (lf 106115691372719) (lf 132506789404901) (lf 3375425))) (node (node (node (lf 79791760605869319544422404) (lf 3375473) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 7449485359) (lf 8560262142083443769480) (lf 8892402629997261095088)) (node (node (lf 99516339626131) (lf 139648580960286) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136125476) (lf 5973254165) (lf 9445881521099734106334)) (node (lf 2214846491) (lf 12550824091) (lf 13134568224772871192612) (lf 3227943)) (node (lf 10847144912193109417990) (lf 9371806279240076607646) (lf 136905372803273) (lf 3375433))) (node (node (node (lf 112710479126669) (lf 3473785) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 5167947789) (lf 17114800375)) (node (node (lf 450591) (lf 126455917625396) (lf 450591) (lf 450591)) (lf 1396149973036711974) (lf 5973286937) (lf 3162371)) (node (lf 35736342749201) (lf 12685107381) (lf 13208337187768711561254) (lf 3522861)) (node (lf 26940786663433) (lf 7121298999747529801888) (lf 132507057627309) (lf 3342673))))) (node (node (node (node (node (lf 141838207991812) (lf 3490133) (lf 141838207991812) (lf 141838207991812)) (lf 10920940892388331929608) (lf 1613893) (lf 1957999)) (node (node (lf 9961593105863934074886) (lf 3277179) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416622097) (lf 15906513101) (lf 16577781943)) (node (node (lf 1677893641) (lf 109963377180726) (lf 1677893641) (lf 1677893641)) (lf 1107989974287311026) (lf 16644776088) (lf 3260675)) (node (lf 10625612834976808796184) (lf 12953559213) (lf 9076870068535266394310) (lf 3162419))) (node (node (node (lf 13221601413) (lf 3211615) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 6912860231) (lf 132507191861423)) (node (node (lf 82209907429028706310520840) (lf 100065759117336) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132504104607919) (lf 14027448519) (lf 8523833403)) (node (node (lf 10404224882845128286226) (lf 136352864600136) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184565) (lf 14832853149) (lf 3293455)) (node (lf 55528894308389) (lf 69823216705591) (lf 57731273269289) (lf 3440955))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 99135754527527676485877768) (lf 13577312605488510795824)) (node (node (lf 3556941843) (lf 126454307012636) (lf 3556941843) (lf 3556941843)) (lf 12282405043) (lf 12396716465226540220432) (lf 137454792966332)) (node (lf 33537050976269) (lf 8254890043) (lf 194620404039779) (lf 3522847)) (node (lf 1026915284316102788) (lf 140200686117023) (lf 132506789404873) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 3506545) (lf 84122371432581) (lf 84122371432581)) (lf 7449600047) (lf 181425459019852) (lf 1007667)) (node (node (lf 702645114753925252) (lf 1376296) (lf 702645114753925252) (lf 702645114753925252)) (lf 103916265447589) (lf 186922882859028) (lf 9408965512754617893054)) (node (lf 2080595983) (lf 33539064504349) (lf 1044961022799544484) (lf 3408169)) (node (lf 127005875314855) (lf 35738221944865) (lf 9150666052579047833768) (lf 3539273)))) (node (node (node (node (lf 9798992004) (lf 3424599) (lf 9798992004) (lf 9798992004)) (lf 101716168335497) (lf 6778626117) (lf 69826572574767)) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (lf 62125695672361) (lf 15906611405) (lf 25233924184)) (node (node (lf 119307817394325) (lf 131953610063926) (lf 119307817394325) (lf 119307817394325)) (lf 106115288719541) (lf 6241869851) (lf 3350935)) (node (lf 88521357631641) (lf 12685058205) (lf 9076870068535266164902) (lf 3391797))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 127007486189767) (lf 140203773255855)) (node (node (lf 7674638256168252833928) (lf 125354526933016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 13893165199) (lf 2056411)) (node (node (lf 87421711769747) (lf 1966192) (lf 87421711769747) (lf 87421711769747)) (lf 106115288604825) (lf 8523604059) (lf 3211543)) (node (lf 10773348923201055662084) (lf 96111964126363120197550110) (lf 66527500738633) (lf 3277117))) (node (node (node (lf 40134925950981) (lf 3309933) (lf 40134925950981) (lf 40134925950981)) (lf 12684992653) (lf 110514274869385) (lf 132507192107217)) (node (node (lf 3556974613) (lf 98966650126366) (lf 3556974613) (lf 3556974613)) (lf 12282388627) (lf 114912724066449) (lf 69827243532351)) (node (lf 85837127663781805736280076) (lf 3959840795) (lf 59930162520133) (lf 3277089)) (node (lf 56628003282983) (lf 105015642808479) (lf 128108608430249) (lf 3293509))) (node (node (node (lf 110511187435657) (lf 3424627) (lf 110511187435657) (lf 110511187435657)) (lf 11879702671) (lf 14631420108) (lf 2023651)) (node (node (lf 204819) (lf 136350717116456) (lf 204819) (lf 204819)) (lf 828761849185206420) (lf 778311) (lf 141304358969585)) (node (lf 855771900802187406) (lf 33538661785629) (lf 61029942616135) (lf 3162411)) (node (lf 127005875298439) (lf 11806208975238779502624) (lf 1639371844329701452) (lf 3260747)))) (node (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 125907840344261) (lf 13503521126143398363182)) (node (node (lf 18143082831881) (lf 3473791) (lf 18143082831881) (lf 18143082831881)) (lf 62126769446953) (lf 5436465223) (lf 141303956185305)) (node (node (lf 972865490711117960) (lf 125357211287616) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115288719529) (lf 14967087323) (lf 3383707)) (node (lf 106113677910169) (lf 35738356244535) (lf 66527500755045) (lf 3522869))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (lf 4094009381) (lf 1646665) (lf 1144045712428351662)) (node (node (lf 417811) (lf 139648178307096) (lf 417811) (lf 417811)) (lf 132504104607913) (lf 8781650092566125265038) (lf 17249034461)) (node (node (lf 981886983818403986) (lf 131956697071716) (lf 981886983818403986) (lf 981886983818403986)) (lf 7084382990303170461848) (lf 8523603999) (lf 3408153)) (node (lf 99517145063557) (lf 106115691405495) (lf 66528037642281) (lf 3277119))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719399) (lf 7969930299079227113608) (lf 141303419117745)) (node (node (lf 83417800140907063963435012) (lf 125354929586206) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834773) (lf 1080978823360118928) (lf 1720444884831944766)) (node (lf 8117414157133615939724) (lf 12685107379) (lf 13134568226422340206660) (lf 3326245)) (node (lf 10846928735012546469894) (lf 7084410014100092207262) (lf 136904835899593) (lf 3227975))) (node (node (node (lf 9887797121270329483268) (lf 3408249) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 7315529805) (lf 2056371)) (node (node (lf 253971) (lf 109963242962996) (lf 253971) (lf 253971)) (lf 4228309043) (lf 991321) (lf 17249018049)) (node (lf 999903581552459918) (lf 106115557187741) (lf 61029808136231) (lf 3309867)) (node (lf 1384489) (lf 141300197744817) (lf 132507057823917) (lf 3178833)))) (node (node (node (node (lf 4630814725) (lf 3244381) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 1630279) (lf 132507192058063)) (node (node (lf 26940249612297) (lf 85772107743256) (lf 26940249612297) (lf 26940249612297)) (lf 106114751783081) (lf 5302181903) (lf 1121531562716496056)) (node (node (lf 7969822190145161560200) (lf 1638472) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297257) (lf 1810525) (lf 3178765)) (node (lf 1351717) (lf 69823350956087) (lf 62129454243913) (lf 3473719))) (node (node (node (lf 13355786375) (lf 3539301) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 44535120453641) (lf 62129722499121)) (node (node (lf 945853788618653843) (lf 105563585773596) (lf 945853788618653843) (lf 945853788618653843)) (lf 3959857203) (lf 44535388905489) (lf 15906611389)) (node (node (lf 51129237069845) (lf 139654083887216) (lf 51129237069845) (lf 51129237069845)) (lf 1531963) (lf 139652943790286) (lf 3522841)) (node (lf 125906229502117) (lf 106115691372703) (lf 136904835916005) (lf 3408193))) (node (node (node (lf 84122371432583) (lf 3408241) (lf 84122371432583) (lf 84122371432583)) (lf 4228243495) (lf 8560262142083443753096) (lf 9445818464107209818288)) (node (node (lf 86321931657349) (lf 98967321215016) (lf 86321931657349) (lf 86321931657349)) (lf 1387141674136125460) (lf 6241689621) (lf 9445881521099734106302)) (node (lf 2214846479) (lf 9224227824150620029082) (lf 13134568226422339960868) (lf 3260711)) (node (lf 100617059377319) (lf 1581121) (lf 136905372803241) (lf 3408201))) (node (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 7315628109) (lf 16712130791)) (node (node (lf 450567) (lf 131953475846196) (lf 450567) (lf 450567)) (lf 101717107957927) (lf 8120901657) (lf 3187075)) (node (lf 35736342732825) (lf 12685107357) (lf 13208364209916567142438) (lf 3457327)) (node (lf 26940786647049) (lf 9445602264933595545776) (lf 15906676941) (lf 3375445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2506486859d121d 0xc0e18186730615 0xbca185c2c7060d 0x8aa4a1c0e5036e) (w 0x11621ddc3bb078a 0x223441c49458b9e 0x2024a3c85f1073 0x2244405448d891a)) (q (w 0x1e624a5c7dd1293 0x73417e494d9122 0x1dcc0d782250756 0x1c0c37f87050ea6) (w 0x24a4a7c0070dfa 0x19e42c4409384fa 0x182436a49518ce6 0x255635686c092a7))) (q (q (w 0x223a4abc4f509c9 0x215c3af49599122 0x246c19a88e28ebf 0x23fc2fa88fa9237) (w 0x257637b891492b7 0x1b024afc32d0d42 0xc9447149618cda 0xf0c11549638652)) (q (w 0x15142bc43b98772 0x2596280891e8787 0x25a645689679262 0x25ae35686ed0d89) (w 0x1ffa4b6c5e30d41 0x138c405896f9122 0x19b4361497189e2 0x22343df49738d3a)))) (q (q (q (w 0x25de199891a92eb 0x246c4bb832f11dd 0x246e0cb88d491df 0x1b124bbc32f023a) (w 0xe0c4b549798d5a 0x1c5c435866a92f7 0x178c37486a090d7 0x25fe1ea822a92fb)) (q (w 0x19fc2e586e90d31 0x24b4499891f1262 0x1e4643d87909303 0x25de47389771229) (w 0x247c473897d1261 0x2194408497d9266 0xf4c1814983908e 0x1a141e98306930b))) (q (q (w 0x26264468800930f 0x22ac45785d71169 0x238c18e89049317 0xc6419788e0931b) (w 0xc5c454498d931a 0x26364c688a71146 0x4b24bac9750f1d 0x24124c7c51306a2)) (q (w 0xb824c8c91d130e 0x22d24c9c7110f1e 0x23bc45188a90662 0x200e43d8802916b) (w 0x258c45183231151 0x265635686c291df 0x1ef24cbc39f0dad 0x1ac41af49999122))))) (q (q (q (q (w 0x26762cb892a9337 0xb924cfc18f02dd 0x26861f487c10f22 0xbb24d1c1b30455) (w 0xaac11549a58ce6 0x23dc2808900934f 0x22fc19788b89353 0x99413082fc9357)) (q (w 0x26be0c78170935b 0xb824d8c79905f9 0x17a436349b3857a 0x26de448885c936b) (w 0x17d436449b99082 0x1c2e38587349377 0x237a39ac6770d85 0x258e4b188f5065e))) (q (q (w 0x1fc24dec88d10bd 0x89423387771052 0x2706312822a937f 0xbb24e1c6810d39) (w 0x127c27849c58596 0x27262f1869e938f 0xbca4e5c2b707fd 0x189432d49cd8366)) (q (w 0x27461c186c4939f 0x1de6112870f0ef1 0x274e3c7888d10ed 0x275e4d989d58d1e) (w 0xc0a4ecc685060d 0x27761df89db83ca 0x6cc4efc3bb07fd 0x19a42ad49e18706)))) (q (q (q (w 0x2796358822a93c7 0x1172398c8730e61 0x8aa22ec45b0906 0x22343c749e78486) (w 0x14a42fc86c893d3 0x201c416879493d7 0x139c4f7c2e113db 0x20124f9c2bd13e3)) (q (w 0x139c4fac83b10ca 0xe3c17649f78ab6 0x27ee0ef830293f3 0x223a1e5c3cb0455) (w 0x25d41f949999332 0x27fe33e869893fb 0x1a6a500c82d100d 0x1a6a501c67d0dd2))) (q (q (w 0x66c48a4a058656 0x28260c788d4940f 0x21e2505c5e90d91 0x283e3e08a0d90f6) (w 0x284e1f88a118d1a 0x139c50ac98910ed 0x13dc50cc68f142f 0x287644888409437)) (q (w 0x86a50fc6a50dad 0x1a141844a21855e 0x1dde3bb82249447 0x223a512c67d0d39) (w 0x7a410d49b7936e 0x4d428e4a278b9e 0xabc10e413589b2 0xaac0d9821c89b3)))))) (q (q (q (q (q (w 0x874126865a8a3b 0xb1c4fc4a298bc2 0x66c1c4840493f3 0xa5c4fe82e49457) (w 0xc5445349fd834e 0xcb44794a2d914a 0xbf2516ca2d0642 0x22343b34a2f873e)) (q (w 0xb74101878f1463 0x1e3e0d382970b5a 0x28ce3b4887b0f81 0x5bc25585190a7d) (w 0x67c101416f82ea 0x1c4c40984f08a33 0x21ec40747138f42 0x203e27888950f43))) (q (q (w 0x1b7251ac87b0fc1 0x21ec3ce4a378d5a 0x1b5c17e879d912a 0x28ee43987029473) (w 0x8aa51ec0070ee6 0x202c2784a3f871a 0x21ec3b4480b8e2e 0x28fe1be8a3e8ed3)) (q (w 0x119c0038a3b0fd9 0x290643987ec9477 0x1f7a521c2c705dd 0x158a522c801111a) (w 0x17fc2b24a478bfe 0x292e15e82fc9493 0xdfe1bf83910455 0xf62526c1a70ab5)))) (q (q (q (w 0xd660ba817106b2 0x13821ecc70f0e19 0x8aa386c7111002 0xbbc17683c90492) (w 0x204a387c2c70616 0x3744e24813905a 0x293e0d38202938b 0xb341154a518b5a)) (q (w 0x29561cf8a4a94a7 0x295e0d385b30ab5 0xfb252cc3b70801 0x11ba52dc2df12ea) (w 0x198432d84a70bfa 0x9ac10681f08bfb 0x2976359822a841b 0x1cfa3f2c82d0fc9))) (q (q (w 0xe141dc473f8e2a 0x297e0c984050806 0x22ea530c40b09c1 0x1c0c00348bb8192) (w 0x1c5c4d847038e0a 0x1c5e51888008e0b 0x11124d8c80109c9 0x4c40b94a318b66)) (q (w 0x28c602a8a3094c7 0x299647b840b11f5 0x299e485840b120d 0x29a60f58a53060d) (w 0x1db2535c2c705d5 0x1c543d1476d8e2a 0x8aa536c2fd0f47 0x1c543cb4a6f83c6))))) (q (q (q (q (w 0x104c20689208f2f 0x28f651e822494e3 0x159a539c1bf14d5 0x29de0cf8a75880e) (w 0xbf23b9c7730449 0x16cc49b4a798cd2 0x1fb63f6846694f7 0xdee1c5837b0455)) (q (w 0x110a1c5c86510c5 0x24e2431c40b0b56 0x1bd449f4a7d8dd2 0x20e43ef4a7f8dd2) (w 0x294614b8a509503 0x21a2541c8390ecd 0x1c563e2864b0e2a 0xbb2542c02905d9))) (q (q (w 0x33c1704a878492 0x1f8e43287e29513 0xb4245dc0cf1175 0x291427340bd817a) (w 0x2a2e15d82f085a3 0x2ba546c31514d5 0xc5418544d389a6 0x2a463008564951f)) (q (w 0x2a4e2b3840709cd 0x1a54ac6670dad 0x26c237ec6ff0dfa 0x21943b546ff8e22) (w 0x138239dc73b0e23 0x21ec39c476b880e 0x1ab436f47398f82 0x2a5e25c845e9363)))) (q (q (q (w 0x1b9a065c0cb0215 0x1f744314a99879a 0x20b441e855e9537 0x2a7e280869e953b) (w 0x1e64550c8910ec9 0x2a8e37a86608f33 0x452552c5010865 0x1acc54c4aa7808e)) (q (w 0xcd4039811e8d67 0xcb434f4a998a02 0x2b60ca80ac9553 0x1b942558aa50d31) (w 0xc8419a81f0954b 0x24cc55282730d36 0x3d44844aa58086 0x26c2556c8ad1557))) (q (q (w 0x161433f8aad0602 0xc062c1867f0d36 0x1a6a557c67f0d31 0xc044994ab1862a) (w 0x16142c1867f154a 0x160e3b682028603 0x24ca552c18f1531 0xc061808ab38dd2)) (q (w 0x2ad629b83a50dad 0x156255bc321060d 0x42a55cc2e10cd2 0x1542dc82070e76) (w 0x2af602a82069577 0x199436d4abf8b72 0x15841754ac18af2 0x19b43398ac38d86))))))) (q (q (q (q (q (q (w 0xeea562c6a10d3a 0xe0c36184010c02 0x90c1754ac78d5a 0x2b2612386c30cee) (w 0x26fa565c6090da5 0x1922091c1210246 0x21ec44a49b7936e 0x89c11483da959b)) (q (w 0x16fc2a4858c959f 0x29142244ad18cfe 0xb1c5428a8c948b 0x2b4e20584e6950b) (w 0xdde1bb83850455 0x234a1c2c4070ad1 0xbaa4c8c0f11322 0x2b5611482c9038e))) (q (q (w 0xc2256bc88d1085 0x12b431a4ad98086 0x2b76125815895b7 0x184e3088613137d) (w 0x16224a5c94b0889 0x21ec4304adf8a92 0x2b8e422864315c3 0x15ea572c85d0c91)) (q (w 0x251c3214ae395c6 0x10141de837695cf 0xddc52c4ae98806 0x2ba415982a70456) (w 0x2ba6332857894b3 0x155a575c43f0c91 0x17a43614aed93ea 0x2116566884495df)))) (q (q (q (w 0xee2447c96f111d 0x25be20084050566 0x2002423c865108d 0x2b5e2be8acd95ae) (w 0x233a420caa11081 0x2a744034aa1878e 0x20ee432883a900f 0x2a7633f85bf0d3d)) (q (w 0x1f82578c0e105e5 0x19dc17647e195c2 0x147c06086c515e7 0x157a57ac4e109ce) (w 0xbb40cf867715de 0xacc1154aef85e6 0x100420283b7077a 0x2be60f5830495ef))) (q (q (w 0xd7a57dc3b70455 0x181c2c34afd8262 0x1a2c50a84e495ff 0x16ec2d28922942b) (w 0x2c0e2fa86c29603 0x16324f3c26d13cd 0xb244f34b05807e 0x2c1e20282ed05e6)) (q (w 0xbaa584c52d02e9 0x13042244b0b8cf2 0x2c3e33c82ee961b 0x24da1ecc3d9000d) (w 0xf6a588c5b70b62 0xf441e543db86aa 0x2c4e13b83048797 0x1a1435683d10dbe))))) (q (q (q (q (w 0xc2c1398308962b 0x266436c4b17858e 0x2c6e30483ef1633 0x19b43588b170455) (w 0x19243f08446963b 0x15ea58fc4c10c12 0x1a1c1854b218a8a 0xc2c58b83da9647)) (q (w 0x190c4de880087b7 0x2a1c177480189ca 0x21e65708878937b 0x2c6a168c2d10889) (w 0xc0a543c537074a 0x1b64570c1cb072a 0x1f163e387c49637 0xf3c181827502e9))) (q (q (w 0x2c9e1e5830a964b 0x108c594c5450af9 0x2a1e0bd8a869657 0x2cb62f486a30d8d) (w 0xbb458b870f07b5 0x1a14593470f858e 0xf04342830a964f 0x23604684b6965f)) (q (w 0x12de1638b15147d 0x19ea58aca5d0dbd 0x211436c40bb8176 0xe1c1bc822a908b) (w 0x2bfe20f8afe9663 0x2cce59882711361 0x164259ac5490b0d 0x108c2784b378c0e)))) (q (q (q (w 0x1d1e3e387469673 0xfc2403c80709c1 0x297259dc68f141e 0x2cf637286e10c4a) (w 0x10542338a410f95 0x2cfe16389869483 0x1874359897f1679 0x19d42b446b38d06)) (q (w 0xf34370497f8d82 0x100252eca5d0456 0x1b92583c383160e 0x71a371c6e30cda) (w 0x24a372c0250496 0x9c2464093896a 0x12363408a8e804f 0x2ac205ec35d0179))) (q (q (w 0xc3c597435d8d02 0x2ac61898b3e951f 0x1472513c065144d 0xc54542451d8646) (w 0x2ade3408ab6950b 0x2b22595c5991655 0xabc5144ac9871a 0x29a63438a689453)) (q (w 0x271a4c8c0f51321 0xfec59949c78a66 0x2c7e2cf8b1e965f 0x1a384c709000d) (w 0x1c1c00347018e02 0x1c1e3b78224800f 0x8923b7c7710449 0x1dec12042258eea)))))) (q (q (q (q (q (w 0x9063be82408ee3 0x9a23bac77f04d1 0x1e2416242698f02 0x1df63c582c48ef7) (w 0xd4a162c7870589 0x1e9c1a9477f8f4a 0x1e063f4846686a7 0x119a3c3c7eb08cd)) (q (w 0x1fc423347898fde 0x119e3f984668f17 0x1452252c7f50949 0x206428a47a5902e) (w 0x1e9e41885468a2b 0x151a3f4c8350a8d 0x20bc2a347eb9066 0x1fbe436866a8a8f))) (q (q (w 0x19aa3f8c86f0cd5 0x221c355466b90e2 0x1fd644586aa8fe7 0x1dfa355c8890d55) (w 0x2244252477f9122 0x1e9644887a4894b 0x1fba3b8c88d0ee1 0x21943ba47ef911a)) (q (w 0x1fc643d87f08eeb 0x1d1239ec82d0e79 0x1f1c39547458f8e 0x9063e382408e57) (w 0x1d62134c7c704d1 0x220c3e947599106 0x1c1e44187068f8f 0x1e02162c8830589)))) (q (q (q (w 0x220c2a347819106 0x1eae44287aa8a8f 0x1c023e9c8851039 0x22143b74701910a) (w 0x1e1e44287868edf 0x1f2a3aec8730eb9 0x21cc3eb47cb90e6 0x1dee439877a8faf)) (q (w 0x1f323d3c8730f4d 0x215c00347cd90ae 0x89642b8224800f 0x1c9a3c4c8570f11) (w 0x20a43e747279052 0x1f6641487d88f9f 0x208a3fdc8290ff5 0x20a438448179052))) (q (q (w 0x1e2e414878a8e13 0x1d5a394c7bb0e51 0x1eec3b147578f76 0x1c763dd871c8ec7) (w 0x27723a8c7bb0ea1 0x29a418147bb862e 0xfd61fa8b2e9033 0x2b1a40ec32313c1)) (q (w 0x69c55c48238dda 0x20b650883f29053 0xb72417c1a70abd 0x2482418c1a713c6) (w 0x28f2419c5bb0b62 0x69441ac2c1057e 0x71a42bc2e505be 0x219617789bd0042))))) (q (q (q (q (w 0x20c64f488391061 0x21b60f386870b19 0x21be3048b1b1641 0x21c630282510d89) (w 0xbba439c9d305bd 0x276243dc1b90596 0x283c1f648838796 0x221e1d2868f110b)) (q (w 0x1a42444c36b1059 0x2214346488b942e 0xdac443468d874a 0x223630e865a910f) (w 0x9ec1eb48918b92 0xf5e3568a370dc2 0x23ea4e9c29b1425 0x24fa4eec8ff0b52))) (q (q (w 0x243a4f0c9390b52 0x24e24f1c90b0b52 0x2482507c9290b5e 0x24ea508c5a90b6a) (w 0x1b02509c5970b52 0x16bc47d487190e2 0x21e43254a1791ee 0x21e62da84c10d16)) (q (w 0x29a63c9883b0ab1 0x2cc41fa83c50805 0xa941588afa878b 0x100a1fac4050802) (w 0xf142004ab9877a 0x2b1e01482ea878b 0x8ac56acad50592 0x10142008ac904da)))) (q (q (q (w 0x1b940ac4afb960e 0x1db410446e585e6 0x123c12686049637 0x1b0c36282eb165f) (w 0x139a599c66d0ce6 0x91c4f24b3f9312 0x28f24f2c6c90d8a 0x1b825a0c1cf03a6)) (q (w 0xe0c57d4b438d5a 0xa412681c695f7 0x1b1433b82eb05da 0x72c1014b458d92) (w 0xb2456a82ec968f 0xac4152822a95ab 0x18240e8857a854b 0x19dc36342b18a8a))) (q (q (w 0x2d2e0e88b209693 0x17ca5a6c2fb040d 0x80a5a7c78b109e 0x282a5a8c55103ba) (w 0xf1c4684b538a3e 0xf0446e48d19222 0x1b12468c8d1077e 0x8943d74b558d62)) (q (w 0x71a5abc3730f5f 0xdb41f94b598486 0x2d7624786c496b7 0xbf2596cb2d0da5) (w 0x102c2244b5f8cce 0x1bb45a14b6180aa 0x2d962f4864096c7 0x2d9e2a286090af1)))))))) (q (q (q (q (q (q (q (w 0xc1a5b4c30f07f9 0xefc5b44b6b861e 0xea61d486d696d3 0x1d525b6c6090c81) (w 0x97436a4b6f8e12 0x97436c4b7184b2 0x1bb44ca4b7384b2 0xbc4163833a96eb)) (q (w 0x212c2f84b7785e6 0x2dee11a8b798f02 0x96412b8b5f16e1 0x2df61d382fc96bf) (w 0x2df25bfc2350be1 0xc3c1764b7d8586 0xf4c5a14b81858e 0x2a2e0cf8a8a9707))) (q (q (w 0x2e161a4877b0ee5 0x15f25c3c6690af9 0x95c5904b898072 0xe0c1784b8b84ba) (w 0x12c066810a971b 0x156441d887c971f 0x15e25c8c5450d22 0x2e025c9c49b0942)) (q (w 0xdc5c44b958706 0x2e5e23b8b7e9713 0x29aa5ccc39505f9 0x243a5cdc30f0706) (w 0x157a5cec9050df2 0x2dea5cfc47908fe 0x1a9c36b4b7b88fe 0x24625d1c39b1743)))) (q (q (q (w 0x24fa5d2c6eb0dda 0x2e965d2891d0df2 0x2e225d3c47f0aad 0xd940a64ba98a8a) (w 0x2eb62f486c09757 0x2daa5d7c055088d 0x15144354b6b858e 0x2ece2fd81c69763)) (q (w 0x8225dac01b0409 0x8225dbc1a90096 0x1b5a39dc10b0e76 0xe841f84bb9872a) (w 0x2ef635386d49777 0x2efe1c685fb1329 0x1dda4bcc6eb12f1 0x16225e0c2810516))) (q (q (w 0x2efa5e1c62103d6 0x28cc1034bc58dd6 0xf2c3704a3387e2 0x2f1e35686eb177e) (w 0x42a5e4c1cb0409 0x2c641f847398e72 0x2f2e35886c69633 0x2c525e6c841040d)) (q (w 0x1bcc15982a70776 0x2d2c24e857c962b 0x2f3e0e885450b36 0x16342c382770455) (w 0x1b142fd86750d62 0x1ac43614bd18d92 0x29ac54281c697a7 0x18842c741c7862a))))) (q (q (q (q (w 0x1ce639c83f097ab 0x8ac51f85fb0d85 0xf6c56781c697af 0x1e8c42443db891a) (w 0x1c163828764959f 0x29ea5ecc6e91329 0x7cc1844a7b8b72 0xacc153822a97b7)) (q (w 0xace5df83ba854f 0x2a5a5dfc15101cd 0x107422d4a97880e 0x744519445d88ba) (w 0x2f763b485189467 0x18ca563cac705d9 0x2d745ec4bdf84f6 0x18941ea86de96bb))) (q (q (w 0xc5425b81c697c3 0x2be61e78af897c7 0x2f8c361824d1519 0xc5437486ad096e) (w 0x19f4377869897c7 0x2b1c5d982ea97cb 0x2ece33686730d86 0x242a5f3c4a90c69)) (q (w 0x2eea5f4c8e90622 0x28042704287850e 0x75417e4bbb907a 0xa441f94beb873a) (w 0x262443b868e97db 0x104c06684e297df 0x161c180858897e3 0x402180c67d0d96)))) (q (q (q (w 0xbb25f9c0070e66 0x18cc36f4bf581c2 0x2fe627b8a1497ef 0x19ea5fdc6851361) (w 0x17d436044db89b6 0xf0434283c48cf7 0x2cc41538ab8878b 0x2c5257bcaf706f2)) (q (w 0x2c7a5fec6830c3a 0xf45824b1f8846 0x1bc63788a24807b 0x289647485a911d9) (w 0x2cc41ff865116e9 0xf12328c9b10c4a 0x1bb44d843c58dda 0x2bde37c8af6960b))) (q (q (w 0x1a72033c067023d 0x1bd434e411f8dee 0x17c0ca811c97ff 0x300630486d880bf) (w 0x300e47285a311d5 0x159a5d9cbb31665 0x1f2420a4c05961e 0x24c3734c078dfa)) (q (w 0x302624e842c8127 0x26fa605c6010d8d 0x1b5c24e860f0d4e 0x25244ac84f10db2) (w 0x24e33b8092981b 0x1a6a607c67f0d35 0x102c4034c118b8a 0x304e1e78ab6900f)))))) (q (q (q (q (q (w 0x1a6a60ac5490ac9 0x30663778c178ba2 0x306e2df85490ac5 0x305a589c27b1625) (w 0x28745954c178dea 0x19461598650983b 0x307e33f85bf0d35 0x308607780f307b1)) (q (w 0x271c2524c2388ce 0x12964a4860d0842 0x305a4c1c9830af1 0xdda4b0c5f512c2) (w 0xf1c20086e304e2 0x2d0a1bbca5f0326 0x102c4fb49c78cfa 0x30962a2859914bf))) (q (q (w 0x1922613c3b713cd 0x309c5354c298972 0x2bb657684e6984f 0x1562615c29b0c91) (w 0x1392616c5450b2a 0x27b416f4c2f8a16 0x30ce31286e29863 0x18a461ac42f0b0d)) (q (w 0x2440ba4c378d06 0x30e60dc82f28123 0x187436e4c3b8652 0x34c16f4c3d8d06) (w 0xcbc0cb8118987f 0x310e27b86909883 0x31160dc832305e5 0x180435683870d85)))) (q (q (q (w 0x31262ff86c6988f 0x2f824e4c3351391 0x1ffc2734c4b8d5a 0x313e0bc8158989b) (w 0xb7a628c32d05d9 0xbb2629c86b0f1a 0xf540ba4c55864e 0x654036811498af)) (q (w 0x271e37489c698b3 0x2aba62dc51f09d1 0x2f7c3704c5d8b7e 0x27225efc67d0dba) (w 0xcbc10d49c98a02 0x146c09b4c5f80c2 0xee41fe451b8d62 0x318e15e87ee98c3))) (q (q (w 0x47408b832501d5 0x319e356867a98cb 0x2f4a634c5b10d21 0x15242b34bd38bea) (w 0x30c661884e698d7 0x1a7a636c39f07d5 0xa5c3244c6f8b9a 0x31ce039886498e3)) (q (w 0x1a56339869505d9 0x2c0a63ac3270d35 0x198263bc6ad071e 0x1bac6254c798992) (w 0x31ee0cf856a9897 0x2fbe28f8bef09c1 0x1a7a63ecb0b0acd 0x72c1034c7f8642))))) (q (q (q (q (w 0x320e031811c9903 0x1b02642c4370a05 0x321e35685f50dd6 0x1a72644c1cb0af9) (w 0x147c5d64c8b8dd2 0x1bd434d4c8d8aae 0x32461e08302991f 0xc22649c8771885)) (q (w 0x5ec4434c9583ce 0x325e2e28c8e910f 0x140434085d718fd 0x162425684329933) (w 0x36c1774c9b8b1a 0x1cc08e4c9d8372 0x31ce639811a993f 0x1fee26387fb0ec1))) (q (q (w 0x328634283d30619 0x290a651c31105d9 0x28f2521c3110372 0xbf45f583970166) (w 0x329e1388634994b 0x32a60dc82c905d5 0x86a4d3c29f134d 0xc12655c1e30546)) (q (w 0x19fc54f4cad8d0e 0x32be3418586953f 0x2cac21181fb0889 0x11fc28584669963) (w 0x1874341858e9967 0x32de01681c4996b 0x32e62b285630492 0x17d44dd86c10cea)))) (q (q (q (w 0xe3c45f4cbb8dea 0x15f413181d6917f 0x15244364cbd8af2 0x236265808c997f) (w 0x132e1c486f90d91 0x2f2e115837f1795 0x330606380d507b1 0xf2451f8c0b0455)) (q (w 0x16d449d4c0b879e 0xf2c5fd4cc38b46 0x33161aa822a97f7 0x331e36286c104a2) (w 0x54617981510809 0x26f2664c83505bd 0x1bc2814ccb81c6 0x2fca666c1150232))) (q (q (w 0xb9415e82c1003e 0x32fa667c4df05be 0xe243614cbf8b86 0x3fc3844cd18cea) (w 0x12d43194cd38eee 0x125c2164cd584fa 0x33663c586aa99af 0x1fc63f888950dad)) (q (w 0x1ce205dc35b0175 0x2cea1adc051052a 0x85a39cc9d9072a 0x134422f49d984da) (w 0x2b7e0f58ade99b7 0x310a649c9891925 0x6fc5484cdd90ea 0x33860cb840099bf))))))) (q (q (q (q (q (q (w 0x338e30e86831361 0x15ea672c7b106e5 0x122c20d4845908a 0x33a61948c5899cf) (w 0x2f52675c6830dc1 0x65c6304bd583c6 0xc8c1ba8ca898c3 0x33b6030811486eb)) (q (w 0xc0263cc62318f1 0xc7c34f4cef8c3a 0x147c3b54cf18d02 0x282e1b08a0a8ed7) (w 0x33ce24882530c09 0x46408a80730a05 0x33de4fa8a6099eb 0x212263fc68118fd))) (q (q (w 0x264c3b34cf98f2e 0x33861978ce09327 0x2b7a67dc6a50fdd 0xb3457e4adf8d0e) (w 0x1bbe3778c1099fb 0x1392608c4071835 0x17146774cff93da 0x3406199811e99df)) (q (w 0x106a681c36116a5 0x18745fd4d05805a 0xc6452c4d078bf6 0x18fe31f8b9694b3) (w 0x338a5cbc6ed188d 0x19f46454c478dd6 0x1bbe34186ee9917 0x2c82594c5971651)))) (q (q (q (w 0x165c5d44ce38b2e 0x2be63438af89753 0x31da4b0c6f512c1 0x17246554c778dd6) (w 0x2a7e2e58a9e9957 0x2f5264ec3291939 0xc746764bd58b92 0xac62d082b09a13)) (q (w 0x2e425b3c59516cd 0x1ab45ae4b918b2e 0xa1e0be828696bb 0x2d8240ec6ed1039) (w 0x1a145e34b618b66 0xace37982b2978f 0x5421adc18306b5 0x14cc25241518702))) (q (q (w 0x19463798650894b 0x3b21edc31507b5 0x163a005c0e90016 0x3062074c58b0cde) (w 0xb2c64e40ed8cfa 0x163e2cd8b4a8b17 0x2d82379c6e916b9 0x174465d4b4b89fa)) (q (w 0x129625d84a496bb 0x11721edc68107b5 0x24d25b0c45b0056 0x3a60cc5a50b62) (w 0x69c4eb4c9d80ca 0x342e0d98b9a9977 0x2efe004800d177d 0x300a526c5451499))))) (q (q (q (q (w 0x33cc0ac4b019602 0x21cc3484c038d92 0x2cc5c48a3c90e7 0xb8416e82590682) (w 0x1db43cb8a4b0406 0x28f60e882bd0f46 0x28f4101823105b9 0x74415e876d0f2e)) (q (w 0x1c163828202947b 0x7442cd8b8b04ce 0x2cc3844cf38b1e 0xb842ad801d1712) (w 0xaf43b389e91072 0x34362cd81a70a8a 0x1e5c51e801305c1 0x18f45bf4a3d857a))) (q (q (w 0x20fc2ad855908f6 0x34341028203147a 0x166c3bb87071096 0xaf4679854503a2) (w 0x19aa679c58f034e 0x11ec5bc466b8d52 0x18f411a8cf30cd6 0x28f441f855b0ab2)) (q (w 0x814101858f179e 0x18f62a281d10b36 0xb82335c7e910d5 0x29142704a3d835a) (w 0x343627a840b148b 0x343e340831f0d35 0xd8427289ed05c9 0x344636086c30a3e)))) (q (q (q (w 0x2caa689c5df191d 0x32c42ad4d15959a 0x201450e87e31076 0x151427a8a610ffe) (w 0x122e24586c89963 0x345e2b284891a09 0x25862fa89610ac6 0x2e0a68cc5df1a1d)) (q (w 0x183c3bb4b838d0a 0xb0415f86d30e12 0x17b42aa82e10cce 0xd041a182fc9a37) (w 0x96453c857a9a3b 0x108c2bc4a7984ba 0x24b42c788e69a3f 0x151468f4d219212))) (q (q (w 0x1ab43768cea9a47 0x17ec1c686c899d7 0x182401b857e9a4b 0x1e2c1ec87eb084a) (w 0x349e50e84a508ce 0xd4a5fac32917e9 0x496354812502d2 0x3aa1a9c5b111e1)) (q (w 0x28ea004c00d0012 0x34a627880ef084e 0x34ae3c388270a71 0x5d40bb818f026d) (w 0x5de131861a826f 0x35e37e872d01ad 0x111a396c32919e9 0x34b621084f10932)))))) (q (q (q (q (q (w 0x19a697c22f0361 0x16bc492406781c6 0x24b2508ca11126e 0x1ba451b4d318a8a) (w 0x3e407f80d69a67 0xc5c1814d3581ea 0x98c3244d37877e 0x20e44144d3984ae)) (q (w 0x1a4444088770f2e 0x2d3a27fc4ff019e 0x34ee3208649046a 0x2fb2651c2c71945) (w 0x93c6624bed8306 0x26bc0a9815504f2 0x26dc36c415382e6 0x11ec2f689be84f3))) (q (q (w 0x1b4a4dbc55b0ab2 0x10b2662c6a50a5e 0x26fa69ec3d90fb6 0x150269fc52f0a66) (w 0x79410d4d418a2e 0x176449a4d4380c2 0x19fc4864d458b9a 0x34626a3ccf10d3e)) (q (w 0x1d840ec4d498dea 0x1d840eb4d4b8e12 0x35360598b890e12 0x2a7a6a7c08702d9) (w 0x170c2c44d518642 0x8726a9c54903ce 0x17c26aac5e300e6 0x1514526855908f6)))) (q (q (q (w 0x77c1154d57834e 0x19dc35883091ab3 0x16544224d5b8cda 0x1c626aec5450c12) (w 0x2dbc0d74d5f8dfa 0x1a6c33e891096df 0x14cc36c4d619a1e 0x13942868cd89ac7)) (q (w 0x297a66cc9890fde 0x19fc49e4a5f8a8a 0x133432c4d658cfa 0x149c2374d678bf2) (w 0x2f026b5c5291ad3 0x35b61f683f3072e 0x122a6b7c51708dd 0x1abc295448b8912))) (q (q (w 0x85a6b8c6c30d92 0x13c2010c21b0042 0x173c2c444fb89f6 0x5626b9c6790ce6) (w 0x3a2128c25304a2 0x6c5b74d7594de 0x13ea5b7c2dd05be 0x1fa227dc5330842)) (q (w 0x35de21184251982 0x3cc00a822f1991 0x29aa6bcc10b05ca 0x2cc06b4d7b8622) (w 0x97612e86169afb 0xc1c529c1df14a5 0x35fe18f86810606 0x220e1818a531105))))) (q (q (q (q (w 0x30fa529c3cb0dcd 0x102451d4c3f86d6 0x32563438c949b03 0x354a6c1c68117fd) (w 0xfc2194d858d0e 0x361e2de8588807f 0x10b2553caa70411 0x22023ebc7ed0fae)) (q (w 0x292a2c1cc690b06 0x3fc51d4d8983a2 0x36360678a149b17 0x33ca6c7c1d1040d) (w 0x362416e83a7047e 0x28744a689e9057a 0x1d9c41c85590eca 0x33ce2cd8545034e))) (q (q (w 0x1a1c1864d918406 0x2afe0e58abe9b27 0x158a6cac19f0ac9 0x4526cbc565196e) (w 0x1a0c5824d9981be 0x366e20f84f0960b 0x1fb26ceccaf0a5a 0x1c0c06b85210a46)) (q (w 0x256454a82fc9b3f 0x368644088750f46 0x1b1a6d1c31d0605 0x13bc594476b8ed6) (w 0x8dc11f85589b4b 0x25d64ba83ea9b4f 0x166c0e881a71b21 0x7445c38a2e9b23)))) (q (q (q (w 0x21d450e88810f46 0x2e1e6af8058945f 0x357e431863b1a45 0xbaa6d4c17907e1) (w 0x2d041014dab8ce6 0x28bc2778da09b5b 0x216a517c1d1073e 0xe6c1f54daf8ef2)) (q (w 0x36ce2d38cb09b63 0x293c420c8411641 0x36de0e58a549b6b 0x2cfa6dcc19f05c9) (w 0x110a27ec4fd019e 0x26fa540c5571502 0xac26ddc5ed0bd6 0x203c5654dbd943a))) (q (q (w 0x28ca6e0c4231b7f 0x26641f54a33873e 0x370e5a0857c9333 0x37160d1828b0411) (w 0x6a60d484130ab5 0x371e0e9842b1651 0x156a6e4c53308cd 0xe6c5de4dcb8036)) (q (w 0x373e24b84f09b9b 0xc2a6e8c29707d5 0x101c50d430b8622 0x3cc00b83d89ba7) (w 0x192a6eac10b01de 0x2fb402d4dd788ea 0xe8c1cd877680b7 0x3766304857e97db))))))))) (q (q (q (q (q (q (q (q (w 0x2ba63048ae912a5 0x2fb26edc1a11681 0x14c1f582090342 0x12742334ddd852a) (w 0x3786070872c9bbf 0x20c26f1c503022d 0x19942bd4de58816 0x37a63048acb1bcf)) (q (w 0x36626f1c0471bc5 0x140c08e4d9980d2 0x1a4e44286929bd7 0x221620384b908ad) (w 0x37b61ca81cb1495 0x10b46f7c49d0c91 0x3cc38087d519ae 0x14926f8c4f101de))) (q (q (w 0x37d63c08df39036 0x81a6fbc1a30eed 0xd621680350076 0x1f5401dc5210f0d) (w 0x13c46f88035113e 0x37e424b8dee9bf3 0x12643244df989e2 0x30bc6118dfb8942)) (q (w 0x20b41b68bec9bfb 0x13c401c8d7c9bff 0x310c43a894909ee 0x11e46fe8df09c03) (w 0x2d426f8c4e509ce 0x1a94662886b0c1e 0x1c043c38763016e 0x256401a87d50fb6)))) (q (q (q (w 0x373c6f74b518072 0x2d464a484f116a2 0x1f6c01a8cd71bdd 0x13dc278803907b2) (w 0x21d44a488810eda 0x37be621887d0716 0x2cec6fec14107d5 0x381623285249c07)) (q (w 0x3e46f74035806a 0xd0411b87769c0f 0x81c104870904be 0x41c0798b3b105a) (w 0x301c2704e09820a 0x1db427b8e089c17 0x30c0668e0d9102 0x1382707cc43052e))) (q (q (w 0x1f4423384150a16 0xd241a183ea9c23 0x383462143498efa 0x3392706c0c3019a) (w 0x20b438483411b4e 0x28740828ba91676 0xd3c3d24ce58a8a 0x103c5d384e08f4b)) (q (w 0x384e5e38932974f 0x2c84594849d0c31 0x216c5bf8b9103f2 0x2e8a594cb8b10a2) (w 0x18443bb84670a5e 0x2dfc5c881f91642 0x308438488511652 0x2dfe6e382810516))))) (q (q (q (q (w 0x2e2e4998ca111a9 0x149470ac50d10d5 0x308438488250692 0xb4c44087c501de) (w 0x139c20984e508f2 0x151427b88771312 0x310c43a8a1d1b8e 0x2e4e5c98d289c2f)) (q (w 0x385c2908c2108ce 0x28744a485451b8e 0x104c272847910ea 0x310c43b898909ce) (w 0x3bc5bf4e1789ee 0x11e443a8959143a 0x2624273841309ca 0x386627b8c4310ee))) (q (q (w 0x25243818b930fd9 0x385c4964b93943a 0xa5c70c892c9c2f 0x20942924e179c2e) (w 0x25242788c21185e 0x1394273847910ea 0x116a70cc8771312 0x1a0c51b4e1b8a0e)) (q (w 0x336c44e4e1d8c3a 0x5fc08580510a0e 0x1a2470d841f1c32 0x101c440873f0206) (w 0x310c43b898909ce 0x386266dc5c709ee 0x5fc3ed8825006a 0x336c023810b1842)))) (q (q (q (w 0x11e4440876d0e7e 0x262427b84e509ce 0x102c2b68c4310ee 0x21dc4c484e70826) (w 0x24ba01ac4f71886 0x252443e838b1be2 0x310c43b898910ea 0x104c205803509ee)) (q (w 0x310c43b898909ce 0x242201ac56d09ee 0x11942164cdb9c26 0x1f6c4128df18a4a) (w 0x42c0798c2102fe 0x40c20f8e1b008e 0x1a4c1a5814c9c27 0x1c7c03b877706ca))) (q (q (w 0x3cc0bf87090dfa 0x1a247098e1901de 0x101c44087450e7e 0x104c20584e508f2) (w 0x310c43b898909ce 0xa2c14a856d09ee 0x38621a5c5c70502 0x5fc3ed88251be2)) (q (w 0x1cfc08580f31842 0x139427384791102 0x24ba6f8c8771312 0x385c01a82970696) (w 0x139c205891e806b 0x310c27b88771312 0x2dfa01ac8e7006a 0x15145d38e0d052e)))))) (q (q (q (q (q (w 0x21dc41c898909ee 0x310c43a8959143a 0xd2e01a80c3019a 0x88c12f837307d1) (w 0x41c6e2820703ba 0x1c043d6875b020a 0x33406180c90e06 0x22043b687c501e6)) (q (w 0x311a5bfc2d31886 0x2354499892d07a6 0x3c43b98ba31212 0x3836621887512b2) (w 0x14cc70bc25d1779 0x387e3b98e1b97da 0x216c706852d19b6 0x25641ec87030e12))) (q (q (w 0x30c0668c4310ea 0x336e140828b0c72 0x215642a8e170ee5 0x2dfe5bf80f319b5) (w 0x13dc7048297125d 0x33462188810eda 0xd41a58b7f0186 0x103c270403591ce)) (q (w 0x2dfe07c8a3a8697 0x2d6201ac0f50069 0x2e545cd8b6901ca 0x242446a8915071e) (w 0x153408581791186 0xe3c0c88b6881cb 0x235444e8915054a 0x39402888c31212)))) (q (q (q (w 0x1484435877d067e 0xd416984e50a1a 0x3c407788810e7e 0x21dc4c4854510ea) (w 0x22fa072c4f71886 0x2a2c435433f8706 0x21d426f850d0ab6 0x22fe06088771072)) (q (w 0x1e9633387a50ef9 0xb1c0cf8bc91941 0x24144698b77123a 0x2f265ca89089517) (w 0x1e9443586a51516 0xb4c344833f117e 0x310c43a88810eda 0x39406481070182))) (q (q (w 0x6a45d387091726 0xd408184f70a8a 0x21dc41c898910ea 0x3c407980ef1886) (w 0x24443438b6a81cb 0xe0c468896b127a 0xefc5b547a5922a 0x24b448488d50d0e)) (q (w 0x3940788035122a 0x82412b81dc81cb 0xa407348bf840a 0x2e4a545cb951736) (w 0x371c0728c2f01de 0x2e9c0d48875143a 0x21dc4c488390a8a 0x24225b5c4f71886))))) (q (q (q (q (w 0x2e4e19f89151702 0xd45b580c10192 0x206c24d878096d7 0x11e461785251c32) (w 0x21dc4c484e509ce 0x14cc29a87a49943 0x147c6178c230f4b 0x139c20984e508f2)) (q (w 0x13dc62188771312 0x1d6c08388be99b7 0x22043b680f30e02 0x2dda706c0c3019a) (w 0x3040818689067e 0x336c706819f0192 0x310c0728b6b006a 0x2dac66d80c11792))) (q (q (w 0x239c07a803501ca 0x3961e38cea806b 0xcfe0d882210ef9 0x1d5428688bf10d6) (w 0x1542108c230eb6 0x301c38087090fd2 0x3cc07780f51842 0x2dae23c894909e2)) (q (w 0x2e2a5bbc1cb0b19 0x31dc4884b8b858e 0x336e48588bd121e 0xf9436c8b8b9716) (w 0x5fc0e58577052e 0x7c5c782050412 0x33ae2118c07002e 0x10b4232817f0a49)))) (q (q (q (w 0x1d6c3b087d30fb2 0x5c00f8b8f117e 0xb4c6758b6b081a 0x3d44a484f112b2) (w 0x11e407880f301de 0x1cfc27284e7122a 0x21dc4c488810eda 0x33ae621887509ee)) (q (w 0x6c4103821f03b9 0x3822706c8bf1a5e 0x3cc3848ba31782 0xed41f44e1781de) (w 0x6c4110821f046e 0x72c5c543b59a5e 0x383c70b83b5040a 0x1c243d98755122a))) (q (q (w 0x33408281070e02 0xd41698ceb0192 0x2564440876d0f8a 0x3c407980ef01ea) (w 0x33ae621887509ee 0x2da61c18b6911a9 0x5e413f8e0f9212 0x5c00f8b8f0412)) (q (w 0x1cfc2118c071c2f 0x3bc07a88810eda 0x252427880f101e6 0x1394273847910ea) (w 0x310c43b898909ee 0x386470b8b6a9c33 0x22043b6873f05a6 0x139c43a80f101ea))))))) (q (q (q (q (q (q (w 0x21dc4c484f709ca 0x108c6034e179886 0x13c407980ef16d6 0x22fa5b5c4791292) (w 0x3045e44e198ec6 0xd407a8ceb1c2e 0x2ebc24c846699d7 0x13bc0778c21180e)) (q (w 0x2e2c29987809c2f 0x149440d8915052e 0x2ef42b9886a9717 0x72c5c54e218686) (w 0x2e2c0bf89149717 0x82410280f101ea 0x2e3c00b876d003e 0x30bc07984791c2e))) (q (q (w 0xd443f87e509ce 0x13dc27288810e7e 0x33ac62188771312 0x8240bc827f1c1e) (w 0x385c00b801f171e 0x1db401a80f501e2 0x33ac617887f0fca 0x11e4440873f01e6)) (q (w 0x262427b84e509ce 0x14925c5cc4310ee 0x30c37e881b0192 0x383e28580f3019a) (w 0xe6c3538e2107d9 0x38246978bc1040a 0x1184704c539122a 0x1f1427b850b1c1e)))) (q (q (q (w 0x4140788ceb12b2 0x1d547068875104e 0x30c380875b0e12 0x3cc5c580cd020e) (w 0x310c440876d01ea 0x131a707c2d3006a 0xed41048295052e 0x11942978baf122a)) (q (w 0x13bc0788e17180e 0x1c243aa87f90f66 0xb4c07a80f30e02 0x3c44ac8e08876b) (w 0x1d547068827020a 0x41c380875b0e12 0x118c16980f501e6 0x383c27083b508c2))) (q (q (w 0x1f1443a803509ee 0x21dc4c488810eda 0x33ac621887f0fca 0x41c08280c3019a) (w 0x64c46a40359716 0xf7c07a8b92820b 0x2e2c06480c1006a 0x1d6c3aa8e0c806b)) (q (w 0x812083c7010e12 0x1d540e88d8f1a5e 0x24420c9c7091a7a 0x34bc10343b592f6) (w 0x102423347b3840a 0x2e4e5ca890a9717 0x301a01ac03511cd 0x42a5d7c017087a))))) (q (q (q (q (w 0x369c1b84ceb802e 0x23d40d382e5057e 0x33142bb8a4e9c13 0x383e5d18bc10efa) (w 0x69c17283691aad 0x233c4c389029aaf 0x388e5a08a509c43 0xb9415f8d5706d2)) (q (w 0x38844794d57834e 0xaec7048e0f1aae 0x143469e854510d6 0x1ec44ac852508ca) (w 0x1db42058d578e12 0x3cc07a88390f2e 0x1394273847901e2 0x214441288771312))) (q (q (w 0x21d44a484f11842 0x13dc621888101de 0x1a1449e4e098272 0xfaa707c3090d0e) (w 0x24545e08abd04be 0x21ac15f82d50eee 0x20943e285250a1a 0x1c243f581391842)) (q (w 0x301c21188bf0342 0x3bc5d787010eb6 0x11e44a484f101e6 0x139c2728b6b01ea) (w 0x22043b688771312 0x382427b8c4310ea 0x37fe6ff8b3a957b 0xb92704cba31782)))) (q (q (q (w 0x23e40d38e2186d6 0x1e5c3b68d57122a 0x11e407880f51072 0x214441280f309ca) (w 0x21d44a484f11842 0x139c205888101de 0x13dc62188771312 0x38962908c229aaf)) (q (w 0x301c46184f10842 0x3cc0778abd1aae 0x139c23c88751292 0x21dc4c484f709ca) (w 0x1ebc1b84abd9886 0xb9415f87af8462 0x1b626abc8f51512 0xb9447c4e278aee))) (q (q (w 0x5141724e2987ce 0x38a447a8d571c57 0x262427288810f2e 0x95c27b8c4310ee) (w 0x7c5c782050412 0x13dc2738abd002e 0x2624440876d0e7e 0x23e255ecc4310ee)) (q (w 0xcf455e8d57819e 0x2af63448103006a 0x14841428d291bf1 0x17c41b887770272) (w 0x2a24172823f057e 0x102c47c84ff034e 0x22043cb876d0206 0x21441ef887d0716)))))) (q (q (q (q (q (w 0x3bc38487b11842 0x11e407988751292 0x262427b84e509ce 0x29a6fccc4310ee) (w 0x1ddc141820704c2 0x624286886b057e 0x684712852500f2 0x10e421087eb117e)) (q (w 0x2ebc603810b0846 0x1db439f8df916d6 0x3c407a88810e56 0x3084412870907be) (w 0x1c7c380875b0e96 0x252427880ef0dfa 0x139c23c80f310ea 0x21dc4c484f709ca))) (q (q (w 0x1eba0c4cd571886 0x2a2417282bf028a 0x22fa3d7c3df11f2 0x109c4df4b6b8aee) (w 0x82412b87ae9bf3 0x1394273801f040a 0x624066804b171e 0x1db439f84f7157a)) (q (w 0x21dc4c488810f2e 0x385a0c4c0351886 0x139c23c8c2f01e6 0xa146fd47af89ca) (w 0x1ddc42884670be2 0xafc6d38c210e12 0x153c54482e50582 0x1e5c47c84ff034e)))) (q (q (q (w 0x3cc43e838b1072 0x13942738479185e 0x262443f87e50f5e 0x13dc621888110ee) (w 0x1df227fc189006a 0x355c27f47af8e12 0xd447c44ff806a 0x1d6c2bc88be806b)) (q (w 0x95c4df876f0942 0xafc11882050412 0xd454482e50cd2 0x11e400f84ef0412) (w 0x13942738c2f01ea 0x13fc00080cd0096 0x1e5c3b684f70312 0x287443b89891102))) (q (q (w 0x2daa01acc4310ea 0x8142338d3b0ec6 0xda40d582e48097 0x1b642868dde8313) (w 0x13fe3848bed0dae 0x33c20981891842 0x2af607980ef08f2 0xdc25b5c03511cd)) (q (w 0x2d4430b4ddf843e 0x10b43ec88591782 0x2fcc05b886b0a8a 0x33144cb8ab50746) (w 0xe44ac8ba30dae 0x2454232894909e2 0x21d45b584f70a1a 0x21f41c588810eda))))) (q (q (q (q (w 0x102c20984791886 0xfac6e28bec96a3 0x38240c0814500b2 0x119c3c5871d1782) (w 0x37ce3c08df31746 0x242449683131645 0x109c6b18395073e 0x2dac48a8df3093a)) (q (w 0x2564440876d0f8a 0x2524278803908f2 0x104c27b8c4310ea 0x2d4445688f90816) (w 0x262427384e516d6 0x2d4627b8c4310ee 0xf641a482971651 0x151443580b70e12))) (q (q (w 0xdcc1f54349943a 0x88c10f825f06e7 0x16414a820303ba 0x1d8c38e8551117e) (w 0x1f543ed886b0f56 0xd2469e842d016e 0x11e44a484f10072 0x80c0d183728693)) (q (w 0x21ac17b82c31782 0x34f43d8854503a2 0x24541a480f90e12 0x14844a484f10072) (w 0x2dac27b84650a1a 0x22043b687c510ea 0xd2620584131886 0x23521b9cb6b1159)))) (q (q (q (w 0x242449987ab9562 0xf6407c80f70f63 0xe4272847908ce 0x21dc4c484e70826) (w 0x2c9a3eac4f71886 0x36c0074ab18626 0x26f46f9c1ef1653 0xb1c5588e0f1996)) (q (w 0x2ac649689330626 0x1bac4bc8be1147d 0x3f446a8c71125e 0x1ab43418ab11212) (w 0x109c48a8933125a 0xe2c3ea8497093a 0x21d44a484f110fa 0x139c5a883490a3e))) (q (q (w 0x310c43b898909ca 0xd2647c837309ee 0x15b443786091a41 0xc245638df28fab) (w 0xc941638b810d0e 0x11941d38c0c9563 0x34f45b9828f0eee 0x242407c8e070e12)) (q (w 0x24bc3ea892d1562 0x25ec5a289330df2 0x256450e83250706 0x21d44a484f10072) (w 0x104c2a684f71886 0x2dac45688f90816 0x3841c086e48fab 0xf7c19288c3140e)))))))) (q (q (q (q (q (q (q (w 0x147c3ea83488703 0x262427384e508f2 0xd2627b8c4310ee 0x3314216857110d5) (w 0x1f564ac84650a1a 0x3824706818100b1 0x1f545208525084e 0x1f1c3ab871d103e)) (q (w 0x1f443e787cb0eb2 0x301c20a80b70f92 0x13c401c847912b2 0x1d74706471d9292) (w 0x1d663c087ed0ea6 0x1d8c1ec80f91c19 0x10f421184670eae 0xc4c4fc47c78842))) (q (q (w 0xbe43d94b5181c2 0x1d8c7064b8190d6 0x151e2a387e90ea6 0x2dc21e842310d6) (w 0x2ad44cb8bf30e3a 0x2524278803912b2 0x301c07c871c981b 0x2524278803908f2)) (q (w 0x11e4606850d0f8e 0x24544a484f10072 0x310c43a88810eda 0x1f546fc471d89ee) (w 0x1d6c3b9877b03ba 0x302436c477b8ede 0x1f643bd839f145e 0x24545d1828b1782)))) (q (q (q (w 0x7c104820504ae 0x1c74001840d002e 0x11e44ac88810eda 0x21d44a484f10072) (w 0x242238ec4f71886 0x1ec447c477b8f56 0x11e460380f901ee 0x14343ac47ab8072)) (q (w 0x41c05b854710d6 0x1d6617c886a8a8f 0x1fa43aa850d1701 0xf6438484670f63) (w 0x10f4211854701f2 0xe423c87ab0842 0x1eae1898a228a8f 0x21ac15d893319b6))) (q (q (w 0x5b23e3c50d0a42 0x21c0bd81230732 0x1cc439485250202 0x1fb423389bf1036) (w 0x38643f447298f02 0x5b2398c2050aea 0x4040bd83990242 0x1f4c3b7870b0a4a)) (q (w 0x109c45f875b0ec2 0x1cc43e38729093e 0x8140e582570072 0x82414b828b052a) (w 0x21ac3ec87ea8243 0x1ca6232850d085a 0x24b449785c11969 0x744495891f1266))))) (q (q (q (q (w 0x245414b88f90242 0x7c10482050396 0x151c001840d002e 0x11e444087470eda) (w 0x21d44a484f1083e 0x48638e84f71886 0x8122a3c1b10405 0x108c0e88c07003e)) (q (w 0x108451d45c1975e 0x484273471d881a 0x310c43b898909ca 0x2dac1a488ad09ee) (w 0x1d5c2ba87b28243 0x2dc28687d110d6 0x11e46038a41082a 0x1be44dd476f8072))) (q (q (w 0x1f1e495892f0706 0x12c3e9c2990989 0x1f1c47c404b8412 0x33143c087f70096) (w 0x1dbc00f82050aee 0xe2c4ac88810eda 0xe423c851f10fa 0x252427884270846)) (q (w 0x12e27b8c4310ea 0x143443585711989 0x5c5d78a41016e 0x256421184270096) (w 0x2524278803908f2 0x12e27b8c4310ea 0xe0c4848ab11259 0x358a025c04b11f2)))) (q (q (q (w 0xbe439487d7093a 0x301c00f820505f6 0x3e42e08baf12b2 0x1ec23b7c4790072) (w 0x103438e83d90e12 0xe407c85c1175e 0x1db4025876f08f2 0x21d44a484f11102)) (q (w 0x24ca025c4f71886 0x32421dac3b5151e 0xed448188f30632 0x23e44bd8932876b) (w 0x48428f804b0b83 0x13942738b6b115a 0x13dc62188771312 0xf6427f404b8692))) (q (q (w 0x109c0e789be8243 0x1dcc0d185828693 0x232c5a8891089ff 0x19940fc85588edf) (w 0xf9c161877f05fa 0x21aa3d8cbc107ca 0x1ddc1f587c7868e 0x73417d82f90aa2)) (q (w 0x17c43d882070412 0x12745b247b19b8a 0x2b8460047f7892e 0x2ee41834a239bd2) (w 0x8aa558c66d0d46 0xc1c5b2c3b7077a 0x14842918a3a9703 0x4c5da4bb981a2)))))) (q (q (q (q (q (w 0x4c00d8208976b 0xa2c6d7825c9813 0x2ee47008c09052e 0x1b646d0849d04c6) (w 0x1db40598a2f073e 0x252427880391102 0x21d44ac8ba309ee 0xe94713425d9886)) (q (w 0x1c2c3ae8101117e 0xa041458bc10ee6 0x4c00d8c09040a 0x1a32606c0390166) (w 0x35f45f981430296 0x24545d1825d181a 0x1db402580b316d6 0x13c401c89591102))) (q (q (w 0x13dc62188751292 0x242416387aa84bb 0x8140e588ad0ede 0x1db470080130036) (w 0x162346cc431102 0x7745e082070152 0x109c0b683a10732 0x2ee424b849f0842)) (q (w 0x1c04384871b0eb6 0x50c0a4813f17e6 0x1db4059868d01a2 0xe4440872b0e8e) (w 0x310c43a894909e2 0x25e4497468d89ee 0x303649988c3071e 0x3032648c5c71969)))) (q (q (q (w 0x147c7008c09052e 0x336e62188810eda 0x1dcc0d184270fd1 0x1aac101886b1772) (w 0xe5c1ce82f705f6 0x14840a5814307d2 0x344384870307b2 0x24b20d1c0390166)) (q (w 0x50c6b646ab8d06 0x2cc06887090296 0x13dc4a484f10072 0x310c43a88810f8a) (w 0x97448a868d19b6 0x22da12ec04b16d6 0x2cdc496476f8ede 0xbb433986790db2))) (q (q (w 0xbec0e888ad064a 0x107c1c18b951212 0x8140e584f709e2 0x2dac70080130036) (w 0xb4c12e804b0182 0x25244ac88810eda 0x190259bcc4310ea 0x2ee266dc497093a)) (q (w 0x1be4363892f0fee 0xc941768af50cee 0x147c0608383115a 0x13dc4a484f109be) (w 0xe2c2788039166e 0x21f405989891292 0x310c12e887710ea 0xb4c0258b6b09ee))))) (q (q (q (q (w 0x24540bd8e088fef 0xe4384895917e6 0x380a59bc94909e2 0x24545d1839f1782) (w 0x35f40598709166e 0x21dc4c484e1003a 0x252427880390fee 0x22043e2887512b2)) (q (w 0x2dac169804b1886 0xa0c3b947f789ee 0x140c031800e8507 0x318408c8115037a) (w 0xb2c17988d5032e 0x6f61c1832505da 0x9ac0e885911259 0xa9415c820304e2))) (q (q (w 0x6f413f82a70486 0x67c33986790592 0xdcc19282f305da 0x1a241c18bc901fa) (w 0x1db4169804b0182 0x2524278841f1102 0x1fdc27b8c4310ea 0x6841b482e4854b)) (q (w 0x8241f08a948573 0x5c00f82e105ca 0x80c13187728b23 0xfac36c82db06d2) (w 0x1c245f98bc1074a 0x1fde06a80c70e06 0xae423c85910241 0xda4636459189ce)))) (q (q (q (w 0x1c0c38487731782 0xa9615288f8966f 0x34860d0823105c9 0x1dca1d4c6a70751) (w 0x119a5b9cd2116e6 0x1b6436b849d0d4a 0x19a46d38bae9b5f 0x68417082e50412)) (q (w 0x2dcc6d783ad0ee6 0x331452043ad8752 0x2dce21184270c12 0xa041f087791b5d) (w 0x1a9424e8df49bd3 0x81a6fcc6d70db2 0x105421e842303ba 0x2fb43b987cf0eba))) (q (q (w 0x37a66f48df90746 0x253c38e83a7143d 0x26cc0d381a1180e 0x1e5c3d182bd01f2) (w 0x13c401c89591102 0x139c23c88751292 0x21dc4c484f709ca 0x69c6f44a1f9886)) (q (w 0xb0417082df187e 0x24545d182b90b22 0x22043cb876d143e 0x25644a484f10072) (w 0x1394273847910ea 0x310c43b898909ee 0xc2c889149bd3 0x1e5c3b684e51bd2))))))) (q (q (q (q (q (q (w 0xe443b89891102 0x256427b894909e2 0xdc22c8cc4310ea 0x20e42af8831047e) (w 0x1fde5d187f68abf 0x1c746bb86a510d5 0x37a6063840b0812 0x2e8c52a81cd166d)) (q (w 0x22043d187c5122a 0x13dc4a484f10072 0x354621887512b2 0x245259bc2a5018e) (w 0xa942c88b370fee 0x22043b687c516d6 0x2524278803912b2 0x164627b8c4310ea))) (q (q (w 0x41e00e840b020d 0x20a4172823f0be1 0x69450f47f7834e 0x1db41d64a1f9366) (w 0x256441c88810f2e 0x262427284e708f2 0xe41ec870310ee 0x310c43a894909e2)) (q (w 0x13c401c8bf309ee 0x13dc62188751292 0x20bc6818830875b 0x108c45f4b3789c2) (w 0x2a45c34d03887a 0x8f4704c2091c0f 0x1a9c36d423d8462 0x127c11e8371074e)))) (q (q (q (w 0x1eb466b8d3d093a 0x8f416e4e0f8e06 0xe9c3b980890342 0x11cc69e8d890756) (w 0x1f446f4841508c2 0x35438187251982 0x2e823e8c2bd018e 0x6844a74ba1874e)) (q (w 0xb041d64de9857a 0x1e5c0d3841305c2 0x21dc4c484e71102 0x15a270bc4f71886) (w 0x24b42a488190c02 0xefc57b892f16e6 0xeb407b88d5032e 0x13c44ac819f034a))) (q (q (w 0x11e420388751292 0x262427b84e509ce 0x242418c8c4310ee 0xeb670b892b115a) (w 0x2ebc1028ae11529 0x385c1d682e10582 0x1e5c3b689090632 0x13c401c89591102)) (q (w 0x11e445688751292 0x262427b84e509ce 0x1e5c50f8c4310ee 0x37ba1d6cc431102) (w 0xea410482071bb6 0x24bc44e84370532 0x2bdc6668503008e 0x2fcc18c8119022a))))) (q (q (q (q (w 0x22043b686891212 0x2524278803912b2 0x30427b8c4310ea 0x230c50380c701aa) (w 0xf7c45683ad01a6 0x287e0d38de88753 0x74408b8c851c1d 0x8c41048203008e)) (q (w 0x61c50f82dd06e2 0xea407e82bd1742 0x1f6c503874d0f5a 0x31c66088c30e06) (w 0xeb406080d301aa 0x16441ef82a5115a 0x1db43d18b6b0d12 0x2564440872b0f2e))) (q (q (w 0x21d44a484f10072 0xdc2152c4f71886 0x1ea445f83490a42 0x34843b987070eba) (w 0x1d7445f43a984ae 0xeb610287730692 0x164635383410dad 0x24445338c67121d)) (q (w 0x24dc68389548e0f 0x24ba3aec939126a 0x1c1c3ae897f0bea 0x98c3224707880e) (w 0xfaa3aec285040e 0xb543b98bc10742 0x1fac286886b057e 0x1c2460384230e3a)))) (q (q (q (w 0x6940d38bf30e06 0x8225b9c03908f2 0x2f041438d03170e 0x1c0438487730eb6) (w 0x2e8601c8bf30e06 0x11942878d4f0201 0xf9c1d687270e16 0x95c5e0829507c2)) (q (w 0x2e8400b82050412 0x2dcc17082e5057e 0xeb601c84790572 0x1dcc3ae8ba50e0d) (w 0x143443585f3057e 0x108c38e84390fd6 0x2ebc6038851086e 0x6841ec87030e12))) (q (q (w 0x147c0cf81a5034e 0xd246f7470788f2 0xdc414285210406 0x20a46d385f10ee6) (w 0x1eb43ad8d03180e 0xf64381870110a2 0x139c23c88390eda 0xe443b898909ca)) (q (w 0x13dc43a894909e2 0xb8415f866905ca 0xd2662188810f2e 0x5c10283a90411) (w 0xb8417282bf0692 0x1db43e283ad0e0e 0xe2c44087970e8e 0x1394273847910fa)))))) (q (q (q (q (q (w 0x13c401c88771312 0x13dc62188751292 0x10e4325892e8693 0x15c4321892e8753) (w 0x17a42fa83a90e52 0x150c203892b0ad2 0x69c0cf850d10d6 0x108420a43a98502)) (q (w 0x206c41087810f9a 0x10521d6c4790a4a 0x1dcc3d387cb0846 0xeb428683a910d6) (w 0x69c23c8c3f06c6 0x130c05443a98342 0x166103864300b2 0x147c48a896b1265))) (q (q (w 0x1fac43543ad86c2 0xb7c1d483ac8e0f 0xd2400182c105c2 0x21f41c588810f2e) (w 0x21dc4c484e509ce 0x21d44a484f10072 0x2dac02584f71886 0x5f41f44349854a)) (q (w 0x1dcc10383a1170e 0xea638487031782 0x15d41d483990efd 0x143c4358d770fd6) (w 0x35406387090a1a 0xb6c16c81a1034e 0xea65a083a8875b 0x21ac1b1850d0fe9)))) (q (q (q (w 0x1a14186470b85ba 0x22f41c489048e4f 0xa3c14287728e53 0x1f2e23f85f28ebb) (w 0x231a141c28d0505 0x2c0c2b4854906fe 0x174c2b5428d8bea 0x1dc41d447cd8bea)) (q (w 0x1c2415f82d71782 0x319e0c68d4e96e7 0x1c9c642c3c11229 0x72c3cb82dd0576) (w 0x310c440876d0406 0x95c5c382049a0f 0x95e38187730506 0x88c1a38bb103b9))) (q (q (w 0x97612e88f89763 0x34861cc83a10ee5 0x20c1308b87040d 0xd9409e877302da) (w 0x1c0c690817b07d2 0x2ee424f816c827b 0x41a09fc143027e 0x23e2083c423087a)) (q (w 0x3046d3c9151792 0x37a625b82ec9bb7 0xd226f7c313058e 0x7fc2244e0f9bb6) (w 0x348429283eb08ea 0x34c0d082db075a 0x385e26f8cc1104a 0x80c1f583a103b9))))) (q (q (q (w 0x386615f82d71782 0x108c6608e170e16 0x379c3bf470b9aee 0x57469e8de78c32) (w 0x11840fc82811782 0x348429283eb07da 0x68416c82db075a 0x3543848703143a)) (q (w 0x3304412885b0166 0x38121d6c0d30072 0xb5c4164e0588c2 0x2e1c2ba817d10d6) (w 0x1dfa70bc2090406 0x2f046908363057e 0x14342878e170516 0x36b2712c7090e06))) (q (q (w 0xb741b483631782 0x1494240847f16e6 0x381469e87091c4a 0xeb46908dd09b5b) (w 0x1c2c6d681a105b6 0x1db43e2887510ee 0x21fc3f288810f2e 0x2fcc06984f70d16)) (w 0x330441287090e06 0xe406a87010eb6 0x3ad8166 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(4,98966516703367),(5,98966516727957),(16,8560118009301034123397),(19,108313439240333),(26,756671264831381529),(29,1769965786082410525),(30,9076843046387410083975),(31,113263121064073),(37,50779349004306304832184340),(44,83234841084041036230806716199765362859530245257506050790175396408488364130308),(45,435605295643156577260500374449392615211012),(47,7969822189595405721735),(51,65288783476248604302254213),(70,71939277553794800009076881),(72,8191286718315256610975),(73,631423777164660390964994629766),(86,62870636590031125970272392),(93,74357276694911356073320595),(94,100067639189659),(101,84628054238689389224984581),(107,15717068780756244143063044),(114,1148544913472233631),(116,1071984270166769830),(118,1148554810352246968),(130,106113677893662),(131,402911603879128054055096620560218142687238),(143,1121531561642565816),(144,519972560056403840274293151769583954214916),(145,23576857594774246954082331),(146,126940568637205895073488911),(154,9224371956933029240979),(155,549711270910478344306996428942),(158,131655230515858608409332782262073111848615070247267034699120295940),(159,47521807626091793741245736918492266502),(168,633892100386920383311192031389),(169,549711874266461908909627220116),(183,9371842310234642309262),(187,13503584176538181550119),(196,11363649248705133256724),(201,27038940065497935781015113150859528935513658540036),(209,37728579535750956360760890712958876778388693164053),(212,13134550210374361489413),(222,74960522074567760564879390),(227,75264044833085625088704680),(262,833265998501306502),(274,220455974060076),(286,1814678264449886429630551740868213905272207024698354089988),(288,130870204740245898366582796),(296,8744747577974843482260),(299,3300651858811399798500765267985686288710811652),(302,475419754434590331868847439913),(308,130870278536229392593764366),(316,314470926191642825358326612016),(321,1783457341564592145),(323,1441187618040832017),(326,5192915901400700442036308124942364),(338,6198678032446518968361),(339,132504104681649),(344,108203546837467422882455593),(345,1148550409084199093),(348,11363487112520941248532),(354,14351828127814722674706),(360,31435318265738591692029960),(384,9408961004756541432034),(385,104465954168998),(389,1107989974220185769),(415,8194816467083355486296141260275716),(420,50779349004306304966402068),(421,1531279404817907789),(425,9371702663459204046949),(428,628940642424331266672850886798),(429,26598766387497142648471569),(430,1153058409375260853),(441,92369178271848),(442,1031430430090764457),(443,77380661294719091550183581),(445,103915996954781),(447,12685000861),(448,68916889154720540321325084),(450,1062975421308764229),(453,3481969),(468,1961815795305387740738459962796124557576410311851182702596),(470,1405111661455011408575646177977574160481845269),(474,66498041269698715734949940),(476,106115691282591),(477,140200686117036),(481,13208364209916567396422),(482,1148524020201087136),(485,140200551833772),(491,633902378211913122306214772894),(492,224851335888900),(493,628948804001824279672353259678),(506,77378373745326616365760657),(558,70126110225834137407783044),(563,224306412503116),(581,140751247286460),(582,136901949841589),(594,15237582624165078884425),(603,9445881487560468258997),(613,1085497267333898397),(617,4868288397835182769117675557847176),(620,72846340749789059542712456),(621,9224480046622554079378),(637,1540300899669893193),(638,1878041181351747609),(639,65799240220437434356052305809596817446),(650,15495814512753783824410),(652,10921215642752396894246),(653,137999179538578),(654,8560158544446727987336),(675,49187358565167906820731697376048496644),(687,567643494639579544455698294409163197153308),(705,299612925305010652931699294244),(709,1031423831812808851),(711,13208364209366676987945),(712,1720444882952626235),(736,120959232098356),(766,633898146676441616215547707565),(777,38387490413869084560539692),(798,7261835529744121302002566739337252),(799,200118431785009),(808,9408947495604309131445),(821,15238848140609112014898),(829,1153058959735431388),(838,2018388962886632586901037705148478989864730645),(841,36573843362462369619345440),(842,9187591057124946780308),(853,17114783846),(857,77380661380308377741394079),(881,1153061708313116862),(882,4624934140076169162931527503552660),(887,1148554810352263352),(888,1148554808674230456),(889,140204444328124),(894,213856219611140),(895,229254349127700),(896,216055242866692),(897,218254266122244),(898,257510268550930178411675828260),(899,15238830126210602532914),(900,222652312633348),(902,229254349127748),(903,76775866208405513500532884),(904,3481897),(905,170980367073350),(906,11843318661460032880688),(907,2793769),(910,27203635175230170374225926),(915,1148522370866495654),(916,851280389426561052),(917,3547409),(918,9150400305011962880148),(920,49183545462258598461957344185444007942),(922,140753327587507),(924,5172470066180556811291175084752928),(925,2109588490735310581555671108583432),(926,3514649),(927,3547417),(930,3547421),(931,3547423),(936,3350817),(939,3350821),(940,1860053722890428455),(942,1783487578738401321),(943,3285287),(945,3350823),(948,3449129),(949,12544911999784931786840),(950,3547433),(951,9371761210249862938648),(952,126034501461787381667758092),(953,217707194990636),(954,128452426897000134244352014),(955,222105241501740),(956,224854020571180),(957,1148517421049888798),(958,14905230450026009223186),(959,124826092160020613624643610),(960,213861052039244),(963,216060075294796),(964,220458121805900),(965,222657145061452),(967,279804976653788186214161260582),(968,3449141),(971,3547445),(972,2548009),(974,3137847),(976,3449175),(977,3547447),(978,66497598259578681562759222),(979,218259904036963),(981,9408663735841429176473),(983,17531416866987303042596868),(984,1391973460933043987786897870960121339932289007508708837627884522913800),(985,6004316231099598000573751083728900),(989,869295344739147911),(994,3547457),(995,1860040526267899954),(997,1639370194458222636),(998,1085493417768157348),(999,3318085),(1000,1391934788763437527127284128750771161144559838400114584986066385805318),(1001,831929861542903520504553283625),(1002,8377442341600580230058788558094342),(1003,30830929165428868883472390),(1004,3318087),(1008,3023177),(1009,3481929),(1010,3514697),(1012,224307217989731),(1013,222108194734179),(1014,217709342736460),(1015,229256362475570),(1016,4686022487759143813170),(1017,1801509128435875898),(1018,1837537925454839866),(1019,60487095108637490171915278097915912212),(1021,10884083451182356987920),(1024,279807698323500489295457026068),(1025,3449173),(1027,32644834507276465109278756),(1029,227055460089926),(1031,210562785673286),(1033,3514711),(1035,3318109),(1036,1040435979876753580),(1038,9408708771837568688293),(1041,9408870908021760762016),(1044,881506399244266231986032812052),(1046,4464580475937112850464),(1047,107598382910851808959569961),(1048,126034354072493372836585513),(1049,1026930674324283433),(1050,1955584580685928644612),(1052,3416421),(1053,3481957),(1056,10957861432924002099238),(1058,314470019275912684102266372134),(1059,3481959),(1066,65804533986292554311763302670970241068),(1067,762589200042650530363560067078),(1073,99136086627472196929921094),(1074,68915560935102388437680265),(1077,227057339220018),(1078,8560329705973257527465),(1079,63477898356985087728417829353604030558),(1080,9445858997602831007948),(1081,36573843362459620236214292),(1084,36574175493940334060503057),(1085,8449437547607555735699),(1089,9408695262688423805097),(1090,7969898772228406386757),(1091,38387859281182818901942301),(1092,36573843258872980180303901),(1093,544992735422611476),(1094,77380661380311127192035504),(1095,3137877),(1096,77380661380311127124476073),(1114,833231906056503320),(1117,98966515687445),(1119,6004321182859828938078344638955526),(1128,869299739899117598),(1143,833265441161150488),(1165,106113677860894),(1184,8855473083358559150134),(1185,6936804533563372576901),(1186,69823140833611887920095368),(1187,3023205),(1188,3383639),(1189,103669226351078687398985736),(1190,3383607),(1191,421971238504781358268365899946335844483076),(1192,1071984270166614182),(1193,14093884496544566927422),(1194,140754603049180),(1195,186923151335444),(1196,3383679),(1197,1067452075250319412),(1198,17249017920),(1199,9187523502580310417472),(1200,75264524646615216928915640),(1201,833250047998459944),(1202,136903761535048),(1203,119307280253000),(1204,119305065267224),(1205,140202498072764),(1206,9445854480807251869865),(1207,77380144655277889709932703),(1208,3468402265406323589140),(1209,9445854491803374813368),(1210,1391648023146627120),(1211,7969682565356599967774),(1212,140203907580092),(1213,140202498072757),(1214,7969822171451248672808),(1215,9445795941160196800676),(1216,972846796798476360),(1217,12654961887705280823366),(1218,1148519072331514015),(1219,1148519072331612319),(1220,3416405),(1221,8596867351469420511256),(1222,833201119059836952),(1223,1270082716897075218),(1224,7084378484500895105049),(1225,1337598229742911508),(1226,140754603049148),(1227,14093884496543291547703),(1228,1724914395572043824),(1229,855787295844221082),(1230,125352446599271),(1231,7010478906672380321934),(1232,160950945671151468505186172948),(1233,837769048171552933),(1234,1112492474403037332),(1235,106115355779241),(1236,8006697660043565269044),(1237,6825997952931338715164),(1238,1396146124410445839),(1239,8191070527389791625358),(1240,1153061708850118846),(1241,1387138925356941332),(1242,137453718962285),(1243,59152937982236026147248892085931458596),(1244,3023207),(1245,1153054011127726268),(1246,828761849185280148),(1247,3320765255823988736044),(1248,1148550412171165868),(1249,1153058408301527223),(1250,846777897163399315),(1251,140204444467390),(1252,1121531560635736217),(1253,77380144655278989490192553),(1254,6936804533563641110676),(1255,77380661380311127191584943),(1256,1153058958325850293),(1257,36574175475913290428973073),(1258,20737630296),(1259,4464508412845046923284),(1260,70124745022643199228035236),(1261,855785096552456327),(1262,8855464075059792781364),(1263,77380661164111953577509036),(1264,9372026978707803414633),(1265,8855464076159304409142),(1266,1153042463503818926),(1267,105015844151461),(1268,3416373),(1269,1153054009516851357),(1270,2793781),(1271,1535756613347213332),(1272,3246933230887956152340),(1273,3246933231987669106708),(1274,2924885),(1275,31435797993684394429415444),(1276,828762948898103444),(1277,855785096552505513),(1278,279804976653788186213557207060),(1279,1153061709051396312),(1280,3514709),(1281,140204444549304),(1282,9445854497302006636713),(1283,88521223381056),(1284,88521223381022),(1285,140752253198397),(1286,3449209),(1287,9371972920119112179817),(1288,1080989268317249641),(1289,1080990362527146085),(1290,544992735691210772),(1291,8412616116501197168692),(1292,66526359617556),(1293,8120729620),(1294,3383655),(1295,51510160846302823079829717666335080452),(1296,72846340749789059542728840),(1297,7748766889280406216847879559766110),(1298,8855464068462723014696),(1299,8523301086745796616327),(1300,633898146676301985933656662152),(1301,9445602261634255134873),(1302,1121498015665127448),(1303,113945944440104512400056361),(1304,812119194395110487953636663321),(1305,2576123542324171682469133957726216),(1306,3449161),(1307,1153061708850118878),(1308,38387896201690914952200230),(1309,3320765255821304053764),(1310,11363649242107861958661),(1311,12685058222),(1312,30226466255621554296102916),(1313,1031424932129874068),(1314,31435465907250673673076744),(1315,1044961022799618244),(1316,1044961022799618212),(1317,1396149973036736550),(1318,107598235332395619655786537),(1319,89464348029142593159110694),(1320,89464680070542517336350758),(1321,77078245480485829779841196),(1322,11437553318590417379366),(1323,107598124629397786098835497),(1324,77380144655275139320225945),(1325,19647332235247982129446932),(1326,77380661402821424854696095),(1327,31435871794171488485277716),(1328,1531279404817907785),(1329,8191210155471317229725),(1330,1026930678283411508),(1331,1026930678417629238),(1332,11400574283493642354724),(1333,846777897297813668),(1334,1950092727203282982),(1335,1040433780048076967),(1336,125357747904517),(1337,8449455563656272453805),(1338,1044961022799282245),(1339,1044961022798503973),(1340,886458763716739078921877053478),(1341,1080989261941514281),(1342,1157562008733728868),(1343,141303955308656),(1344,2190757759251544668352068463411268),(1345,2924841),(1346,1121499673590669445),(1347,314470925933212749247080030237),(1348,1387137825643986969),(1349,7121267470699968266386),(1350,1121499673590669476),(1351,140200686051509),(1352,1044961022799356068),(1353,102767254987942251570331668),(1354,1720444882952634419),(1355,8560262138230790037573),(1356,9187383865151929393300),(1357,124523528839379409598750790),(1358,1121523316177961144),(1359,1121523314298650777),(1360,9408708777335394304030),(1361,9187564047075007660208),(1362,75263048623324056102576276),(1363,6004048852978029620291194046455844),(1364,9187586561773535666329),(1365,1490969),(1366,1491096),(1367,1153058409375654104),(1368,115461676867485037075882078),(1369,17249017982),(1370,1720444884831707167),(1371,1121500773102272665),(1372,77378373727311667630825632),(1373,2292130184724220264900957787332628),(1374,520002634509147803398029162519399795957785),(1375,89466672372950071207338009),(1376,7748766872050519959116362566647870),(1377,633900866575054781101532160178),(1378,77380439965328049079517365),(1379,846777897163571333),(1380,1153022671824756909),(1381,14093884496544566927454),(1382,2941269),(1383,2941239),(1384,1121523316177813670),(1385,1531279404549349396),(1386,8412562077158187901096),(1387,12581147889262586806310),(1388,9076694401758298259591),(1389,1144046262788087982),(1390,66497856833789775383339156),(1391,8781695141208258961583),(1392,101167351193639),(1393,279807698323500495343442067494),(1394,15200626083974682902576),(1395,13171484235866900856880),(1396,945894393560867997995703517246),(1397,911158025127196106314228301833),(1398,32644834507279763644121108),(1399,7221171701026411524565569530273860),(1400,6936804533563037032601),(1401,1130506872912519316),(1402,102768140246987116303286340),(1403,1085473625417900192),(1404,8523224525002509770911),(1405,77379665039929774037074080),(1406,75564874335441879278280861),(1407,9076843046387409870919),(1408,1035937876733272169),(1409,1153058959735431356),(1410,1148548762366910654),(1411,9445602261634590703764),(1412,855771900802089055),(1413,1022420481855627428),(1414,812122821762932697843544236040),(1415,1022418282630906004),(1416,1080989263015518249),(1417,9076874545743393079471),(1418,9408947495607329104049),(1419,1107986675685302447),(1420,38387453479834795660148768),(1421,15975348768584749056008),(1422,1130504673822154924),(1423,314470925933316339185335017480),(1424,13208364209916567396390),(1425,1040435979876753589),(1426,8191183131675536392351),(1427,1148519072331636908),(1428,815235655193903236),(1429,1612345298226061350),(1430,115460533187336074704035934),(1431,1080994217999442085),(1432,12953559214),(1433,77380366227897947212153013),(1434,9076870068535266418886),(1435,69293230659984241673673470714183065641),(1436,1540287703718494281),(1437,4464508418343209140256),(1438,77380661402831873436532908),(1439,229254080528404),(1440,31131979875570177766735876),(1441,1153061708849987774),(1442,77379665161529163200766120),(1443,10921224649951651635236),(1444,129757137567923),(1445,12101519019901194674201),(1446,89464347858006906830659592),(1447,4021840617514677665836),(1448,100617461932185),(1449,140750105714781),(1450,140752253845691),(1451,2250764014361342476316),(1452,1026918033095172228),(1453,11806208967541191344157),(1454,9187564042126399799464),(1455,14094708658021262041135),(1456,70126110225834137407889544),(1457,1148553159809441982),(1458,106115691372716),(1459,13208440776058035019846),(1460,7121267470701310509086),(1461,92367097757721),(1462,111225861386506744800010320),(1463,6247229764068414440926157362839558),(1464,1720444884831576111),(1465,11513191426086107718296805998567494800939561410429372775607593227864031236),(1466,140203571814588),(1467,9076843046387410583591),(1468,4132561614353581309996),(1469,4132561616003654074417),(1470,1396185707433091110),(1471,3320765255823787081732),(1472,9076667380160534036652),(1473,1153061707239055519),(1474,19042574141505591390339090),(1475,21761550277852453192908804),(1476,1612345848116297735),(1477,1837518131225501765),(1478,869294245831540884),(1479,10330573020586693566469),(1480,4464598511229095051300),(1481,8412584591855373287478),(1482,106115154485396),(1483,140203102052525),(1484,1396220891536703526),(1485,106115154485412),(1486,1157525167309062198),(1487,13134550210374026240036),(1488,239479467200321157804186404931625451282464755467567108),(1489,1720444882952659003),(1490,141295700803648),(1491,107606942200102012205072461),(1492,1612355193965158407),(1493,703169589535524665697258078220),(1494,140754267373677),(1495,30225949715258441121996806),(1496,8377363105578867402480302877368326),(1497,77380366173832761182691496),(1498,10920940888539839766533),(1499,89464348029139843910148101),(1500,3431445694425239535622),(1501,196269000294468),(1502,1720444884026376251),(1503,995384038536683655),(1504,1819489987478298665),(1505,74357830281905344559374511),(1506,140203907260589),(1507,1148550411030290613),(1508,106115019997238),(1509,1062970470016843933),(1510,13245230645675735433224),(1511,13208332683068297371689),(1512,633899657944396606092508446908),(1513,1153054011127464123),(1514,9076883578782177681577),(1515,9445858998149767930030),(1516,140204444582076),(1517,609136019352261012153051709574),(1518,15532901661179784798246),(1519,633902378359608698477062373582),(1520,77380661420849022000029855),(1521,9408960999255694549160),(1522,1148554810352271576),(1523,1144046262788169902),(1524,8412548563055132721192),(1525,11437445232199360462895),(1526,1819524072808636460),(1527,121504155762756),(1528,12544240884268300181509),(1529,1992383481144800231428),(1530,6936791021115223023769),(1531,5192928283521803777459651633201326),(1532,66527433555988),(1533,1153061708312797356),(1534,1148550411634352305),(1535,1121531563320475832),(1536,14093884491596093440062),(1537,633897844075997771393242734740),(1538,70126147029240945290018964),(1539,30225949719762040749342724),(1540,10920940892388331790341),(1541,75566313325597016058142879),(1542,990891432280457244),(1543,1153058409375654072),(1544,1121526065091354693),(1545,9187302805307445731481),(1546,1062977070912282788),(1547,1121531563320582328),(1548,1035953266741813289),(1549,1121526065091354820),(1550,1860043277731438630),(1551,1153058409308528824),(1552,27447730180),(1553,405366852517306372),(1554,3800484191129942917140),(1555,58337718299419912026103985),(1556,13577744952702140219440),(1557,111225344864159681416273937),(1558,13134590746619634556964),(1559,1531276106215915540),(1560,3246933234736448290836),(1561,9445881516150320775343),(1562,74357719601440902302261449),(1563,9408884439714182586569),(1564,8449455563656138137748),(1565,8449455562006065258644),(1566,9445881521099398504670),(1567,1387144422915194909),(1568,7969862727490012913812),(1569,25233924200),(1570,8449478083853298245780),(1571,140203907670206),(1572,1126025815689633980),(1573,1148553161084362911),(1574,226505301458964),(1575,8117414155483744403489),(1576,9187325324955051303060),(1577,4501446939737518915604),(1578,9187347846801680384148),(1579,9408839372927153725582),(1580,6789163014883583885457),(1581,186931808337940),(1582,1153058409308528856),(1583,70124818773587398310961287),(1584,58337607600936672474423449),(1585,1878068121399910453),(1586,534848433545741433865466085508),(1587,215533312786761471529173025165013358021506126642806790),(1588,1693419987123503145),(1589,1044962122512498852),(1590,11806488200064943972400),(1591,9187586561223779877033),(1592,111225344864159681416273961),(1593,564565947324812474809859645588),(1594,9445854497302006735029),(1595,1148550411500036253),(1596,77380661380308926490812592),(1597,1062977070777794597),(1598,70126147029243144514740388),(1599,1121523865061089433),(1600,10921224649951651635208),(1601,7969898764533436194951),(1602,140200551833664),(1603,140203907653852),(1604,13208620915095327490118),(1605,140204444418232),(1606,881490688447486558743294615620),(1607,1121531563320606904),(1608,9408924972109151125670),(1609,22885113960),(1610,1040432681274720425),(1611,1121531563320598712),(1612,1121522214787014809),(1613,74357498236005667636035718),(1614,905316443633033348),(1615,7969898764534040232089),(1616,113944763776384966580142084),(1617,846777347407683732),(1618,51509674085803495879067913687473897476),(1619,1144046262788145329),(1620,8449455565305607004329),(1621,8892371076208741654664),(1622,8523251547150365376678),(1623,9408911461862038323398),(1624,31435871794173687508795433),(1625,1837528577726980174),(1626,9408924972660920205478),(1627,887308094182588581),(1628,71335183677961894706446504),(1629,36573732681992429199761428),(1630,7261830578286269596025549368918022),(1631,1040457421293019305),(1632,224853684822022),(1633,1080990362527146057),(1634,210015244632155),(1635,1153058958325833902),(1636,762589200042650530362150666244),(1637,6789217068525815013509),(1638,9150413810862572863633),(1639,762599174271021216754804391942),(1640,1153051262214217885),(1641,2140070035821533741060),(1642,131957436235919),(1643,12027736547755672788998),(1644,8458076795234576041453222296436756),(1645,13577312604388730724423),(1646,27649843304),(1647,1044961022799421613),(1648,77378373754336013704224921),(1649,13208413752811003355174),(1650,2531949035390653883623091482099290592510297911839886032900),(1651,130305551278212),(1652,6678482550441326575761),(1653,84628054310746983263010821),(1654,6789163015433339699335),(1655,1148554810352263394),(1656,1121523865061089449),(1657,89767428043307229095829545),(1658,9150413815810844991636),(1659,1607840598483206217),(1660,2941237),(1661,1878070870179274802),(1662,75564874335441879613825181),(1663,169880721227796),(1664,1121531561642565785),(1665,49187399129978954575861002414317666310),(1666,112163609419941),(1667,42372854346214585644321925830296281124),(1668,6752269527285920596103),(1669,869295345544569001),(1670,3837377681476855341064),(1671,1153058409375260841),(1672,77380476890271016085127188),(1673,1121531563320213673),(1674,1535784104560762918),(1675,71335183677961896854094021),(1676,1153058409979240617),(1677,4259861581899182231492518598154868792179605508),(1678,1396149423549374502),(1679,13208364209916567371849),(1680,1783461190794838047),(1681,13208364209916567396425),(1682,1153054010523426989),(1683,4605276765716424574145213788014636102997655556),(1684,6936839128510041644562192812523524),(1685,4649007398022665568286),(1686,103375259109585892963590152),(1687,10773348927599706152964),(1688,15435866211),(1689,1148554810687865054),(1690,247726568686919684),(1691,869295344739205279),(1692,13577312602188096593959),(1693,7464206541841990624533795696132172),(1694,30830486416546749686530052),(1695,4685900878472160854060),(1696,122610379243678),(1697,70124486763723117422649479),(1698,1121524411662123108),(1699,75264192533139553281425462),(1700,136905372393641),(1701,30829305680793252013326340),(1702,59485062437019033853993899042019647492),(1703,389327891109150983242244042177918917541894),(1704,1121523314298642585),(1705,9076870067985376010409),(1706,75263048690887397167366297),(1707,12079800341),(1708,837770147548962983),(1709,1130504673822081193),(1710,38387564200851427920691238),(1711,59489605721532379004811555042629328966),(1712,77380439978821254500040758),(1713,1720444884026515518),(1714,136905774579814),(1715,9445818464106941358281),(1716,121509860966557),(1717,14832746653),(1718,122113313990051685577596960),(1719,122610379243724),(1720,1153051260670673052),(1721,8781690621112601616550),(1722,71939646596761015184359593),(1723,3689794711241959579669),(1724,51180957130303866331611998356888559636),(1725,846777347407683748),(1726,1918587497650908610564),(1727,1121500773102223529),(1728,27203708962205362278154244),(1729,1121528812863422647),(1730,1071983720276615337),(1731,74357830308926942525276326),(1732,11437445230550093045801),(1733,3320765255823787180036),(1734,4464580490782398914585),(1735,89464348038150891925479432),(1736,38387195256937462955900969),(1737,1040435979809603750),(1738,1062977070778040357),(1739,71335183677961894102401192),(1740,6789163015433608175749),(1741,188029843783768),(1742,846828064673895681848946450520),(1743,230280423279132698003074236420),(1744,13909417040410885677094),(1745,855784545857093785),(1746,13208413748962578391078),(1747,81368155865140),(1748,1441240395807178800),(1749,1112492474403037348),(1750,6329616233291084101166132048412221896883587409092244381830805201156338953655483940868),(1751,123324527485173324740878398),(1752,11806488200064944005168),(1753,3800484193328966434857),(1754,272378244514577812723161440294),(1755,11437733496661043765301),(1756,1387199398966370324),(1757,34156176249234388490338350),(1758,124826276857168574034665513),(1759,38387896287281850478166086),(1760,38387896287281850478166089),(1761,59485062437019034444343754795411193860),(1762,89464348029149190027550728),(1763,13208413748962577948679),(1764,1837538473331605580),(1765,107598235323386771133341701),(1766,1720444884026400827),(1767,1540282755513458767),(1769,13221437460),(1770,123622995628631812970061844),(1771,111225344855152483034046512),(1772,108203546837467972772610086),(1773,35187996393493),(1774,549949480067975664477367277352444223627281),(1775,11658630518499585679388),(1776,9150400305011962912921),(1777,9150485868456610791433),(1778,126034354072496121615654953),(1779,2531956539927775341257879971632810124078011472067967631386),(1780,77380661123576807950794900),(1781,9150485881651220127880),(1782,1396220899052937269),(1783,9445881484261731803284),(1784,7646720986943718622820370191810564),(1785,69822218406319164579029124),(1786,418884248603820060),(1787,14905424107008606674981),(1788,945824576877210056908176080924),(1789,13577312602189103489072),(1790,96716463925149483609071637),(1791,8194407953219096700326882576695325),(1792,299612925046594095316922966020),(1793,792318198395606443504716455957),(1794,191321265004572),(1795,3033010249321605044517800834597037355818860548),(1796,1814678264449886429628391664233044392758208296081952915460),(1797,6896266881057965840603644468183044),(1798,3300910509964962717898521519793856967237222404),(1799,415984427043277255783196557353),(1800,8276064947743246359656797374578692),(1801,1716580602595712483079160352516826273910212331757895843844),(1802,1860040528415645746),(1803,11402682533118661820886483284850999385145242448664863194027321454544076804),(1804,2476752273508595331981508890514863292268759336840213995526),(1805,549959783004711672249920897029740492628012),(1806,1153061708514517214),(1807,4505289600850449116231634183984560947446792236),(1808,11363487112520337170452),(1809,402913099869169875388582631721283182804996),(1813,93090719443434730103742484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s801280,get4 s801280 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s801280 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc21f8d3914a1 0xda41b18dad0be2 0x29344188b9f117e 0x137c1d681a7105e) (w 0x1e5c3b687c510ea 0xe2c43b88391102 0x34c27b868b10fa 0x2144412870317e6)) (q (w 0x354380875b1982 0xfaa1d6c0b30072 0x1c7469086a91782 0x68416c82db10d6) (w 0x1c0c6bb84091a06 0x354380875b0e12 0xa5c0ae8de68e17 0xfac1f6822303f2))) (q (q (w 0xb6416d8d210752 0x2cc3818a1d0342 0xda41b18ba08753 0xea45b982dd1743) (w 0x118423d847d1a7a 0x3545f9870b180e 0xe4660885b0166 0x38645e08e168753)) (q (w 0x2e8416e8667057e 0x13841d481a714c2 0x1db43e28875075a 0x21dc4c488810f2e) (w 0x1c245f984f70d16 0xe406a87010eb6 0x14c63343a98166 0x88c1a684750892)))) (q (q (q (w 0x14343fa83510a4a 0x9840b643ad904a 0x9640b6425f84be 0x1db412f820304b6) (w 0xec46a742618e8e 0x4aa130c74704c2 0x14c0c682610a1e 0x21ac15f82d9117e)) (q (w 0x10842118d77075a 0x252427887470eda 0x1d0439287b51982 0x1c043ad87030e9a) (w 0xeb626f80d301aa 0x20c02c816104d1 0x1cac3b68207170e 0x5b2385c7010e36))) (q (q (w 0xa0c12d8259031a 0x1d1c3b9870b04b7 0x1c0c39080790e9a 0x2dce052829c8e17) (w 0x1f4c3204ba18986 0x1640ff87d39742 0x88c092877f02c2 0x21ac2ba85710e16)) (q (w 0x17cc03c850d0a1e 0x1c84395876d0a4a 0x1c0438d87030f0a 0x49601c8e051a7a) (w 0x20c13481610151 0x1cac3b68207170e 0x4ac435857104b6 0x1d1c3fa8b410ee6))))) (q (q (q (q (w 0xe4381874d0e82 0x17ce70382068107 0x1dfc2ba816702ba 0x29a385c03910d6) (w 0x21a0afc18d02be 0x7ec0af816d0156 0x1c2c33283510af6 0x1c0c3a68725143a)) (q (w 0x21e11180391a7a 0x21ac5c38575040d 0x5840b4834d0152 0x34f43258619010e) (w 0x319a043c2230072 0xd441a686190532 0x88c50e886b0af6 0x5840ae877e8153))) (q (q (w 0x5a40b3877e8157 0x190414e80ab014a 0x7fc05486650ae2 0x20c111808703f2) (w 0x120423f84750107 0xb6416d812508c6 0x1cac3a3876d0342 0x1c9442d88510ffa)) (q (w 0x34f438187850e9a 0x2cc01c88251c0a 0x2d0412b8202810f 0x19242f787708153) (w 0x276050809d0157 0x5b404a809b0155 0x80c5c38577013a 0x63413040958412)))) (q (q (q (w 0xec404a809b8506 0xafc16b80a9043e 0x1c943da87470eda 0x25669e87030e9a) (w 0x264141834102d9 0x15d45c38203013e 0x25416e886b0e62 0x1db4292850d0a1e)) (q (w 0x34f438187970e8e 0x26c12040959c0a 0xafc16b812b0152 0x1d0439287b50eda) (w 0x80a04dc7030e9a 0x1fd4118886b0aea 0x2640b6409d86e2 0x2e1c1018099813e))) (q (q (w 0xd1443587310aea 0x27404fc3470682 0x120423f809b05ba 0x34f4043809508c6) (w 0x1e5c3a3876d1c0a 0x1eb4428882517e6 0x21e01c80b30e06 0x21a04ac15f04bd)) (q (w 0x22045068877075a 0x21f41c5887f0fca 0x2cc06a8bf31982 0x252427883a90072) (w 0x34c27b868b10ea 0x96c04a8206810f 0x21ac28986a90ee6 0x1c740d082d900f2)))))) (q (q (q (q (q (w 0x10e46bb84091a06 0x1c845f980d3087a 0x1c043ad87030e9a 0x256059803901aa) (w 0x68416c82db0105 0x216c39587470eda 0x1c0c3c2874d0e4a 0x20e05980391a7a)) (q (w 0x27c38187ad0139 0x34f4041809b05ba 0x118c239847b08fa 0x138404a8c0708c2) (w 0x1e5c3a3876d010e 0x21dc4c488810e56 0x2fcc660887d0716 0xea4059803901aa))) (q (q (w 0x1a2c43a894909e2 0x319a041c0d309ee 0x14c28782230682 0x22fc5cf85250abe) (w 0x108c2058a611bca 0x1c9441c89890842 0x21e0d387ad0e9a 0x137c5268e051a79)) (q (w 0x209406a80d31072 0x377c0ee40959982 0x242414182031a0e 0x69c3d688bf170e) (w 0x1d6c1d480871266 0x1c0c66088250e02 0x1d1c06980d517e6 0xa9404188810eda)))) (q (q (q (w 0x21d44a484f10072 0x21dc5b583490166 0x242204dc4f70d16 0x2a411f82351a0e) (w 0x21c49981a71722 0x2094380875b0752 0x3545f987031982 0x22043b6874701a6)) (q (w 0x13c401c82a50106 0xd2405988751292 0x13dc345887716d6 0x2645c3409b8136) (w 0xd041a28a4f040a 0x26c15f82dd1762 0xea404181a7010e 0x1c0c38088250eb6))) (q (q (w 0x34c06a8cc117e6 0x2cc43b82a516d6 0x1e5c3a3876d0692 0x252427880391102) (w 0x20e27b868b10ea 0xa5414b84750ff5 0x6c6048449117e 0x13845dc8e010026)) (q (w 0x13dc2108423020e 0x2f041b283ec810f 0x1c24381813d1a42 0xdb4416409982f6) (w 0x2fcc0bd80990516 0x1db43e280b31c02 0x13c401c88810e8e 0x13dc34588751292))))) (q (q (q (q (w 0x138434688f88133 0x2dac0438099003a 0x1db41a480b3054a 0x1f9443b89891102) (w 0x2524278803910fe 0x20c27b868b10ea 0x294320829c810f 0x21c0418e0e8133)) (q (w 0x1c743f58e148107 0x139427381a708f2 0x108c15e84f71366 0x292c0fd8448810f) (w 0x14941cb84750137 0x35dc435850d0fea 0x137c41282bd034e 0x80c0e68772813b))) (q (q (w 0x7344d68268813f 0x1aa46698bc1073a 0x138443584090e3a 0x1854043809d1aee) (w 0x1e8c27b84210846 0x21fc3f288771312 0xf6442d870910ea 0x310c4408797187e)) (q (w 0x2860d081a7057a 0x13942738479180d 0x41e0e88ca48157 0x4962308e051c15) (w 0x1434095c3470fe9 0x3540d289b2827b 0x32ec04380aa82bb 0x57e0ae870909ee)))) (q (q (q (w 0x13841f5843d1699 0x28416d809d052e 0x1db43d187c509ee 0x5741ec887f0fca) (w 0x21dc4c4815f01a6 0x3e407f88810f2e 0x27a04ecc4310ea 0xb741b483631782)) (q (w 0x1db404e809f857a 0x1e5c0ae87090e06 0x310c07c80ff1102 0x2860fd8a4a813b) (w 0x1fd423a834d0135 0x209426f850d0a4a 0x964103409b81a6 0x1aa466981cd1496))) (q (q (w 0x138421e840908ce 0x26e21081a10136 0x1384118843d0411 0xb741a3813d06e2) (w 0x26e06982bd0136 0x21aa0b0cb8b09c1 0x1eb415e8d770136 0x59e57582088137)) (q (w 0x59c0fe863f0891 0x17c41118d1d0c36 0x20bc5cf823f0abe 0x69c2058a611bca) (w 0x1084211809d0136 0x20e43b687a309ee 0x21f41c5887f0fca 0x1eb41ec885b10a2))))))) (q (q (q (q (q (q (w 0x57c069815d0e06 0x22043cb88771312 0x310c43a80f901fe 0xf6441281248137) (w 0x16603c8058813b 0x49624084750be5 0x1ff44d6826700b2 0x1c6c381872107b2)) (q (w 0x15c402c41678e02 0x2241a6812510d6 0xf643fe816719a6 0x1c6c38187250e42) (w 0x16669e81d10e02 0x262092c0790fa5 0x15c4092848108ea 0x334c044834d10d6))) (q (q (w 0x1f2c02c8a7903fe 0xf6442887fd143a 0x7443c287250e42 0x1c0c3a681871a7a) (w 0x266132808880b3 0xa7443585710c81 0x7fc66980a5069a 0x11ec23e85f314f2)) (q (w 0x1642708c0708e6 0x28740d08107030e 0x7443c2874d057a 0x27469e8d890132) (w 0x166381872501a6 0x2961188d1d04ad 0x74402c820305ba 0x34c15e809d1a7a)))) (q (q (q (w 0x38240fe8b7280b3 0xd1c435854f0c82 0xdc41118d1d02cf 0x127424f823d00f2) (w 0x34f466b8187081e 0x18f416e809f09c2 0x262402c81a7012a 0x1f6c38482bd143a)) (q (w 0x1e143a6872107b2 0x26c06987030f5a 0x2dac27b815d02be 0x1e8c07f80fd01f2) (w 0x220439587970eda 0xe2c43a88771312 0x138202ccc4310fa 0x256104843d1772))) (q (q (w 0x53a04dcbb914c1 0x64c0968b870302 0x1384603846108c6 0x3f443a84f70346) (w 0x22043a2876d0f8a 0x1d0462188771312 0x57e07f80f90e06 0x5a608a832511f1)) (q (w 0x17cc0bc8915115a 0x11c2708c0708e6 0x64c0448bb903a2 0x1cac3b680fd1a7a) (w 0x13c443b89891102 0x13dc62188751292 0x1c0c3928e010182 0x9720b6c0ff01f2))))) (q (q (q (q (w 0x170448a418d87be 0x163a0fcc51f03bb 0xf6442d8d3d0c32 0xbf41a6886a83ff) (w 0x24540de88f88447 0x246c0b441bd915a 0x62c4c7814e82d3 0xbec17c83eb10d6)) (q (w 0x10f421c87b3014e 0x87c0448bb909c2 0x2540d882370472 0x1c0c3a687410e4a) (w 0x1c7204ac7090eaa 0xbe44358bc10d52 0x138421e84090f66 0x2543aa83df04ba))) (q (q (w 0x108438484230fd6 0xa9402c804b1c02 0x21dc4c4894909e2 0x1f143b687450e56) (w 0x3e407e80ff1102 0x2dac0418c4310ea 0x62c0a7423589ee 0xa0c1188233047f)) (q (w 0x21ac4c786a90ee6 0x1c743d981cd05f2 0x2ee4270843d0812 0x108c3f58095046a) (w 0x1db43e280fd0842 0x2624440872b0e8a 0x1640258e0110ee 0x310c43a894909e2)))) (q (q (q (w 0x1d343a082a509ee 0x3e438487550e06 0x25604180ff16d6 0x1dcc23e823702bd) (w 0xe741cb8c070406 0x68c70184e105f6 0x1db43e2887509ee 0x310c43b89891102)) (q (w 0x57e07f80f90e06 0x5b40e8821f0a8d 0x301c230847d1a7a 0x252427888810eda) (w 0x1d5427b8c4310ea 0x5b607f80f90e12 0x6c443582210fe9 0x17cc70487eb05f2))) (q (q (w 0x2ee424b849f084e 0x13840a485210286 0x1cac3b6815f02da 0x13c443b89891102) (w 0x13dc62188751292 0x1c243aa83d91c02 0x301a0a4c0ff01f2 0x9740c984e108c2)) (q (w 0x3e41ef8295170e 0x2624440876d01fe 0x12c04a814910ee 0x21d44a484f100b2) (w 0xa9404184f71886 0x52413f81bd16d6 0x30407e8689012a 0x13c402c804b16d6)))))) (q (q (q (q (q (w 0x13dc62188751292 0x26a04ac083054a 0xe5c27f409b8842 0x52670182fb073a) (w 0x8240cf838305e5 0x5a447c8047064a 0x3f40a48915115a 0x304440876d0f8a)) (q (w 0x12c70080950e06 0x252427882a500b2 0x3e407f8c4310ea 0x52627b8b6b0106) (w 0xd941f6813b0f61 0xa5c5e08b87072e 0xf644288709052a 0x3f4344840f037a))) (q (q (w 0x22043b687a30f8a 0x380404a809b0182 0x13c415280590096 0x262441c88751292) (w 0x3e407f8c4310ee 0x9fc27b8b6b0106 0x35b40de40958292 0x254270814b0286)) (q (w 0x3f4344814904fe 0x1c2406088810f8a 0xa9402c804b1c02 0x262443a894909e2) (w 0x3e407f8c4310ee 0x25627b8b6b0106 0x25400e818d09c1 0x252427880590096)))) (q (q (q (w 0x21dc4c482a510ea 0x6f427b80831886 0x30407e8b6b0d12 0x22043b68c0904fe) (w 0x13c402c804b012a 0x310c15288751292 0xfaa025c4f70106 0x1f3448c405985f6)) (q (w 0x66c52c40839226 0x22dc4658911127e 0x1a141e58b42812b 0x19ec360890f0c02) (w 0x1bac497409b8d5a 0x24ac0a4c09b0277 0x5a628f852d02bf 0x13920b6c2bf1781))) (q (q (w 0x310c43b898902d2 0x1bac5c1418d89ee 0x64e485893711ae 0x18ac237837f1891) (w 0x1b9c09984b519aa 0xf4c0c7817302ea 0x243c46d88c90d0a 0x64c04d86eb1166)) (q (w 0x36e44bf41938d5a 0x68e2fa89bb06c2 0x24aa0c6c18d1265 0x67c3e641b18136) (w 0xafc20482dd123e 0xf643848bc108ce 0x58c0b580fb07d2 0x14d420380c701aa))))) (q (q (q (q (w 0x109438e41638a62 0xd544e0416b8812 0x9243378b3d146e 0x17d42e987cd0ac6) (w 0xa32119c6ad1606 0x150c30386250af2 0x67c25c85690cbe 0x81c102844704fe)) (q (w 0x13bc5f980370062 0x247c0b185f50d5a 0x14b458183610466 0x1ab406380d5143a) (w 0x24ac49780d3080e 0x58e0b484e10276 0x5a623380fb1981 0x8d629a85310812))) (q (q (w 0x1db43e284f702c5 0x21dc4c488810f2e 0x310c43f87e510ea 0x24cc5b5804b031a) (w 0x213c40b8e0482c7 0x2e7c2f88b7906d6 0x20a461782b905ca 0x23520c6c1a709ca)) (q (w 0x5a212cc9091706 0x9640b4c5350a62 0x2cda12dc52d081e 0x4ec12d88391312) (w 0x96e621887709ee 0x63212ec0310409 0x21dc4c4883904b6 0x12c62188810f2e)))) (q (q (q (w 0xdc12e425f89ee 0x58c12f893284bb 0x30fc0b683ea82c7 0x2fb4410852506d6) (w 0x11e40b6c78b0f12 0x97e27284e70572 0x111c16d8ddd098d 0x1fe40b5804904ba)) (q (w 0x1e2c3c38a411982 0x98606380d508ce 0xfac1f682950309 0x9960d082db17da) (w 0xdfc23783cf0121 0x63c0a986c70266 0x67c12e8bf28123 0xa36495891f0f9a))) (q (q (w 0x98414ec4070812 0x1122130c0c701aa 0x2b72152c4371bc6 0x10642b281c50722) (w 0xa94146891f0ba6 0x17d40c780910cea 0x242449588c311aa 0x12c2968b6b0d12)) (q (w 0x1f94440876d05a6 0x2624270851f10fe 0x22b427b8c4310ee 0x13846fa847108ea) (w 0x21fc3f2876d04c2 0x35406980c10a6e 0x14bc299825f018e 0x21dc4c481630096)))))))) (q (q (q (q (q (q (q (w 0x310c44087c50f2e 0x24649784f716d6 0x97e2338b9f0695 0x97406a80c707b2) (w 0x14cc04881a7031a 0x12c27b81630a5e 0x262444087970eda 0x24662188771072)) (q (w 0x2e940b1c1a31255 0x26c49f418d880e 0x147c0c681a3926e 0x2e9429684e509ce) (w 0x26543428728831b 0x234404a85f51686 0x252130c9151256 0x24ac48a891f0466))) (q (q (w 0x34c2968261046a 0x2472130cba5080e 0x147c0d84095812a 0x14b4497826109c2) (w 0x6345d280d3012a 0x6c637c8914831b 0x147c203892f02c6 0x132a0b1c4e509ce)) (q (w 0x24ac48a88c30bea 0x33445c488c684c3 0x67c2b485430a92 0x17d42338cc104ba) (w 0x101c069892b122a 0x98428f84e1053a 0x31c06a80d30362 0x14bc2998163125e)))) (q (q (q (w 0x58e50e818d0a6e 0xb043fb87031099 0x139c1708b9f0826 0x2520c6c1a709ca) (w 0x6340698ba504b6 0x2440b181a704ba 0x20e402588750eda 0x22043cb88771312)) (q (w 0x25627b8b6b1886 0x254297853304bd 0x69c12e818d1982 0x2dac27b809102c6) (w 0x22043cb876d0096 0x21d443b88391312 0x5941f540919886 0x5b41b588890a72))) (q (q (w 0x11e43c388271bea 0x13942738c2f0572 0x192a04ac2971bf6 0x29040b1c47308f6) (w 0x3546fd823502cb 0x11fc6eb416d8a62 0x5b4270818d9bea 0x5b60698dfb0a62)) (q (w 0x26d212cc2591265 0x3354315864306fe 0x63c37381750c0e 0x235435683d30d0a) (w 0x22b449989091186 0x11ba12dc0d30c72 0x14a43738175096a 0x23541e98685031e))))) (q (q (q (q (w 0x22b449989091186 0x142412c825b0d6e 0x96e06982970a5a 0x14e441381630f0d) (w 0x96e14b8dfb04b6 0x6366fd850b0319 0x5b40c6825b09c1 0xfaa12dc0d3052e)) (q (w 0x1b4423d8b4f06d2 0xa5c6fd8c710c96 0x3304132825c84bf 0x986233878b0ea2) (w 0x1384297825f08e6 0x34c0b6818d04b6 0x13dc14b8dfb012a 0x1db43e2804b16d6))) (q (q (w 0x21dc4c488810f2e 0x244621887d0716 0x1a141e08b62812b 0x97e485891704b7) (w 0x24ca146c2d510d5 0x2d0a14ec9150dda 0x24cc4848685190a 0x254025852d053a)) (q (w 0xb560248446854b 0xb5e0d0836f05c9 0x206418386011691 0x9d40f98b310d0e) (w 0xefc18181750082 0x24ac46a891b0632 0x147c48a88ad1212 0x14b45b584f709ca)))) (q (q (q (w 0x25462188771312 0x106152804b0a6e 0x21ac14286a71a7d 0xdc0d082d9040e) (w 0x119c660825d0092 0x14cc2978a411a4e 0x22720f9c0c701aa 0x242448d8319199a)) (q (w 0x11ec32582758532 0x30429b81f308e6 0x138413a818c83e7 0x34c48a88ad03e6) (w 0x13dc34480410182 0x2624440876d16d6 0x21f41c5887510ee 0x12c29b80951886))) (q (q (w 0xf62020c091054a 0xb842098cb30582 0x69c27284e71052 0xb0429a8bf28123) (w 0x139c17080910826 0xafc0544091834e 0x103c0b48bf2812b 0x20e404880c701aa)) (q (w 0x9743cb88771312 0x310c440876d034e 0x142c292416989ee 0x5a427081f3973e) (w 0x2440698cc1104a 0x13dc02081a704ba 0x1e5c3b6804b16d6 0x21dc41c89891102)))))) (q (q (q (q (q (w 0x3e437e40419886 0x24623c85251036 0x21ac250857f0fd5 0x1fcc0438467039a) (w 0x2ac1ec8a1f19a6 0xd9c07c80070e12 0x21d40ae8a1d0f46 0xaf416f8c2f01fe)) (q (w 0x13dc27284e708f2 0x26cc0d088771312 0x24462188810f2e 0x262427284e7185e) (w 0x22043cb815d10ee 0x21e27b8c4301fe 0x2741cb80a1088d 0x14e43fa849b0932))) (q (q (w 0x21ac13285111056 0x27c0d081070fd2 0x1db43d187c501fa 0x21fc3f288771312) (w 0x1c2466080d310ea 0x31c37e87490e06 0x13dc15e80ff010e 0x310c440879702ba)) (q (w 0x15fc13386188123 0x35dc3f581d11b12 0x118c2888e1110d6 0x216c15e8a1d08ca) (w 0x21ac1a687f48143 0x2874525857f0fd2 0x4ac4354169857a 0x7440fd87e905ba)))) (q (q (q (w 0x128404e844702d2 0xaf429c849b0932 0x159c49c412b9056 0xb740cf829d0dc6) (w 0x181c30583b31a3a 0x36242f3857f072a 0x150c3f5856d03a2 0x21ac31c84371aee)) (q (w 0x118c28880a11c22 0x2874296812b08ca 0x1edc3848cc101a6 0x3f420380c7000e) (w 0x1a9c3bf40a1857a 0x68416d894f074e 0x1b442bf4169857a 0x8f2132c1d11b12))) (q (q (w 0xd1c1b8821f0112 0x87e13287e910d6 0x1024239816905ba 0x14bc299812908ce) (w 0x3f40c380a10fa2 0x330406982bd143a 0x1d0c37e87a90e92 0x31c3808723000e)) (q (w 0x34c07e812a8143 0x87a095c0c71982 0x5a416e84ef0886 0x4ac29b81870252) (w 0x142c2928e0508ea 0x1a2404880a109c2 0x2624395876d0f46 0x21fc3f28a1d10ee))))) (q (q (q (q (w 0x330441280d310ea 0x1d0c37e87a90e92 0x31c3808723000e 0x1e5c0ae804b010e) (w 0x310c15e80ff1102 0x21e5b5804109ee 0x492041c083122d 0x8f403c8e0903fa)) (q (w 0x1bf43c1871f0986 0x1ab435586e08123 0x131414c86428143 0x5dc04480910c82) (w 0xaf40d3863d039a 0x103c3808723143a 0x1bf43a481870816 0x69c0528a4e8123))) (q (q (w 0x21ac2a78090814b 0x216c3fe84670a22 0xaf420580a5081e 0x1e40b383708123) (w 0x126425184a1047a 0x61c05281cd0122 0xaf4205840f01fa 0x1c7c66080d3034e)) (q (w 0x1bf43d487830e92 0x14bc6e44079818e 0x138420780790123 0x209406981a703e6) (w 0x1c24381809f1982 0x69c4d982dd018e 0xaf40ae80ff010e 0x12c5b584f70082)))) (q (q (q (w 0x1e5c3b687a310ea 0x20e44c488810e56 0x310c43e838b10ee 0x152430e8d868083) (w 0xf0437040798d06 0x12422240878d0a 0x7442bf409f884a 0x49605b83d8814b)) (q (w 0x2472094c17b0201 0x23d448288a90f56 0x4ac1da88ac8257 0x4ac29b81008257) (w 0x147c292814d0252 0x1e2441087870e5e 0xd3c1a182050396 0x7c00b80190efa))) (q (q (w 0x1e2c23381250006 0x22043a2876d0576 0x13942738479185e 0x13dc62188771312) (w 0x5c3af88be824b 0x4045f98733003e 0x128429a8579016e 0x287433481250936)) (q (w 0x262427388810eda 0x2de27b8c4310ee 0xb52092c755067d 0x1e2c20a849b0932) (w 0x412e81250f9e 0x30bc23c80b7000a 0x26243f284e509ce 0x220443b887f0eda))))))) (q (q (q (q (q (q (w 0x23e2002c4f71886 0x2de48489151736 0x14cc29a829d04b1 0x2dac00241258a5a) (w 0x1666e80410096 0xa2c5e081231755 0x22fc1028209039e 0xf6400f80170032)) (q (w 0x209c29c817b01ee 0x1e1c2338df50ec2 0x632091c4790f16 0x14b43b78193052e) (w 0xc4c58e41298a3e 0x349433d88b71222 0x24ca04dc09b0346 0x24ac638809b0276))) (q (q (w 0x48c24c84a111f2 0x19ea04dc51f0a5a 0x48e1898d25163a 0x57614a81811bfd) (w 0x3a001c0030201 0xc4c0ca806700be 0x242428188d5113a 0x10434488f9115a)) (q (w 0x290421b8df502ba 0x1cbc00183d90162 0x13dc29b878b0f0e 0x2dac025853308ce) (w 0x1824383400388f2 0xc04d40678d9a 0x1d143b6804116d6 0x30bc43e838b1102)))) (q (q (q (w 0x262427284e70096 0xe27b8c4310ee 0x1ecc20a87cf0ea9 0x12640188037088e) (w 0x1eca04dc0010936 0x29043aa8049006e 0x6000809b0f16 0x23cc47a83c11685)) (q (w 0x274448241019206 0x19cc14e8101058e 0x8140e5812b0cee 0x3dc1ec801f002e) (w 0x2462080c52d0a72 0x48e45489170246 0xc3c2008c270809 0x48c1c18a8b1236))) (q (q (w 0x4ae0d8892e8247 0x48e47c89090246 0x8841a080770299 0x2d433286d5075e) (w 0x1ecc2bc818b039e 0x110421c84c11c1a 0x2c409180671a76 0x28743a283d91482)) (q (w 0x1d5443e838b12b2 0x1d2c3c587b90ec2 0x14dc09c87810e3e 0x37d43c388270202) (w 0x1f9423c800108ce 0x30bc272851f10ea 0x13dc43b898909ce 0x310c43f88810eda))))) (q (q (q (q (w 0x2d648d88ac80ef 0x245447c890916d2 0x7c00b820904fe 0x209c080853700ee) (w 0x11e400084670f0e 0x30bc272851f0fca 0x13dc43b898909ce 0x310c43f88810eda)) (q (w 0x139423c80010006 0x21dc4c484e7185e 0x1db4002887f0fca 0x12c0208c431102) (w 0xed2002c4f716d6 0x24542bf88ad0396 0x128429988f90f4a 0x400180050936))) (q (q (w 0x139c617851f08f2 0x262450e87e509ca 0x21dc43a887f0eda 0x2dac27b8c431102) (w 0x2ee2001c0410096 0x166fa80c501f6 0x14b403bc15f1265 0x148c0c641018a3e)) (q (w 0x40414b80050247 0x21f41c5850b0a6a 0x50c41640059886 0xa5c09481018296) (w 0x14b447c800500ee 0x147c621887d0716 0x14d40008a3a800b 0x1de00e80b30a62)))) (q (q (q (w 0x2f1c45983131bd1 0x243a094c13b058e 0x4a448589070466 0x1dc20489330276) (w 0x4a620380c10a5a 0x4a414b816300ed 0x1f94440876d11f2 0x138443e838b10fe)) (q (w 0x310c43b8989000a 0x745f9400589ee 0x24cc3bd88ac80ef 0x16002812991f2) (w 0x23cc47a86ad010d 0x37bc48e40879206 0x21c5e489051152 0x3042968005053a))) (q (q (w 0x40598076800b 0x30240b280778812 0x1384080818c810f 0x158a043c297010e) (w 0x19bc2b141018cea 0x17d42e9870f02c7 0x24ac497891f0626 0x30427b8077115a)) (q (w 0x21fc3f288810eda 0x14bc29b86cb1886 0x1de484840707be 0x9740b2c0c51771) (w 0x2d4417788c3033e 0x30416388ad0626 0x13dc03b84e11212 0x21dc4c488810eda)))))) (q (q (q (q (q (w 0x23e400285331886 0x22043b684f7010e 0x21fc3f288771312 0x14dc621887d0716) (w 0x376c00285330a5e 0xc020804b16d6 0x24ac33d892e8007 0x158a002c6ad0276)) (q (w 0x15242fa80778b7a 0x1449c893d127e 0x21c14b8dfa810f 0x34ac24d84a1014a) (w 0xa5c70d8bc0810f 0x7c00b82090516 0x1e2c233885907b2 0x28bc07c85330002))) (q (q (w 0x2874440876d010e 0x21fc3f2887512b2 0x21e203887d0716 0x59e499897b1229) (w 0x1b0448b85f51231 0xbe4102416993a2 0x21ac1ec801f002e 0x8120bbc7eb01f2)) (q (w 0x3e41ec801f002e 0xa3c0958168830f 0x34fc00f80170412 0x3e435186a707b2) (w 0x61c0e681d102ee 0x14cc000878b08ce 0x1db447c808702ce 0x21fc3f288751102)))) (q (q (q (w 0x139c23c851f185e 0x21dc4c484f709ca 0x35a000c0fd1886 0x21e14b8c091c06) (w 0x1c02095c0130891 0x18040e2416781fe 0x5de02088f882d3 0x4ec4978bc50d65)) (q (w 0x21ac17b80868327 0x68e05987e9000a 0x181c3348b990dc5 0x7160e880a50afa) (w 0x41c325823b0405 0x4ec3348441052e 0x7440e2857d0f66 0x14642b44107803a))) (q (q (w 0xb0c17c85ff1782 0x24b4435852b0a92 0x24ac08387e90346 0x1e8c3e2804b0a5a) (w 0xe2c50e88810eda 0x1c241ec840710fa 0x1d4c0208d350272 0x13dc07f80b30dfa)) (q (w 0x745b58c4310ea 0x2cc07f8c071266 0x118c284851109de 0x59a083c01d0096) (w 0x41c29c882701f2 0x45a083c01d0096 0x2354281889d032a 0x68e0238053115a))))) (q (q (q (q (w 0x2cc60384371a5a 0x41c04dc4610136 0x1db427b8689003a 0x1f9443a89491102) (w 0x40608c4310fe 0x12c020800301fa 0x48c695410796d6 0x24ca091c50b052e)) (q (w 0x3446064005800a 0x14e4091882702ce 0x142c28f887d0716 0x21dc4c484e10166) (w 0x462184f701fa 0x128463880048247 0x138428f81230932 0x21dc4c484f7020e))) (q (q (w 0xc621887d0716 0x160bb804b0082 0x380c140828b1c3d 0x34d404387030e12) (w 0x740b3885301fe 0x25643b687c509ee 0x22041cf80f910ea 0xfb2083cc43145e)) (q (w 0xfb2091c14b0286 0x8945ab874f030a 0x21543d3886b0d4e 0xa04145829505f2) (w 0x4c00d8c09040a 0x3fc04381231a6a 0x3e4517810709c2 0x1f1427b8533073e)))) (q (q (q (w 0x21dc4c488810eda 0x4621887512b2 0x104001800501fa 0x1eca002cb6b0096) (w 0x21ac21b82f90346 0x14e42318511180e 0x1bf441387e90ea6 0x2cc07f816707b2)) (q (w 0x287429684ef038a 0x304499829d003a 0x7406089490136 0x23fc2a48076810f) (w 0x1de47d88fd12b6 0x28448a897b1541 0x147c499829d0a5a 0x407e808709c2))) (q (q (w 0x1e8c3b6887f0fca 0xd402588751102 0x310c43b89890d12 0x10400284f70006) (w 0x13bc0e2408783ee 0x14b414e8933010e 0x21d450e88810f46 0x12c00180051886)) (q (w 0x11d4095408783ee 0x302413f81bc8137 0x2cc07f8bb91a6a 0x3f4440876d0d12) (w 0x10400080c1000a 0x12c0438533006a 0x310c43b898909c2 0x28627b81f70006))))))))) (q (q (q (q (q (q (q (w 0x192c03382c30eb9 0x2df414141078c82 0x50e3818b8703fa 0x95c1418231047d) (w 0xbe443586a7131e 0x1c0c69781430f66 0x1bf43a980070e86 0x38240a0824082ef)) (q (w 0x7340fd80890eee 0x21ac35386cf05fa 0x1c24395876d0f46 0x67c5c680828283) (w 0x68e15d82f90406 0x2240a780a70315 0x81c4a781cd046e 0x504353898f0412))) (q (q (w 0x41c0bb81a310d6 0x11cc204847b08fa 0x1d143b687a308ce 0x137c20380c10e56) (w 0x1d0c384870307b2 0x1e00e80b3000e 0x119c239847b020d 0x1d2c3f4800700ee)) (q (w 0xf6438187090e46 0x2cc07f8d3502ce 0x22040508407003a 0x310c43e838b10ea) (w 0x10400180fd0002 0x14cc2978005006a 0x1e0fb804b010e 0x13bc17e86d10149)))) (q (q (q (w 0x20c1c182f10576 0x50c0838203033e 0x119c239840908f6 0x304002887d0716) (w 0x101c04385330a5e 0x1ecc3848703030e 0x287407f86fd0ea6 0x7443d180f910ea)) (q (w 0x104000801d000e 0x22043b680350096 0x23e40fb80031886 0x367a002c1f70082) (w 0x3fc00284e1176a 0x14cc00381d101f2 0x12c27b8001010e 0x22043b680350082))) (q (q (w 0xc62188771312 0xb0c111400183ee 0x240c07288fc8007 0x1f1a002c8cf11ea) (w 0x2cc5f940078586 0x20e0cd88c280ef 0x2452043c2970c95 0x22645688f90702)) (q (w 0x160a050cb1314a5 0x1db412b8773039a 0x3963818c691102 0x3040fb80411b4d) (w 0x310c43b898909ca 0x7446d2410789ee 0xa7457d4141943a 0x1445680b5064a))))) (q (q (q (q (w 0x14b40fb8141122a 0x13dc63488750a9a 0x14d429887ec800b 0x1c0a002c40f000a) (w 0x104c07c800501fe 0x31a443b898909c2 0x104083800109ee 0x160fb80350096)) (q (w 0x1429785331b15 0x1384209840f01f2 0x41c63488771312 0x40fb804b09ee) (w 0x7dc02081f9000b 0x2da40148b58820f 0x2d45e48909016e 0x41c29b891511f2))) (q (q (w 0x7dc0258041006a 0x139a0a0c0010a9a 0x6a45bf414f82ca 0x15145e78dc7174e) (w 0x287443b88391312 0x427b8c6910ea 0x5de07c870282cf 0x5940c5c4e70826)) (q (w 0x22429187ed01fe 0x147c2a680350082 0x21dc4c480050a16 0x427b814118d2) (w 0x7dc02581070a66 0x12441288604800b 0xe3c0ac89790d8e 0x2c4c51f40898d5a)))) (q (q (q (w 0x26f4176810794a6 0xb1c18986850d5a 0x68e48481419266 0x12c2968035115a) (w 0x21dc4c484e50182 0x23e427b81f71886 0x22b20dec1f70082 0x22720f9c1f7006a)) (q (w 0x21940ae8115032a 0xb1c5a883131186 0x7e60fb890911aa 0x14cc3c585370a9a) (w 0x6f429784e1081e 0x262427b84e50182 0x40028c4310ee 0x23e40f981f70096))) (q (q (w 0x1ce20dec1f70082 0x230c497817b052e 0xb1c5a88313178e 0x13dc48489330252) (w 0x12c29688ad000a 0x23e40fb80350082 0x1bea094c1f70082 0x8ac36286c70bf6)) (q (w 0xf3c1e4851b147e 0x654045817502e2 0x36c071889d001e 0x148c3c581f902ba) (w 0x242446a8b511186 0x1b2c28f83df0d12 0x153429684f703e6 0x14dc0de850b0002)))))) (q (q (q (q (q (w 0x4a40fb804b0a66 0x7dc02088f9000a 0x57607e8d2a8253 0x12642508c710325) (w 0x3f469588d50327 0x12c2968167125a 0x103c094887d0716 0x310c43b898909c2)) (q (w 0x23e400084f7000a 0x6f649981f70082 0x216c3218dc70c35 0x1ddc3bc85e90e12) (w 0xa5c1b0836d0d8e 0x371c5c38d8e83e7 0x190c51f89b483f3 0x1a0c37386070c56))) (q (q (w 0x20b40c081f9125a 0xe541ce839703e6 0x24cc35682971c06 0x371c0ff81c483e7) (w 0x1acc51f892d04aa 0x4ec5e28979038b 0x7ce49981f3125e 0x160c0fcc7091bed)) (q (w 0x3920fec1d11b8e 0x190c2aa85ed04ba 0x24b434186e70c0e 0xe541ce839703fa) (w 0x2652072c2971c06 0x24bc09d8bc5038a 0x7cc295848f01ca 0x235469a8139018a)))) (q (q (q (w 0x6f423285090a62 0x10447c89330d5a 0x1f14025852d006a 0x2874440876d0f46) (w 0x4a443e838b10ea 0x13842098a6109ca 0x1462188771312 0x39600084f703ee)) (q (w 0x226070818f0111 0x230c29181931a55 0x147c29688d50112 0x4a2044c9330a16) (w 0x224496419381fa 0x59c0c988ad11f2 0x10401a80e50a16 0xe2c000854d0096))) (q (q (w 0x7dc0028c4310fa 0x103c6c540358252 0x14cc29780010826 0x7dc01a80f90096) (w 0x6c5cf40898252 0x139c0918df51a6a 0x14cc1cf808909c2 0x20e409480350a5e)) (q (w 0x220443b87c51312 0x12c27b80051886 0x600081f70082 0x2fc4270840f1845) (w 0x1264221400589ee 0x3fc660401b8936 0x1061dd8400806b 0xeea025c1051185))))) (q (q (q (q (w 0x22620084050556 0x20a072c0fd1199 0x2422094c8f901a6 0x17dc2b5416781fa) (w 0x220a0c9c5d5036a 0x19dc37041bd87a6 0x71634283d3130e 0x261c62c809302e9)) (q (w 0x24e3428d0907a6 0x1fac0ea860b0afd 0x118c29c41759aee 0xddc46741f388c2) (w 0x1bb40258b071176 0xc8c07880c90182 0xdcc29688ad11f2 0x7fe06788ac83fb))) (q (q (w 0xff20fecbf903fa 0x24ca10fc3b9134e 0xe2c32141fd83fa 0x207416489a68443) (w 0x88e1c182f305da 0x239a112c2b31395 0x269c20142318002 0xe1c1bc83bb0467)) (q (w 0x4a411ec6ed0112 0xe0c3768224847f 0x18cc2c08214844b 0x89c15581b30a3a) (w 0x89459986050dba 0x123c086852b08da 0x88c5ba80e10112 0x1bb4356838312f6)))) (q (q (q (w 0x3045fc4089865e 0x2e5c4d389de821b 0x1bb41c1808906ea 0xcbc11f4089865e) (w 0x13dc1188089142a 0x8720fec1fd0a5a 0x88e1978c61036a 0x101420083b7134d)) (q (w 0x2cc44d38ab8847f 0x24ca12bc23f06f2 0x2f8452e41fd83fa 0x28fc1ea8c3284cf) (w 0x99c33982ed04eb 0x1562141c6ad178a 0xb241eb42858a8a 0x7f448a428b8ce6))) (q (q (w 0x23cc06788a683fb 0xa565c48cbc851f 0xa660dc85db1809 0xa76189831106e5) (w 0xfaa152c5c318d5 0xace16e8b6f045e 0x15fc0c288790c31 0x8bc11d82fb105a)) (q (w 0xaf416e8b6f0566 0xd8c1b487768587 0xbc66ab88ac85ab 0xbde2ea85f50ad5) (w 0x30465189bd020d 0x22dc356868517f2 0x41e14e82c706e6 0x30406489f91185))))))) (q (q (q (q (q (q (w 0x310c43b898909ca 0x13dc556829d020e 0xa6c44e41078a5a 0x23544978ce91bf6) (w 0x1bac5e2826685f3 0x235449682f90d06 0x24ba17dc52d0d5a 0xbec49942838506)) (q (w 0x126c25085350786 0x21f41c58875143a 0x4ec14142fb9886 0x20b40a380a285fb) (w 0xbf44e9829b0132 0x1cb46748179113a 0xca4060868911aa 0x1bf4392871900ba))) (q (q (w 0x2cc69a80ff0e06 0x1cac08182d30002 0x235204ccc431102 0x26449940a38506) (w 0x68c17d815d0a62 0x8c40fe852d0182 0x41c205840f0826 0x138204cc4f7142a)) (q (w 0x26627b80991926 0xa2c0a3c3d51685 0x30ec1778a3f0ce6 0x1af42b4415d8372) (w 0x6e461d815d161e 0x24cc1ef892b0652 0x101c060852d0462 0x21dc4c484e509c2)))) (q (q (q (w 0x7f427b80991886 0x1a140504099820e 0x4340a040a18d5a 0x26629681070132) (w 0x22ec44f80d31149 0x23ec06788ae820f 0x262417884e4821b 0x2640a0cc4310ee)) (q (w 0x3874496415d89ee 0x12841e181a3925e 0xa0e09d852d0936 0x14443f785450345) (w 0x14b409d82831a56 0xc3b941a381fa 0xa24149854f03b2 0x12846fd86410786))) (q (q (w 0xa0e50e849b0932 0xa2452582630c85 0xd8c1b48773073a 0x1fbc2a7855105ba) (w 0xaf41418d2b0a22 0x28743cb80010346 0x1c0c43e838b10ea 0x1d8401a882b03e6)) (q (w 0x138400e80ff0e12 0x21dc4c484e5018e 0x242415e80fd09ee 0x7f462188810f46) (w 0x68e04c88f91256 0x15a141c0d31185 0x37ec696828b8536 0x23e217dc00109ee))))) (q (q (q (q (w 0x282446142fd8132 0x64c0b182668633 0x4ec49785f50baa 0xda43b941638d5a) (w 0x1fac0ba82c306c6 0x34ac28887ef09de 0x1f1443b800105f6 0x21d450e89490f2e)) (q (w 0x21f41c5887f0fca 0x7cc381885b01a6 0xaf407e80351056 0x1bf43a487191102) (w 0x13dc62180ff0e12 0x58c46a4175818e 0x301c118817502c7 0x31c41580fd03e6))) (q (q (w 0x153417e803501fe 0x101c29689090346 0x262427284e1003a 0x13dc0fe8c4310ee) (w 0x576499815d0206 0x1b220a0c4f70281 0xdfc2fd89eb1ad2 0x24bc46183cb0c46)) (q (w 0x139406983d10276 0x23e462188771312 0x13dc09d8a371686 0x14b404c815d0d0a) (w 0xc6404988d482eb 0xda44df4093863a 0xe640b6882d081e 0x22744e9829b050e)))) (q (q (q (w 0x22043e281790332 0x21f41c588771312 0x34c46184f70d16 0x1cc08a85310a6a) (w 0xc740498235123e 0x304296800111ce 0x262427082fd01a6 0x5d43458bf910ee)) (q (w 0x2640fe84f70282 0x25e2049c93302ba 0x28fa04cc6eb04ea 0x3d445640a18142) (w 0x57639688e68283 0x230c000868901c2 0x28fa0b6caad0632 0x3c0ca808b18ae))) (q (q (w 0x36c071889d0d8e 0x190417c829b0bd2 0x310c43e838b1bf6 0x235404c86ad125e) (w 0x14b400088e703ba 0x148c69584a10932 0x24c285851f02da 0xa9204cc167155a)) (q (w 0x261c46a416d8372 0x64e0d98b2682eb 0x64c6bd838d0141 0xb1c296800111ce) (w 0x273204cc099053a 0x2861e883cb06f6 0x3a04cc09911f1 0x8aa06cc0d901be)))))) (q (q (q (q (q (w 0x5da0d1c2a3055e 0xd417084e7003e 0x1e5c27b80ff057a 0x5de43b89891102) (w 0xb940a483e70319 0x7c092892b0216 0x32846fa8413002e 0x1e5c285851f0a5a)) (q (w 0x139c23c887d0716 0x1cfc43b898901ea 0x52627b86911102 0xdac44482891af1) (w 0x964092813b02fe 0x1e5c39f852d1a56 0x52407886911102 0x2624273847901ea))) (q (q (w 0x22b4178869110ee 0xb4c049850b09ee 0xd8c66c41258132 0x151438182c105be) (w 0x5264c484e70826 0x3354319846d026d 0x89c11481e7059e 0x1bac4c289870dce)) (q (w 0x235412c83d3037a 0x242418e86850d5a 0x245450383c4826f 0x2c8461e892c83bb) (w 0x24bc0af813b0c32 0xa6c0c641f38d5a 0x216c3ad81d703e6 0xa1c07d8cc10e02)))) (q (q (q (w 0x77428f8199113a 0x1f14484831d1186 0xe2c43a8a1d1102 0x139c06380d510fa) (w 0x11e434588771312 0x239c09b85351bea 0x494285852d0002 0x3ee04c84f70126)) (q (w 0x4ec5d38c3d1a61 0x2624356892f02be 0xe440ac415f9072 0x181c44e8a5300f6) (w 0x57c0c686410536 0xe2c27380c101f6 0x1a2c43b887d1312 0x1a14356851f09ee))) (q (q (w 0x37d423c847508fe 0x142c29681370a6a 0xc7446181dd0126 0x494484800111ce) (w 0x8bc1d089be81f7 0xb944168693057e 0x1a2c4408797187e 0x24540bd836b01a6)) (q (w 0x14d407d852304b6 0x14b427b8909026e 0x49404c80930a16 0x139a07dc00111ce) (w 0x14e423c882b1982 0x207a0afc50b1a56 0x57c702882502ee 0x21dc4c484f701fe))))) (q (q (q (q (w 0x14d43f6415f81fa 0x8f407c891b0e06 0x139c48a801f065e 0x34c2918c3f1366) (w 0x21dc3cb898902be 0x1a4407f82bd1102 0x13dc09288e701f6 0x264049850b0002)) (q (w 0x238412d88e28127 0x3ee0dc8d7a8133 0x4961e783c90455 0x24ca0afc5451979) (w 0xc8c48240938126 0x2a3c4c84177853a 0x23cc18b88f483bb 0xaac441417782ee))) (q (q (w 0x1da0f9c3c107fe 0x12c42a041fd81aa 0x220a11acb431362 0x17ec4aa425b8796) (w 0x154409e886a84cf 0x9c451f413d87b2 0x13346b386c30cc6 0x14f423742758bf2)) (q (w 0x189432f42c38a76 0x12141be8a3f0346 0x1ab42fc86c10d86 0xb7c51e813c859f) (w 0xc2a09ec4e705c2 0x1bac13340a18142 0x784047804484cf 0x79c29e8bf6808b)))) (q (q (q (w 0x261c4c281c50cee 0x311a047c68507a6 0x1b220e2cc911bda 0xabc2fd821d0492) (w 0x24aa0f0c6eb0bc2 0x77217cc8f91486 0x242445688f9058e 0x7760a0837302ee)) (q (w 0x23e44848a8f1229 0x2fe40608cf485f7 0x3f448a891b0d12 0xc2e28f897a85fb) (w 0x24520a9c12f02a5 0x44b182fd0616 0x23e40ee82fb0462 0x3c4163817483bb))) (q (q (w 0x2820bac8ad1212 0x5d447c40a18d0a 0xbee14e890882eb 0x5d60a0817511f2) (w 0x282407e80a11211 0x230c19480e11bc2 0xbaa050c68911ce 0xb1c5938193071a)) (w 0xb3c16141938652 0x235409d892f0146 0x147 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8121024553),(1,15238406774648604123174),(2,102763159234223463501250585),(3,1860040526267899959),(4,98966516703367),(5,98966516727957),(13,99135754559057272326660164),(16,8560118009301034123397),(19,108313439240333),(26,224853819301909),(29,1769965786082410525),(30,9076843046387410083975),(31,113263121064073),(32,77380661164111953577476256),(34,7305698876043176247431),(37,106113676853276),(44,11806208974138932330535),(45,435605295643156577260500374449392615211012),(47,7969822189595405721735),(51,1022660578643487147123047915570),(59,1992383481145001558020),(60,1148550411634647206),(65,106113677860892),(67,111225344855152482161532969),(68,9408839382824167743641),(70,71939277553794800009076881),(71,633902377990381051687252336799),(72,224308895670348),(73,69277353574495),(74,27038940069580326877654232629610338278855155957764),(76,9408839369072419717160),(77,6652887869636691537966286678171653),(78,6896266879848707961557100756254724),(79,99135754527523827859398663),(80,9408654713245185409052),(81,77075810217496186222149662),(82,108202919607636518030991401),(84,3300651863962442258184686106010718856999387140),(85,841829453106500179803148173316),(86,62870636590031125970272392),(90,106113676853272),(91,90164248887348),(93,74357276694911356073320595),(94,100067639189659),(101,84628054238689389224984581),(107,15717068780756244143063044),(108,86321931657350),(114,92369580384296),(116,1071984270166769830),(118,1148554810352246968),(125,1031427681043259561),(128,1130533264413204676),(130,106113677893662),(131,98966516727829),(134,1026919681288339477),(143,1121531561642565816),(144,519972560056403840274293151769583954214916),(145,11806335077677747380245),(146,105015642783903),(148,869293694934786069),(149,812120101089506725772176564229),(154,9224371956933029240979),(155,77077212115993795049734174),(157,17249067120),(158,4605566718693419826458755937856513930407591942),(159,47521807626091793741245736918492266502),(160,1245239),(161,421971237936866459912162554896454367887364),(163,9445881518899099721887),(164,38094813540107379111245209867924764605425935089670),(167,102762126158000842552352774),(168,633892100386920383311192031389),(169,549711874266461908909560070291),(174,9150400300063690752040),(175,7261830578286269609536348251029510),(176,123322977801042947962683465),(177,77077470609125249620246558),(178,418877648245268486),(179,1490975),(180,8744788114220317450372),(181,405364103403053074),(182,1040457421158785193),(183,9371842310234642309262),(186,1148501475984212020),(187,55919054701666246970490932),(195,1012724416483326093371608711174),(196,11363649248705133256724),(197,119998431837634012651880454),(198,111225344837133136722001948),(201,1148518522441506969),(209,132503634845865),(212,13134550210374361489413),(216,17248952384),(222,9408668240540165546143),(226,767599902270307288603477598261),(227,75264044833085625088704680),(238,9408406997672353333300),(240,631422265933648438730314555528),(249,77380661164111953577566377),(252,250081419057316350360830394372),(254,1992487067235167412230),(255,10200981525),(262,833265998501306502),(271,477901681540696226003005210783),(272,15680241429891399876656),(273,4706086062922787807425692389548168),(274,9408924951217289207977),(280,11275280488),(281,77378373754334915199312032),(282,9445881518898831409310),(286,1148524020200972448),(287,77378373745326616365834400),(288,130870204740245898366582796),(296,8744747577974843482260),(299,9445602261634724995232),(300,1153043558853689374),(301,1148519072331563177),(302,1333122667058069511),(303,9408866420359413891126),(304,239479467456824648349209339765881307273126908797321237),(306,59489240672820323180530519413730222121),(307,140203907580077),(308,130870278536229392593764366),(314,77380476912868189261078709),(316,314470926191642825358326612016),(321,10469416981),(322,13134568226422474448932),(323,1441187618040832017),(325,5354835929459772017678329004998660),(326,15237560097918792671269),(327,819754098428919829),(330,886453928013460644046087569448),(332,69218419646861845674139796),(334,833266548525178984),(338,1040457421158686884),(339,132504104681649),(344,108203546837467422882455593),(345,435612606965040863805064487948814198652934),(348,11363487112520941248532),(353,140202699489439),(354,14351828127814722674706),(360,31435318265738591692029960),(362,1819489987679658030),(363,11363433064927097757716),(376,12080840725),(379,1085493417432391844),(380,824251650474278964),(381,833265444986880054),(384,9408961004756541432034),(385,104465954168998),(396,88520953937948),(425,9371702663459204046949),(428,628940642424331266672850886798),(429,26598766387497142648471569),(430,1153058409375260853),(442,1031430430090764457),(445,103915996954781),(447,12685000861),(450,1062975421308764229),(453,3481969),(476,106115691282591),(477,140200686117036),(481,13208364209916567396422),(485,140200551833772),(491,633902378211913122306214772894),(492,224851335888900),(493,628948804001824279672353259678),(506,77378373745326616365760657),(558,70126110225834137407783044),(563,224306412503116),(581,140751247286460),(582,136901949841589),(594,15237582624165078884425),(603,9445881487560468258997),(617,4868288397835182769117675557847176),(620,72846340749789059542712456),(621,9224480046622554079378),(637,1540300899669893193),(638,1878041181351747609),(650,15495814512753783824410),(654,8560158544446727987336),(709,1031423831812808851),(712,1720444882952626235),(766,633898146676441616215547707565),(777,38387490413869084560539692),(798,7261835529744121302002566739337252),(808,9408947495604309131445),(821,15238848140609112014898),(829,1153058959735431388),(842,9187591057124946780308),(881,1153061708313116862),(882,4624934140076169162931527503552660),(887,1148554810352263352),(888,1148554808674230456),(889,140204444328124),(894,213856219611140),(895,229254349127700),(896,216055242866692),(897,218254266122244),(898,257510268550930178411675828260),(900,222652312633348),(902,229254349127748),(903,76775866208405513500532884),(904,3481897),(905,170980367073350),(906,11843318661460032880688),(907,2793769),(910,27203635175230170374225926),(915,1148522370866495654),(917,3547409),(918,9150400305011962880148),(922,140753327587507),(925,2109588490735310581555671108583432),(926,3514649),(927,3547417),(930,3547421),(931,3547423),(939,3350821),(940,1860053722890428455),(945,3350823),(948,3449129),(949,12544911999784931786840),(950,3547433),(953,217707194990636),(954,128452426897000134244352014),(955,222105241501740),(960,213861052039244),(963,216060075294796),(964,220458121805900),(965,222657145061452),(967,279804976653788186214161260582),(968,3449141),(971,3547445),(972,2548009),(974,3137847),(976,3449175),(977,3547447),(983,17531416866987303042596868),(989,869295344739147911),(994,3547457),(998,1085493417768157348),(1002,8377442341600580230058788558094342),(1003,30830929165428868883472390),(1004,3318087),(1008,3023177),(1009,3481929),(1010,3514697),(1012,224307217989731),(1014,217709342736460),(1015,229256362475570),(1016,4686022487759143813170),(1019,60487095108637490171915278097915912212),(1024,279807698323500489295457026068),(1025,3449173),(1027,32644834507276465109278756),(1029,227055460089926),(1031,210562785673286),(1033,3514711),(1036,1040435979876753580),(1041,9408870908021760762016),(1044,881506399244266231986032812052),(1046,4464580475937112850464),(1047,107598382910851808959569961),(1048,126034354072493372836585513),(1049,1026930674324283433),(1050,1955584580685928644612),(1052,3416421),(1053,3481957),(1056,10957861432924002099238),(1058,314470019275912684102266372134),(1059,3481959),(1067,762589200042650530363560067078),(1073,99136086627472196929921094),(1077,227057339220018),(1078,8560329705973257527465),(1079,63477898356985087728417829353604030558),(1080,9445858997602831007948),(1081,36573843362459620236214292),(1085,8449437547607555735699),(1090,7969898772228406386757),(1091,38387859281182818901942301),(1093,544992735422611476),(1094,77380661380311127192035504),(1095,3137877),(1096,77380661380311127124476073),(1114,833231906056503320),(1117,98966515687445),(1128,869299739899117598),(1143,833265441161150488),(1165,106113677860894),(1184,8855473083358559150134),(1185,6936804533563372576901),(1186,69823140833611887920095368),(1187,3023205),(1188,3383639),(1189,103669226351078687398985736),(1190,3383607),(1191,421971238504781358268365899946335844483076),(1192,1071984270166614182),(1193,14093884496544566927422),(1195,186923151335444),(1196,3383679),(1197,1067452075250319412),(1198,17249017920),(1199,9187523502580310417472),(1200,75264524646615216928915640),(1201,833250047998459944),(1202,136903761535048),(1203,119307280253000),(1204,119305065267224),(1205,140202498072764),(1206,9445854480807251869865),(1207,77380144655277889709932703),(1208,3468402265406323589140),(1209,9445854491803374813368),(1210,1391648023146627120),(1211,7969682565356599967774),(1212,140203907580092),(1213,140202498072757),(1214,7969822171451248672808),(1216,972846796798476360),(1217,12654961887705280823366),(1218,1148519072331514015),(1219,1148519072331612319),(1220,3416405),(1221,8596867351469420511256),(1222,833201119059836952),(1225,1337598229742911508),(1226,140754603049148),(1227,14093884496543291547703),(1228,1724914395572043824),(1229,855787295844221082),(1230,125352446599271),(1231,7010478906672380321934),(1232,160950945671151468505186172948),(1233,837769048171552933),(1234,1112492474403037332),(1235,106115355779241),(1236,8006697660043565269044),(1237,6825997952931338715164),(1238,1396146124410445839),(1239,8191070527389791625358),(1240,1153061708850118846),(1241,1387138925356941332),(1243,59152937982236026147248892085931458596),(1244,3023207),(1245,1153054011127726268),(1246,828761849185280148),(1247,3320765255823988736044),(1249,1153058408301527223),(1250,846777897163399315),(1251,140204444467390),(1252,1121531560635736217),(1255,77380661380311127191584943),(1256,1153058958325850293),(1257,36574175475913290428973073),(1258,20737630296),(1259,4464508412845046923284),(1260,70124745022643199228035236),(1261,855785096552456327),(1262,8855464075059792781364),(1264,9372026978707803414633),(1265,8855464076159304409142),(1266,1153042463503818926),(1267,105015844151461),(1268,3416373),(1269,1153054009516851357),(1270,2793781),(1271,1535756613347213332),(1272,3246933230887956152340),(1273,3246933231987669106708),(1274,2924885),(1275,31435797993684394429415444),(1276,828762948898103444),(1277,855785096552505513),(1278,279804976653788186213557207060),(1279,1153061709051396312),(1280,3514709),(1281,140204444549304),(1282,9445854497302006636713),(1283,88521223381056),(1284,88521223381022),(1285,140752253198397),(1287,9371972920119112179817),(1288,1080989268317249641),(1289,1080990362527146085),(1291,8412616116501197168692),(1292,66526359617556),(1293,8120729620),(1294,3383655),(1295,51510160846302823079829717666335080452),(1296,72846340749789059542728840),(1297,7748766889280406216847879559766110),(1298,8855464068462723014696),(1299,8523301086745796616327),(1300,633898146676301985933656662152),(1301,9445602261634255134873),(1302,1121498015665127448),(1304,812119194395110487953636663321),(1305,2576123542324171682469133957726216),(1306,3449161),(1308,38387896201690914952200230),(1309,3320765255821304053764),(1310,11363649242107861958661),(1311,12685058222),(1312,30226466255621554296102916),(1313,1031424932129874068),(1314,31435465907250673673076744),(1315,1044961022799618244),(1316,1044961022799618212),(1317,1396149973036736550),(1318,107598235332395619655786537),(1320,89464680070542517336350758),(1322,11437553318590417379366),(1323,107598124629397786098835497),(1325,19647332235247982129446932),(1326,77380661402821424854696095),(1327,31435871794171488485277716),(1328,1531279404817907785),(1329,8191210155471317229725),(1330,1026930678283411508),(1331,1026930678417629238),(1332,11400574283493642354724),(1333,846777897297813668),(1334,1950092727203282982),(1335,1040433780048076967),(1336,125357747904517),(1337,8449455563656272453805),(1338,1044961022799282245),(1339,1044961022798503973),(1341,1080989261941514281),(1342,1157562008733728868),(1343,141303955308656),(1344,2190757759251544668352068463411268),(1345,2924841),(1346,1121499673590669445),(1347,314470925933212749247080030237),(1348,1387137825643986969),(1349,7121267470699968266386),(1350,1121499673590669476),(1352,1044961022799356068),(1353,102767254987942251570331668),(1354,1720444882952634419),(1355,8560262138230790037573),(1356,9187383865151929393300),(1357,124523528839379409598750790),(1358,1121523316177961144),(1359,1121523314298650777),(1361,9187564047075007660208),(1362,75263048623324056102576276),(1363,6004048852978029620291194046455844),(1364,9187586561773535666329),(1365,1490969),(1366,1491096),(1367,1153058409375654104),(1368,115461676867485037075882078),(1369,17249017982),(1370,1720444884831707167),(1371,1121500773102272665),(1373,2292130184724220264900957787332628),(1374,520002634509147803398029162519399795957785),(1375,89466672372950071207338009),(1376,7748766872050519959116362566647870),(1377,633900866575054781101532160178),(1378,77380439965328049079517365),(1379,846777897163571333),(1380,1153022671824756909),(1381,14093884496544566927454),(1382,2941269),(1383,2941239),(1384,1121523316177813670),(1385,1531279404549349396),(1386,8412562077158187901096),(1387,12581147889262586806310),(1388,9076694401758298259591),(1389,1144046262788087982),(1391,8781695141208258961583),(1392,101167351193639),(1393,279807698323500495343442067494),(1394,15200626083974682902576),(1395,13171484235866900856880),(1396,945894393560867997995703517246),(1398,32644834507279763644121108),(1399,7221171701026411524565569530273860),(1400,6936804533563037032601),(1401,1130506872912519316),(1402,102768140246987116303286340),(1403,1085473625417900192),(1404,8523224525002509770911),(1405,77379665039929774037074080),(1406,75564874335441879278280861),(1407,9076843046387409870919),(1408,1035937876733272169),(1409,1153058959735431356),(1410,1148548762366910654),(1411,9445602261634590703764),(1412,855771900802089055),(1413,1022420481855627428),(1414,812122821762932697843544236040),(1415,1022418282630906004),(1416,1080989263015518249),(1418,9408947495607329104049),(1419,1107986675685302447),(1420,38387453479834795660148768),(1421,15975348768584749056008),(1423,314470925933316339185335017480),(1424,13208364209916567396390),(1425,1040435979876753589),(1426,8191183131675536392351),(1428,815235655193903236),(1429,1612345298226061350),(1430,115460533187336074704035934),(1431,1080994217999442085),(1432,12953559214),(1433,77380366227897947212153013),(1434,9076870068535266418886),(1436,1540287703718494281),(1437,4464508418343209140256),(1439,229254080528404),(1440,31131979875570177766735876),(1441,1153061708849987774),(1442,77379665161529163200766120),(1443,10921224649951651635236),(1445,12101519019901194674201),(1447,4021840617514677665836),(1448,100617461932185),(1449,140750105714781),(1450,140752253845691),(1453,11806208967541191344157),(1454,9187564042126399799464),(1455,14094708658021262041135),(1456,70126110225834137407889544),(1458,106115691372716),(1459,13208440776058035019846),(1460,7121267470701310509086),(1462,111225861386506744800010320),(1463,6247229764068414440926157362839558),(1464,1720444884831576111),(1467,9076843046387410583591),(1469,4132561616003654074417),(1472,9076667380160534036652),(1473,1153061707239055519),(1474,19042574141505591390339090),(1479,10330573020586693566469),(1481,8412584591855373287478),(1482,106115154485396),(1483,140203102052525),(1486,1157525167309062198),(1487,13134550210374026240036),(1489,1720444882952659003),(1490,141295700803648),(1491,107606942200102012205072461),(1492,1612355193965158407),(1494,140754267373677),(1495,30225949715258441121996806),(1497,77380366173832761182691496),(1499,89464348029139843910148101),(1500,3431445694425239535622),(1501,196269000294468),(1502,1720444884026376251),(1503,995384038536683655),(1504,1819489987478298665),(1505,74357830281905344559374511),(1508,106115019997238),(1509,1062970470016843933),(1510,13245230645675735433224),(1512,633899657944396606092508446908),(1513,1153054011127464123),(1514,9076883578782177681577),(1515,9445858998149767930030),(1516,140204444582076),(1517,609136019352261012153051709574),(1518,15532901661179784798246),(1519,633902378359608698477062373582),(1520,77380661420849022000029855),(1521,9408960999255694549160),(1522,1148554810352271576),(1523,1144046262788169902),(1524,8412548563055132721192),(1525,11437445232199360462895),(1526,1819524072808636460),(1527,121504155762756),(1529,1992383481144800231428),(1530,6936791021115223023769),(1532,66527433555988),(1533,1153061708312797356),(1534,1148550411634352305),(1535,1121531563320475832),(1536,14093884491596093440062),(1537,633897844075997771393242734740),(1539,30225949719762040749342724),(1540,10920940892388331790341),(1541,75566313325597016058142879),(1543,1153058409375654072),(1544,1121526065091354693),(1545,9187302805307445731481),(1546,1062977070912282788),(1547,1121531563320582328),(1548,1035953266741813289),(1549,1121526065091354820),(1550,1860043277731438630),(1551,1153058409308528824),(1552,27447730180),(1554,3800484191129942917140),(1556,13577744952702140219440),(1557,111225344864159681416273937),(1558,13134590746619634556964),(1560,3246933234736448290836),(1562,74357719601440902302261449),(1563,9408884439714182586569),(1564,8449455563656138137748),(1565,8449455562006065258644),(1566,9445881521099398504670),(1567,1387144422915194909),(1568,7969862727490012913812),(1569,25233924200),(1570,8449478083853298245780),(1571,140203907670206),(1573,1148553161084362911),(1574,226505301458964),(1575,8117414155483744403489),(1576,9187325324955051303060),(1577,4501446939737518915604),(1578,9187347846801680384148),(1580,6789163014883583885457),(1581,186931808337940),(1582,1153058409308528856),(1583,70124818773587398310961287),(1585,1878068121399910453),(1586,534848433545741433865466085508),(1589,1044962122512498852),(1590,11806488200064943972400),(1591,9187586561223779877033),(1592,111225344864159681416273961),(1593,564565947324812474809859645588),(1594,9445854497302006735029),(1595,1148550411500036253),(1596,77380661380308926490812592),(1597,1062977070777794597),(1598,70126147029243144514740388),(1599,1121523865061089433),(1600,10921224649951651635208),(1601,7969898764533436194951),(1603,140203907653852),(1604,13208620915095327490118),(1605,140204444418232),(1606,881490688447486558743294615620),(1607,1121531563320606904),(1610,1040432681274720425),(1611,1121531563320598712),(1612,1121522214787014809),(1613,74357498236005667636035718),(1614,905316443633033348),(1615,7969898764534040232089),(1617,846777347407683732),(1618,51509674085803495879067913687473897476),(1619,1144046262788145329),(1620,8449455565305607004329),(1621,8892371076208741654664),(1622,8523251547150365376678),(1623,9408911461862038323398),(1624,31435871794173687508795433),(1625,1837528577726980174),(1626,9408924972660920205478),(1627,887308094182588581),(1628,71335183677961894706446504),(1630,7261830578286269596025549368918022),(1631,1040457421293019305),(1632,224853684822022),(1633,1080990362527146057),(1634,210015244632155),(1635,1153058958325833902),(1636,762589200042650530362150666244),(1637,6789217068525815013509),(1639,762599174271021216754804391942),(1640,1153051262214217885),(1641,2140070035821533741060),(1643,12027736547755672788998),(1645,13577312604388730724423),(1647,1044961022799421613),(1648,77378373754336013704224921),(1649,13208413752811003355174),(1650,2531949035390653883623091482099290592510297911839886032900),(1651,130305551278212),(1652,6678482550441326575761),(1653,84628054310746983263010821),(1654,6789163015433339699335),(1655,1148554810352263394),(1656,1121523865061089449),(1657,89767428043307229095829545),(1658,9150413815810844991636),(1659,1607840598483206217),(1660,2941237),(1661,1878070870179274802),(1662,75564874335441879613825181),(1663,169880721227796),(1664,1121531561642565785),(1666,112163609419941),(1669,869295345544569001),(1670,3837377681476855341064),(1671,1153058409375260841),(1672,77380476890271016085127188),(1673,1121531563320213673),(1674,1535784104560762918),(1675,71335183677961896854094021),(1676,1153058409979240617),(1677,4259861581899182231492518598154868792179605508),(1679,13208364209916567371849),(1680,1783461190794838047),(1681,13208364209916567396425),(1684,6936839128510041644562192812523524),(1689,1148554810687865054),(1690,247726568686919684),(1691,869295344739205279),(1692,13577312602188096593959),(1694,30830486416546749686530052),(1695,4685900878472160854060),(1696,122610379243678),(1697,70124486763723117422649479),(1698,1121524411662123108),(1699,75264192533139553281425462),(1700,136905372393641),(1701,30829305680793252013326340),(1702,59485062437019033853993899042019647492),(1704,1121523314298642585),(1705,9076870067985376010409),(1706,75263048690887397167366297),(1708,837770147548962983),(1709,1130504673822081193),(1710,38387564200851427920691238),(1711,59489605721532379004811555042629328966),(1712,77380439978821254500040758),(1713,1720444884026515518),(1714,136905774579814),(1717,14832746653),(1719,122610379243724),(1720,1153051260670673052),(1721,8781690621112601616550),(1722,71939646596761015184359593),(1725,846777347407683748),(1726,1918587497650908610564),(1727,1121500773102223529),(1728,27203708962205362278154244),(1729,1121528812863422647),(1730,1071983720276615337),(1732,11437445230550093045801),(1734,4464580490782398914585),(1736,38387195256937462955900969),(1737,1040435979809603750),(1738,1062977070778040357),(1739,71335183677961894102401192),(1740,6789163015433608175749),(1741,188029843783768),(1742,846828064673895681848946450520),(1743,230280423279132698003074236420),(1744,13909417040410885677094),(1745,855784545857093785),(1748,1441240395807178800),(1749,1112492474403037348),(1751,123324527485173324740878398),(1752,11806488200064944005168),(1753,3800484193328966434857),(1754,272378244514577812723161440294),(1755,11437733496661043765301),(1756,1387199398966370324),(1757,34156176249234388490338350),(1758,124826276857168574034665513),(1759,38387896287281850478166086),(1760,38387896287281850478166089),(1761,59485062437019034444343754795411193860),(1762,89464348029149190027550728),(1765,107598235323386771133341701),(1766,1720444884026400827),(1767,1540282755513458767),(1769,13221437460),(1770,123622995628631812970061844),(1772,108203546837467972772610086),(1781,9150485881651220127880),(1784,7646720986943718622820370191810564),(1785,69822218406319164579029124),(1786,418884248603820060),(1788,945824576877210056908176080924),(1790,96716463925149483609071637),(1794,191321265004572),(1801,1716580602595712483079160352516826273910212331757895843844),(1808,11363487112520337170452),(1809,402913099869169875388582631721283182804996),(1813,93090719443434730103742484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s801280 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe741cb8b5b0ee5 0x2274051829b13a6 0x574674870302f2 0x138405080c1003a) (w 0x21dc3e2898909ca 0x3fc62188d51102 0x64c48480fd01f2 0x13dc34488e70652)) (q (w 0x23e40ee81750002 0x24ac2098702859f 0xdb461d84e70ee6 0xe5c1f983610296) (w 0x22744e9829b073a 0x57467480a302f2 0x1f1419484f70d12 0x310c43b89891102))) (q (q (w 0x447381931212 0x176c63e40a391aa 0x1c0c209892b0372 0x24bc2f48cdb0fda) (w 0x247c51f89790d8e 0x101c38e8061008a 0x36c07184e7001e 0x148c29080a30182)) (q (w 0x235427880a1083e 0x3fc4c489490716 0x21d443e80fd01f2 0x64c4848c4310ee) (w 0x13dc47383290d5a 0x7740ba851f0002 0x53a022c2cf0126 0x148427b842102d6)))) (q (q (q (w 0x11602288f88143 0xaec439836112d5 0x239c48a8317130e 0x13dc6c6851f0002) (w 0x7c05540a391aa 0xb8409e84230297 0x261c0f382bb125a 0x53e27b84e7130a)) (q (w 0x1c9c49582bb0279 0x22720bac2110bb6 0x11c038810b0306 0x139c203817508b6) (w 0x24b465f892a82eb 0x776211840b0327 0x53c0ba8211923e 0x235420f83d30146))) (q (q (w 0x3cc07784e709e2 0x1e5c4c4894901e2 0x21dc43a89090e7e 0x1a446c680f51102) (w 0x1a2428388ad05e2 0x114169809309ee 0x33d2051c00111ce 0xe1c1ff414f81b2)) (q (w 0xf0412d82ab0dda 0x44738915065e 0x3f448d823c82eb 0x245419781751212) (w 0x31e20bac00111ce 0x2984237891f0bc2 0x27ac495851f0a4e 0x4ec5818267055e))))) (q (q (q (q (w 0xe4444e89d3125e 0x1c0c69081790332 0x3540fe8cf51186 0x1a2406080b301a6) (w 0x21dc4c4810309ee 0x96c11686ad1886 0x44738909063a 0x11bc30186c6847b)) (q (w 0x333c29d853d06c2 0x1ab408188d5026e 0x147c484831d04b6 0xb8409e814a826f) (w 0x1b1a133c4e709ca 0x24ac46186010722 0x1dcc4df81490a42 0x72c213857b0c16))) (q (q (w 0xafc64a8309125a 0x24bc13382bb0cd2 0x287421b807303c2 0x96c11686850d5a) (w 0x11e428f8909063a 0x1394273813701ee 0xe443b8989047a 0x13dc43a894909e2)) (q (w 0x239c62188810f2e 0x11405181750002 0x8f427382110126 0x262400088e71212) (w 0x13c401c841f10ee 0x13dc62188751292 0x114051809302ea 0x18421b8dea826f)))) (q (q (q (w 0x33d406080d904ce 0x1dda0a4c4f70d12 0x2fac23387ef0d52 0x1dda0f0c4270a8a) (w 0xa243f782dd068e 0x336c324854f0aaa 0x78469e8cd7093a 0x8463ed8709057a)) (q (w 0x8f61b481ab05b9 0x24b40e28211125d 0x21dc207823d03c2 0xe2c44087970f46) (w 0xaf420f8c4310fa 0x10dc06a87091982 0x84629d846e838b 0x235449781630992))) (q (q (w 0x15dc1498ca482c7 0x11640b186410c96 0x11c4239847b1a7a 0x24ac603809d0bb6) (w 0x239c27b8407038a 0x21dc4c487a30002 0x30fc20f887d0716 0x310c4408797057a)) (q (w 0x78204ec43701aa 0x13dc11e8545174e 0x262444087970f46 0xaf462188771072) (w 0x24bc09d867a82c7 0xd8c3bb413b8d5a 0x14343f741c596de 0x190c23a85710a4a)))))) (q (q (q (q (q (w 0xa4c16e823b0c96 0x24ac09d81c506d2 0x381469e8beb02c6 0x1cc04e84e10a3e) (w 0x447384f7086e 0xe2c43b89890f46 0x1e5c15e8c3f10fa 0x3543848c431102)) (q (w 0x30aa04eccc1104a 0x24bc303813b8982 0x24b444e8cb501d2 0x108c109806d041e) (w 0x274281891f022e 0x447386890182 0xc6420f887d0716 0x22043cb82bd187e))) (q (q (w 0xf64335409d9886 0x5ac00f84230a1a 0x139c4d9813d04ce 0xc640a4809d09ca) (w 0x3f407c8c3f1186 0x13c401c8137057a 0x21d43cb89891292 0x5d4621888110ee)) (q (w 0x427b88e70146 0x3482022c0450126 0x5f441683ed0522 0x27605381848127) (w 0x24e14382d50125 0x24ca051c13b0309 0x104c51d4045808a 0x4de1638c94814f)))) (q (q (q (w 0x4f664a867910d9 0x4c410f41498b9e 0x58c1dc817282c7 0x5f606488ac82eb) (w 0x61645680f51791 0xee469b835f1ab1 0x2a2c05c8d5b11aa 0xe0c08282c71a16)) (q (w 0x266a082c0b51556 0x6dc00789a70172 0xefc1638b690706 0x235448480b70f76) (w 0x4160c28105016f 0x6160ef83cf0605 0x83e65181e1947e 0x412109c0b902e5))) (q (q (w 0x2742082c2310646 0x22b210fc38315e6 0x504082823d81e2 0x2e41af822a820b) (w 0x276c181800f03be 0x2b1c0d981251ab6 0x78410782c71af6 0xa1e0d1821a84cf)) (q (w 0x241413380f111a5 0x41445480f502ee 0x572082c8f90462 0x246c0aec0010d12) (w 0x5820bbc0450a6e 0x5da0b0c16507b2 0x269c10e42678182 0xa460dc83750bb6))))) (q (q (q (q (w 0x1fb2167c1b112dd 0x21dc29189890316 0xa44495868b17f2 0xbc03089770a06) (w 0x13dc34488c3001e 0x14dc299852f0002 0x36c0708267008a 0x5dc05b817701c6)) (q (w 0x4144b182311236 0x2de02285370002 0x31606880c502c1 0xee205bc0b71229) (w 0x58667084050556 0x2f2205bc0b711f1 0x276a0bbc91b01fa 0x59c0c5cd0b16ca))) (q (q (w 0x36c071891b001e 0x44b1823102ee 0x2cb466d4177820a 0x104c38187ed093a) (w 0x4140bb815c84cf 0x24bc133892a82bb 0x13c428182cf0522 0xe2c63288d509ce)) (q (w 0x14844c4894912b2 0x3f407c851f0a46 0x2fe443b887510fa 0x11427b86890d16) (w 0x2424030802f1186 0x38c1c1800f0316 0x57406080e101b6 0x4144b1823102ee)))) (q (q (q (w 0x23e448a80b70002 0x41613181d8816f 0x103427380130889 0x5de2068d8082bb) (w 0x185c27384bd0255 0x1f6442d8411085a 0x1d843b187870e02 0x15dc13181d90eb6)) (q (w 0x1b646d086a5093a 0x41cf899701f2 0x1f944ac88771312 0x2524278803910fe) (w 0x11427b868b10ea 0x8c414e820e8257 0x2aac022853711aa 0x3341ec418b915a))) (q (q (w 0x27e446340c38186 0x2312148c13704cf 0x83c45042cf93f2 0x22c45d4815e841f) (w 0x2db4458415f915e 0x159c3e685491166 0x11ec45781b90bb6 0x22ac233840f08e6)) (q (w 0x101c00e817707b2 0x7860f080fa85fb 0x57a185c413115e 0xa742778c9503c2) (w 0x445088a7058e 0x1e2c3b08537143a 0x57e02285330a5e 0x37d40af817f1ba9))))))) (q (q (q (q (q (q (w 0x119c440873f10ea 0x14cc2978bf908f2 0x21dc4c480c109ce 0x57e27b80450d16) (w 0x15e42be86cd0eb1 0x159c2a185491162 0x22ac45785db0372 0x3fc1ec81770826)) (q (w 0x57c07a80f909de 0x139c203847908ce 0x26240c580c117f2 0x1a2c43a8a1d10ee) (w 0x14bc11884f7016e 0x230a0afc0450a66 0x11120c5c90916a2 0x21fc3f284250062))) (q (q (w 0xcfe0928da283c3 0x26f451f81df11aa 0xd0619482c71946 0x57c02285371212) (w 0x28fc07d43438462 0x6cc0924345926a 0xd1e51f89db1af6 0x38c06d8329001e)) (q (w 0x8520c2c329030a 0x276c0f28a3f04da 0x3c0dc80fb00c2 0x36c194818511ae) (w 0x170c10c418581c6 0xe8c0eb421583d2 0x1824332857f12a6 0x8544868423197a)))) (q (q (q (w 0xbc03082f7121e 0x614533800f0372 0x287400084370816 0x36c194887512b2) (w 0x304273840701c6 0x13dc34588771312 0xf3c1948346805f 0x2354194800f13b6)) (q (w 0x36c07181d79212 0x8c402285370686 0x26240ae434382be 0x57643f87e510ee) (w 0xd1e06883190e59 0x31469a43498d12 0x26240bb815d09ce 0x13dc34580f910ee))) (q (q (w 0x5e4396434b81fe 0x24ac61d836107da 0x119c0b284e1081e 0x1a241a483d91a6a) (w 0x3a1a4c0ff09ee 0xd841f6817919da 0x104c495858b1876 0x11e423383d90022)) (q (w 0x1f141a48bf909ce 0xca429b88771312 0x22041cf80f90462 0x2dc07f84f70d16) (w 0x14bc299815f0686 0x2ba44914349808a 0x6e417b8215124a 0x32221a6c40714e2))))) (q (q (q (q (w 0x159c10c892d0a86 0x24ac0dc85db042a 0xca40078061069a 0x119c1ec8413080e) (w 0x38c5fc84e708f2 0xd2c1a480c101b6 0xe7c07c84ef01fe 0x14bc299815f0686)) (q (w 0x256450e88771312 0x11405b868b10ea 0x62a0afc23109ee 0x13c401c8bf301a2) (w 0x1a2c43a89490166 0x62e0af810309ee 0x13846be809b1bf1 0xe943528177018a))) (q (q (w 0x21dc4c4818b156a 0xe443f87e512b2 0x252427d80b309e2 0x11427b868b10ea) (w 0x26e05b815f0206 0x37e20c5c2f91211 0x2861d280f70142 0x26c273840b0315)) (q (w 0x13dc34588771312 0xec3ad409b8462 0x13ec0c2802f117a 0x11e407088751292) (w 0x304273840b17f2 0x11434588771312 0xe44ac80a109ee 0x11e443a894909e2)))) (q (q (q (w 0x1a2c43b898909ce 0x1140608bf909ee 0x8c405b815f0136 0x1a241a38bf2805f) (w 0x21d44a484f10072 0x2cc08184f70d16 0xf6400e8dca8077 0x12740c58ba708ce)) (q (w 0xe9433286a50db2 0x20e44c4803b156a 0xe4118895910ee 0x1a2c43a894909e2) (w 0x2dc0af80b309ee 0xf646d7403b808a 0x24241a083a501ee 0xe44ac818b0826))) (q (q (w 0x11e44a484f709e2 0x262401d8bf909ce 0x13dc345887510ee 0x8c402280b702be) (w 0x3c2ed8d428077 0x9fc484891f1256 0x104c309836d07de 0x12740bd83d90fae)) (q (w 0x1a9436c8df91b5e 0x75c55a83a501ee 0x25645d188810f8a 0x21d44a484f10072) (w 0xca402284f70d16 0x38c5fc84e708f2 0xbc01d80c101b6 0x57c11888771312)))))) (q (q (q (q (q (w 0xbe27b80b70d16 0x139c06082911211 0x13dc43b898905f6 0x22c414e81368077) (w 0x2ee401d409b914e 0xe427384e10166 0x13c443b89890846 0x1a2c43a894909f6)) (q (w 0x33ea01dc04509ee 0x30843d780a18fd2 0x3bc206840b02d6 0x21dc211809b0076) (w 0xe44ac8ba30462 0x1a2c43a894909e2 0x11405b815f09ee 0x2dec2ab403b805e))) (q (q (w 0x339443785450faa 0x1ebc16787db084e 0x33406480c304ce 0x20e4521820f026e) (w 0xe44ac8ba3143a 0x138443a894909e2 0x262427380b30182 0x30e27b868b10ee)) (q (w 0x20e44c48545174d 0x22c44578df9019b 0x30c07883a5027e 0x242414e8a43026e) (w 0x256411888810e8e 0x21d44a484f10072 0x304270803b005e 0x21dc4c484e70166)))) (q (q (q (w 0x57c02284f70d16 0x33ec00240c3816e 0xa4416784270a8a 0x242443b89891486) (w 0x30401c80770192 0x1a9421382fc800b 0x25640788ab50136 0x1a2c43e838b10ea)) (q (w 0x1204dc4f7008a 0x26c00e84df05f6 0x2cc4a484f10072 0x11427b868b10ea) (w 0x8c4059801d0f5e 0x13c401c89591746 0x13dc34588751292 0x30c0178045016e))) (q (q (w 0x6e4635400582be 0x242c2098e128137 0x1a2448685cf0136 0x252427888810e7e) (w 0x101c27b868b10ea 0x26e4838bf908f2 0x23641a28c0b13f5 0x2282064c137126a)) (q (w 0x17bc120413f8616 0x1fbc1628b851096 0x1a946628acb0ae2 0x37d41d183e307ca) (w 0x4fc085817f1bf2 0x7c00c80c9084e 0x1cfc27b80170826 0x2ac423c851f1746))))) (q (q (q (q (w 0x16c6f84019858e 0x1f542928d2906da 0x2fcc3ed88250e36 0xf6438087af0242) (w 0x25645d188810f8a 0x252427b84f10072 0xe3c45e405b90ea 0x42c2b3817f1616)) (q (w 0x229c48381b90bb6 0x1cfc43b80191216 0x13c411889591102 0x101c01788751292) (w 0x11e402d8413002e 0x57c01d800517f2 0x11405b84f70d16 0x37d200cc0c30002))) (q (q (w 0x3262138acb0d4a 0x42c04d890f02fe 0xa740dc88a705ee 0x5c209801917d2) (w 0x220439f800100b6 0x2524278823112b2 0xbc27b868b10ea 0x11e40af803b080e)) (q (w 0x11405b800517f2 0x16017823d0186 0xbc00280ef1159 0x23e405b815f0256) (w 0x32fc56d8d52800b 0x7f427340198d0e 0x1a2c43b81e11312 0x11429b800509ee)))) (q (q (q (w 0x246c57b402f8206 0x222a01dc915125e 0x1427b805b83fe 0xc6408a402f805e) (w 0x222c04dc0c101a6 0x1427b891f00e6 0xc7401780450a6e 0x11441668286805f)) (q (w 0x17840f38149192a 0x13dc017805a816f 0x44738909000a 0x494531822a805f) (w 0x111c32184c68187 0xfac01881810da2 0x8ec1178239029a 0x6bc0bb816b025a))) (q (q (w 0x30fc17282c1057e 0x1e5c3a287e50716 0x220443f887d0f8a 0x427b836b0d16) (w 0x1fe426f8537000a 0x1d5c3c487430f0e 0x14cc297847908ce 0x486205840d008a)) (q (w 0x34fc096cb7107d5 0x3aa09fc18917da 0x246c1df80690426 0x140c48a89771882) (w 0x434484370242 0x2354296800505a6 0x3ae09c80450a6e 0xf645208ba91259)))))))) (q (q (q (q (q (q (q (w 0xaec160801f192a 0x119c1b58c3f05ca 0x338c0088414829b 0x2e4496800f0c12) (w 0x34dc0b981cb03ce 0x53401d8915077e 0x220443a8797143a 0x1f2402284f70d16)) (q (w 0xc7467a80090f02 0xb4c09c868911aa 0x53448a4009800a 0x37d40758009032e) (w 0x14b400284df08f2 0x1e5c46a85330a5e 0x1a2c43a8a1d1102 0x13dc0228537063a))) (q (q (w 0x34c18c8cf48013 0xc740048bf90182 0x11429b80050d12 0x190a004c909005e) (w 0x4fc20a40b98c1e 0xb9433382bf003e 0x1f143cb8959187e 0xdac345888110ea)) (q (w 0x137c00284f70242 0x11e43c087c90f16 0x3ae022852f0a66 0x5c00f8e2b0195) (w 0x137c00284f71842 0x14cc297847908ce 0x22043cb873f008a 0x37d445684f70d22)))) (q (q (q (w 0x114299852f08f2 0x22b200bc009005e 0x13dc00b802f9b1a 0x37d2004c009000a) (w 0x2cc4200401788f2 0x11e40758df48197 0x3ae02285330a5e 0x26000800911cd)) (q (w 0x108c090c94b09e1 0x4f62e4813c827f 0x281c0cc80931139 0x2fcc38487031186) (w 0x34c06a803919ea 0x139c27880c1018e 0x21d43e289891292 0x1a24345888110ee))) (q (q (w 0x40c004800509ee 0x13dc02d8909063a 0xdac667405b800a 0x17d4080414d910e) (w 0xb920afc67b0baa 0x2ac085801f07c6 0x13dc55e80ef175e 0x5ae01c847909be)) (q (w 0x13dc61f814d152a 0x72410b41738072 0x108c0c941858042 0x107c0ee805a8327) (w 0x1a2c43a894909e2 0x53a0ebc00909ee 0x2ad41ca8a0913b6 0x1a2435288c31bf2))))) (q (q (q (q (w 0x109c00b414f863a 0xc0c0f3892c83bb 0x1f5c24e86d9072a 0x13dc0a6814f03ba) (w 0xe418e810308f2 0x20c57b892e829b 0x7220a7c31d122a 0xf6451489bb0022)) (q (w 0x77c23386371662 0x116410d84270992 0x1784039821d125a 0x247c07b82b7027a) (w 0xec48a892f0362 0xb4c365814f0a42 0xc7423c84070a3e 0x3a01dc039083e))) (q (q (w 0x52449640f780c2 0x53401d8a23123e 0x2564278841f03ae 0x21d43cb8949143a) (w 0x11427b868b1102 0xc7402d8009000a 0x13c420f81928077 0x37e20a6c40b09ee)) (q (w 0x5cc23c88ad02d6 0xffa0a7c4f709e2 0x2cc449782b70df2 0xefc49689fb1446) (w 0x3c418b88d50292 0x53c4568915123e 0x262444087970e7e 0x107c4ac8a1d10ee)))) (q (q (q (w 0x21d44a4814d09e2 0xec27b80050d22 0x2424022800900b6 0x1c0c38480928077) (w 0x28245038039113a 0x33d446184f10332 0x34c06a87c51292 0x220443a80c1018e)) (q (w 0x14344868b17f2 0xec004831d09ee 0x1401d802e8013 0x239c484800909ee) (w 0x11d422140098002 0x3e41ec817708ce 0x1f9407f84ef02ba 0x13dc004869110fe))) (q (q (w 0xbe02285330a5e 0x2d7c4d6809d1675 0xda40e2403b873e 0x764066805b8566) (w 0x1c643ad805d0076 0x1c2423a84810e9a 0x37d438186fd0e02 0x1cac3e284e701aa)) (q (w 0x21d44ac88771312 0x30fc1cf87a314aa 0xaf434888810f2e 0x14cc29780fd01d6) (w 0x11407f802f01f2 0x2400284f70002 0x11e400f8a3a8127 0x1b6204ec4e705c2)))))) (q (q (q (q (q (w 0x282066ca4b020a 0x1034205817707b2 0x1dcc1d58dae8143 0x7c11b83d90e06) (w 0x26c04e40eb8b22 0x3e448a8073065e 0x247c07a8093115a 0xaf42978533005e)) (q (w 0x21dc4c4879701fe 0x13dc348888101fa 0xbe0048005008a 0xb8416f847901d5) (w 0x33d2049c2bd09ce 0x27648a8319065e 0x24c06080d305e2 0xbc278812b01f2))) (q (q (w 0x1e5c07f82d30d12 0x25644a488771312 0x1a4444080fd10ea 0x24002804509ee) (w 0xe7c01d805a805f 0x274456403b857a 0x11f4239803b00b7 0x5dc233805d081e)) (q (w 0x4344852f0a66 0x256439587970f8a 0x22043d180fd10ea 0x3042708d8d008a) (w 0x1d34384803501a6 0x35437e87190e06 0xbc27280c701fe 0x2434888771312)))) (q (q (q (w 0x16a000c00509ee 0x34c000812b0182 0x1a240178d8d09ca 0x1a4407e88771312) (w 0x8c4004800509ee 0x7c2a88c068003 0x1627382e108f2 0x24c2004c5cd1935)) (q (w 0x5f4461402f8002 0xc0c13d8ada8077 0x79c0a48c951ae6 0x16e51f82ec808b) (w 0x1a0402ecb17147d 0x8ac05d800e8127 0x2a3407d81b30a96 0x79402d8093150a))) (q (q (w 0x4dc2468b170612 0x23e4163802f0d02 0xfe01f821a80b7 0x12b411582af016e) (w 0x21b434f827b15b6 0x19e418185cd12a2 0x24e3408309059a 0x2d9a04ec501193d)) (q (w 0x173460740b7959a 0x3ae0da8a908177 0x16c18f83111201 0x3044fb405b8002) (w 0x41617582ed033e 0x1112095c6210b11 0xa8c10e4149808e 0x53e2078df4829b))))) (q (q (q (q (w 0x262407f80c509cd 0xfbc3de87bf094a 0x17542b240c5873e 0xe3c578415d8bea) (w 0x5ce300822a82d7 0x32a45858a910455 0x86410e826b147e 0x6e403985db02fb)) (q (w 0x28fc33981468327 0x5920a3c2f305de 0x298427380ff1ac6 0x210c4238989112e) (w 0xe7c211860916ce 0x5362ef814c8363 0xdec11582c917e9 0x75e20e845e838b))) (q (q (w 0x9ac5b0804303e9 0x178c6aa821905de 0x19fc339850100e6 0x129c0eb41d99392) (w 0x6c20ebc45d08d2 0x24b448a892f0816 0x6c6484891f1186 0x155c296880b106d)) (q (w 0x1b0423485e917be 0x51a0eec6e910e2 0x252446a84f10a5a 0x147c53087ff01fa) (w 0x151421186e903ba 0x247c49689330816 0x24240a3c2ef0cee 0x5ac2ef85cd0362)))) (q (q (q (w 0x220eec2f30706 0x7860f1821900c2 0x24240f081b1028d 0xe0c33981dd191e) (w 0xbcc58782ef147e 0x2dc273414782d6 0xb244d38404816f 0x47c37b82eb021e)) (q (w 0x7a400741dd8706 0x173455481110432 0x344c0ee81b103c3 0x77607180db02d6) (w 0x1a84088814d147d 0xe0c0d885df0dea 0x5ac0ee867f1b56 0x18ec699893e829b))) (q (q (w 0x13c422186070a5a 0x15142118d230aae 0x28743f1883b125a 0x139c3ff88051292) (w 0x784060891f0816 0x6c607180db1a26 0x6c40eec67d1265 0x21a20a3c147029a)) (q (w 0x51c495414d8f8a 0x9c4030821a828f 0x19e42c480090363 0xe3c0e28bf503c6) (w 0x2bbc4fa8af4838b 0x6c0098d9e83c3 0x2804278844514c2 0x20dc41e89490fca))))))) (q (q (q (q (q (q (w 0x297c2ad80f901fe 0x24b420585450846 0x6e0cf81030027 0x796379860517b1) (w 0x247a0facbbb0ab5 0xbc0a389090036 0x6cc0e2401b80b6 0x3fc5dc41c58b9a)) (q (w 0x27dc2ad8837094a 0x2400785430162 0x60444e40b18816 0x86c13f82a1018a) (w 0x173429080b100c2 0x181c2c440b18816 0x150c4ac80c58daa 0x29840fa87ff0cca))) (q (q (w 0xdf451f8a6f0162 0x6dc0d9819f06c2 0x230c689892f0816 0x1ba4499839f038a) (w 0x173434d86f7122a 0x3c0d889508163 0xb24165822b14de 0x6dc0d980b105da)) (q (w 0x242400d891f0b9a 0x6e02d802f028e 0x20dc50e8d4d1655 0x151452f855b01a2) (w 0x4c205890d117a 0x67c081805b03ee 0x9541c7802f0cfe 0x6c48f89a5147e)))) (q (q (q (w 0x4e02d802f028e 0x3c1cf81e90189 0x1a6c37b8933122a 0x1ffc4ac892d0b9a) (w 0x27dc27386650a86 0x79448f840b14be 0x24b200dcd131212 0x6c48f867f14be)) (q (w 0x4c06080db05d2 0x51c0db81b3033e 0x4e495805b005e 0xbcc58786bd0ac9) (w 0x2c60dc817c8037 0x3da062ca490835 0x162c068c0b100d2 0x4e01780130bb2))) (q (q (w 0x101c42e8c2908bd 0x2d9c30489f7143a 0x24b4499892f0a8a 0x9fc060892b0dea) (w 0x10d4021821b18e6 0x6dc22e81d7083e 0x2c435081d9033e 0x140454f86730cfa)) (q (w 0x4c2f189c900e6 0x1922009c02f00b6 0x217413f855b152e 0x210c50e821b1072) (w 0x107c21a8b670086 0x1514304845d03ae 0x24b4497819f036e 0x1bd40ec892b1266))))) (q (q (q (q (w 0x1cc54f896d0162 0x13d4645891f0bc6 0xbc02d801309e6 0x177c37a86a08027) (w 0x51e33f8c6e81ef 0x4e009805b1559 0x339a02dc17f07e1 0xae2b385650056)) (q (w 0x5f6337867305de 0x2f9c234841d1289 0x10c40748271194e 0x19603281e9144e) (w 0x3a633e86e91409 0xbb417982c91345 0x2714032800e8363 0x2bb20d9c38f1286))) (q (q (w 0x15ea0e2c40f08fe 0x22b20ebc60b03aa 0x323427041d989f2 0x7fe00988f883d3) (w 0x40ff832b1261 0x83e3038b3483ff 0x2b02109c1ff11f1 0x204440988471132)) (q (w 0x109c299861109e2 0x8c668c892e842b 0x5f450242379212 0x34211cc5d90372) (w 0x14aa068c58b0baa 0x8f6247823b8a2e 0xae6228b0b0055 0x141211cc32b0471)))) (q (q (q (w 0x141437842418bc6 0x25b2133c933122a 0x13d448f42878a02 0x100430083b88523) (w 0xb642ad429d8d86 0x262441c87ef09ce 0x12b40d1803e8543 0x325409e82cd12a2)) (q (w 0x6b44f9413d83ce 0x33241d1812c8547 0x1e5c1728189035a 0x2cfc3df88931012) (w 0xa2405c412d89ce 0x26fc21484f08173 0xafc05c8cc91a7e 0x79c04942af85be))) (q (q (w 0x27dc14687fe8127 0x1e5c159428d89ce 0x1e4443042c58f8a 0xb3e0928d7e8597) (w 0x159a16ccb0909e1 0x178c49142e98cde 0x72c56b42eb8b9a 0xbe64f68c3e85df)) (q (w 0x101c18482ef09cd 0x15942b586790a86 0xbee0c78d9885df 0x5d615583fb02e9) (w 0xaac1fd816302ad 0xc2e332898285fb 0x23a1a0c3cd14c5 0x23e18e825b044e)))))) (q (q (q (q (q (w 0x1bfa12dc41f08b1 0x176468743438a3e 0xd1e023809a868b 0x2ea1a4c6091a45) (w 0xcd4143434b863e 0xd362ec869a850f 0x141445b85d913fd 0x19fc004434f915e)) (q (w 0x22bc14389208013 0xd442ec86a086a3 0x28c1f8435f92d2 0xa2430787490147) (w 0x3e407f8d4b0dfa 0x1f143d1838b14aa 0x6b4404880506d6 0x102c4f984e71862))) (q (q (w 0xd9e07e839f057a 0x72c4a983951b45 0x256468f857f0cca 0xdbe3048423143a) (w 0x1f8c4a780150889 0x20141b483630f46 0x27cc2738c311012 0x1a946e04015857a)) (q (w 0x3e400a81770a5e 0xe7c211821501fe 0x25643ad80cc86e3 0x10343c68701129a) (w 0xe7c15e89f305c2 0x86c4a68db686e7 0x2ac00f84e686ef 0x7e4f4898905c2)))) (q (q (q (w 0x11ac293808105f9 0x58c4cf84b30a7e 0xaac15a83f702ea 0x66c6cc83890446) (w 0x58e38a83ea8103 0x5d666084bd08cd 0xe2c144860f0145 0x226c44b8d4b0f8a)) (q (w 0x1d341cf89971472 0x224c06640a38e06 0x1f8432042238f36 0x11d436682ab8886) (w 0x119c27087ef08fe 0x13bc66081770fd2 0x14bc29982bd01fe 0xad610980c71312))) (q (q (w 0x138423f84750555 0x3fc660817708ce 0x31c15a84230c12 0x262429785330426) (w 0x13942048df48557 0x14cc4c482ab09ce 0x5d400a42ab8a5e 0x3fc27781770886)) (q (w 0x14bc15587df01f2 0x34e20bac2130a66 0x3346a588970716 0x1c043ad839f14aa) (w 0x1124145864a819b 0x3343cf87e30716 0x119c270847f08ea 0x33044c482bd0142))))) (q (q (q (q (w 0xa2e06a86fd0e32 0x12ec21087130199 0x3e407f81f70516 0x3002066c21301aa) (w 0x88a145c423101e 0x28c3ad86a5019a 0xaf40fb80d50e02 0x3e407f80fd0426)) (q (w 0x6ba051c39f0516 0x33616f82e106d2 0x30fc273814f09c9 0x29a0a7c9e91312) (w 0x104c15140a7881e 0x199c146812c835f 0xb04053812d8cd2 0x1dcc2f580b88447))) (q (q (w 0x28f41ec870308ce 0x20241b483630f2e 0x29e05384e71862 0x88c0a7885f01de) (w 0xa8e10980cf051b 0x5e273801709c9 0x29a155c70917d9 0x29e111814f10be)) (q (w 0x2fb43df829307e5 0x5fc61f8a5b13d2 0x1c24412852506d6 0x139c27284131842) (w 0xa4e07980ef019e 0x373c6b183e10c91 0x25244ac838b05be 0x20243ff88050f2e)))) (q (q (q (w 0x29c30684610526 0x84c06780ef01e6 0x76c14482688527 0x34a43bb8bed093e) (w 0x1e843ad818909e2 0x225438087090f2e 0x4b436984131136 0x18341498667057e)) (q (w 0x33c0fb80a708c2 0x3cc07780f50426 0x145f687f083b7 0x1c2420584e50312) (w 0x13c2002c4e70826 0x143c689490faa 0x102c2098c210fb6 0x3bc06784e709ca))) (q (q (w 0x1b5a134c6a501e6 0x25640c48a3d0556 0x9a440487ff0f2e 0x1a9407980ef019e) (w 0x9e40c184c484d3 0x2fb4144860f1632 0x17b453442938eee 0x1ff414981890356)) (q (w 0x102c2098c210e12 0x9a433482bf025a 0x3cc0ed846508c6 0x6ae10980cf01de) (w 0x27b44fb866905c5 0xc7404d41db89ce 0x34c051415b82b6 0xf544d840a38426))))))))) (q (q (q (q (q (q (q (q (w 0x8ca15ac6830c56 0x5841c383790772 0xe946004161832e 0x34c67f8c3e8467) (w 0xdee300899485fb 0x261c0da867902b9 0x8d2047c1bd011e 0x180429381bd8796)) (q (w 0x8aa1c0c9950d8a 0xc3433c82cd0256 0xb921ccc687024a 0x27a44c48b3f0296) (w 0xe861f987bf0297 0x17fc20b81010d81 0x7ce18b81f28753 0x102c10e81b51255))) (q (q (w 0x56c08e84e70d2e 0x22740368195055a 0x18243ff885d0276 0xb3c48f892d06de) (w 0xc7c49989c90126 0x180417742ad8d02 0x24b449585d9036a 0x13bc04982cf014e)) (q (w 0x14bc29980ef01e6 0xb4c1788681063e 0x14dc46a82ad115a 0x1ba437a892f1266) (w 0xbbe109802f12ba 0x13041d5c51f1489 0x3c023889d02a6 0x102c17d809b18b2)))) (q (q (q (w 0x2a94676891f02ea 0x30406988c30632 0x235429686f5125e 0x242437489330a6e) (w 0xcd4109895d05de 0x247a1d6c02f115a 0x63c0ba83af813a 0xcd429b88d50272)) (q (w 0x24bc07f80a7115a 0x14bc29980f90dea 0x24241d686e91266 0x84c017895d05de) (w 0x5dc0bc83ae8763 0x230c1b58c3114b6 0xeb407f80f90762 0x14bc29988ad066a))) (q (q (w 0x24241cf8213057a 0x1ba4499895d05de 0xbbc48480f5005e 0xa2c049892c85df) (w 0x272446a891f074a 0x1a0418f8933055a 0xe540e58844855b 0x19e42a183070612)) (q (w 0x24b40da86091522 0x23542ec8093059e 0x22b40d580f11256 0x84c18f8681055a) (w 0x24cc37a892f12ba 0xab6177802f0dd2 0x26c1d6c073123d 0x3d445683350146))))) (q (q (q (q (w 0x3121d7c02f0426 0x67c49582a50a92 0x24b41b983671a8a 0xbec04e891f0516) (w 0x1bd449781f7031e 0x22b419a80f901fe 0xe7c07e88d501ea 0x316374893312ba)) (q (w 0x247c21086a502ed 0x256404e84f1132e 0x296c3c681791292 0x230c1b58c3f1862) (w 0x3e419a83af018a 0xe7c45680fd01fe 0xab448482bd01ea 0x2574497893305de))) (q (q (w 0xbc37a86e90426 0x24e18f8092818b 0x67c3d18db70431 0x86627389f31012) (w 0xab60cf84070549 0xbbe19a80bb1259 0x235425f83ab02a5 0x1b4007889d1186)) (q (w 0x26c023806900c2 0x34c06083350632 0x3fc660846705e2 0x14cc29b852d05a6) (w 0x31411889090a5e 0x5da0a9c02f0426 0x31c0a982fb81fe 0x8c4484852f0a66)))) (q (q (q (w 0x54e0178213018a 0xa1c1b3c0f71249 0x54c4b482f1066a 0x31401782d30002) (w 0x37d20a9c213019e 0x1f7422184e1097a 0xa6c58f43738ffe 0x26c018806d113a)) (q (w 0xcd405d892d00ee 0x35406780c5005e 0xc60a985370426 0xd242118a1d06e5) (w 0xd2c45788b10816 0xb4c018828f068a 0x33c06980c5005e 0x54c29785330426))) (q (q (w 0x1f9443380b88063 0x29541a484431a96 0x253450e84bd0bd6 0x102c660837308ce) (w 0xc40ba80ff09de 0x35406980c703ee 0x54c29785330426 0xbc4143891e8063)) (q (w 0xbc169803100db 0x2fa018c213018a 0x4bc68986710ce6 0x3c49788c311aa) (w 0xcd404d806900c2 0x3f417880d30182 0xbc16982311212 0x13c2030c213018a)))))) (q (q (q (q (q (w 0x18242118dbf0616 0x1de1a588b080d3 0x28c03482ef051e 0x33c062802f05a6) (w 0x1b403080310426 0x84c062802f05a6 0x110c25f80568063 0x1f7c38c8467088a)) (q (w 0x6bc0a786fd07b2 0x15e15e8177002a 0x15a030c96906cd 0x14bc07f80f909de) (w 0xc410981f70a66 0x1b6c2b98a5480db 0x1a943d188990fde 0x15c40a880d1026))) (q (q (w 0xbbc211821509e2 0x18403680ff01f2 0xa1c11b82bd073e 0x7dc0008103066a) (w 0xc4062802f0426 0x186687890880af 0x32f433485450199 0x13438487550ec2)) (q (w 0x1e5c50e87e3088a 0x139c40487ff100a 0xf643f4404d82ee 0x15e02b88ac8147) (w 0x242405ccd49125d 0x15e017805701ea 0x229a05fc3350175 0x2492066c907050e)))) (q (q (q (w 0x352434088b31392 0xa1c4914153819a 0x1dc45341759162 0xdbc626407785de) (w 0x24241a2892b0816 0x22bc20580b68463 0x108c11888a7068a 0xd2c49640b780ee)) (q (w 0x2424062802f0463 0x3bc079804c850f 0x14bc05b82870846 0xbc10981f70a66) (w 0x13602b8031018a 0xd141a581ab1269 0x242402b80c5005e 0xbc026806900ee))) (q (q (w 0x270a026c057018a 0x25a406680b7863e 0x24ac07982a2819b 0x15c062802f068a) (w 0x334484852f0a66 0xbc062804d0002 0xd140d5892a850f 0x242402b80c5005e)) (q (w 0xbc00080cd050e 0x22b2026c04d018a 0x1b403481ab85de 0x13402b80c5005e) (w 0x22c2143c04d01ea 0x176434c867f15d2 0xd444218893066a 0x25a4053801f06be))))) (q (q (q (q (w 0x3d407f80f909de 0xbc00085330a5e 0xaf402b8031018a 0xa1c026839f0426) (w 0xbac55781748547 0x14352814e85d7 0x224c3cb8989003e 0xbac60082151136)) (q (w 0x3d44b480ff01f2 0x31401780010546 0x84c15e80570062 0x16143804d073e) (w 0x20e415086a303d1 0x182c6a640319312 0xc44218b2b0786 0x354211840b0a8a))) (q (q (w 0x24241a2892a809b 0x1360fb804d00af 0x357a0a7c23700ee 0x2bb401887df1086) (w 0x15c0f4c40b0a8a 0x1dc2118237029e 0x8c61188908829f 0x1c2442187610529)) (q (w 0x6b401880ef01e6 0x33c52f840b0a8a 0x53c11880570846 0x314017821303ee) (w 0xbc00080cc80af 0x2da02bc057018a 0x40c05bcd0f0482 0x31401780571212)))) (q (q (q (w 0x53e06988ca80af 0x348c29686071a65 0xc4406884309e2 0x108c33e85450816) (w 0x8c61a6892a835b 0x22aa120c67d066a 0x1a7434c83350bc6 0x904456428792d2)) (q (w 0x24cc33e8287035a 0x24f20d5c0010356 0x45205fc8b7017e 0x102c01887df0292) (w 0x136a0a4c4230a8a 0xba05ec0bd025e 0x84c00280c50356 0x2422002c05701ea))) (q (q (w 0x7a411881ab8d02 0x8dc0fb88b5009a 0x406680770846 0x15142058030809b) (w 0x31402682128063 0x1de07e88d4809b 0x22d448a80c502c2 0x134456868903ee)) (q (w 0x2422066c0f5009b 0x40c06681e9816e 0x2a4a026c0c5009a 0x287431e40cd833e) (w 0x33cc170878d0463 0x287a11bc2bd034e 0x2b3c0a14241834a 0x364467982050c7a))))))) (q (q (q (q (q (q (w 0x50e0e882bd034e 0xe9c11781a5129d 0x11c6c48207040a 0x7c08e879b0ece) (w 0x3e407e80ff1236 0x262c11b81d1057a 0x230a117c969046e 0xa1e103827f1456)) (q (w 0x50c4c581290231 0x30406a80c701fe 0x25a435088e7045e 0x50e169804d0d12) (w 0x252450e826509e1 0x9b44f2422f929a 0xd8428f84050802 0xa1a132c2df09ca))) (q (q (w 0xbc4069809b008e 0x1d943c687ff04ca 0x74407e80b5045e 0x1340a1842311ce) (w 0x27c20a1c2bd05a6 0x24aa132c1a70816 0x994143c92d183e 0x82214ac8e7057a)) (q (w 0x20243b680fd068e 0x300c13f851f09c2 0x102c1c48a2b0b8a 0x230c607854d034e) (w 0xb4c094892d050e 0xa5417880d30182 0x90214ac2d311ce 0x20243ff87a3000e)))) (q (q (q (w 0x231c60f88c4800f 0x50c02682948543 0xa8e4f784e4852b 0x25a434e867f1259) (w 0x28c00342eb8d12 0x1e5c16f82e1034a 0x231a003c2bd1012 0xbaa051c8c1153e)) (q (w 0x20ba0a1c143052a 0x147c26f86c90bd2 0x50c19988ac852b 0x172c28086988287) (w 0x12d41ac42eb8cfe 0x2b42185c62d0962 0x9dc13d827d02de 0x50c48a43458c6a))) (q (q (w 0xd1e2e585048287 0xd2650e89591445 0x24321a5c1a714bd 0xd3634d8c0f0d02) (w 0x227402984c11a19 0x300c49783f50a3e 0x16fc2e28389123e 0x230c484828705d6)) (q (w 0x34c4738083125a 0x22b4199834d0182 0x2c32041c143009a 0x174449a435f80a6) (w 0x6741fa43678b8a 0xb8c1b0835f113a 0x201433487970fc6 0x69c27389f71012))))) (q (q (q (q (w 0x24ac49789090816 0xbac2df85c5123e 0xd3404188e7125a 0x1340a188ad0666) (w 0x140434089068107 0x4fa171c6a10d36 0x14c29b8cd1070a 0x22744f388d50c02)) (q (w 0xfd41db83bf16ca 0xe24515892b0802 0x242447388c30292 0x4a40d58d0112ce) (w 0xb4c34480c101a6 0x1340a188ad0666 0x6ac08f41298106 0x4fe199868912d2))) (q (q (w 0x22642bf8ae11581 0x13c44088813108e 0xefc59280ca8293 0x14b429b88d5016a) (w 0x174449786090292 0x239c34d834b1256 0x4fc21189090d02 0x22b419980830252)) (q (w 0x20e48a8143009a 0x20fc41b876d0461 0xaf42a281a70ab2 0x4a65cb83ba8197) (w 0x265209fc5050d31 0x100449483bb048e 0xe24515819b0a02 0xccc6b280a31a02)))) (q (q (q (w 0x28ac3298b148147 0x140449488c10bca 0x15b41998d010d36 0x66c02040a38146) (w 0x23045cb83890083 0x340405185011252 0x14a430240a38666 0x1b1432a82470bae)) (q (w 0xe2451589730d42 0x19f449488cb0a02 0x28e19980a30cda 0x17a428f8cf7105d) (w 0x50e205899512d6 0x2cc41dd862b0dbd 0xe1c1c488c70293 0x91c0f241ab8d5a))) (q (q (w 0x22e437782319456 0xdbe4ca833311d6 0x50c1b382310541 0x8c64ca833306de) (w 0x18042a680410541 0x1a6c0d589950462 0x195451541ab8666 0x2d0a118c5e5118a)) (q (w 0x10429583bb0a2e 0x1bcc4b58231172e 0x106199869b132a 0x6b402083891185) (w 0x10dc49981ab0ada 0x28e02680d30146 0x10041dc80fd11b9 0x28ac0cd86c3048e)))))) (q (q (q (q (q (w 0x1a0446589110712 0x34c051866d0cfa 0x19345ef40a38666 0x14ac23685170dba) (w 0x1ab44ca86f312d6 0x1a244b38d008463 0xd9e2f480ca8543 0x175c49c81a71a22)) (q (w 0x24a448885010d42 0x19f43408d6511e2 0xdbe19982a10cda 0x9964fb866904c9) (w 0x97c1c2c0fd11ad 0x39404c41438286 0x145c37083c70286 0x25ac118852b0b7e))) (q (q (w 0x76a04cc6ad0de6 0x23aa072c40b034e 0xe1c14380e50292 0x6ac09c809906c2) (w 0x26635683330d36 0x10432a854d0bc9 0x265411881391456 0x2422020c3330d36)) (q (w 0x20441818847014a 0x181c13b852d09e2 0x2cc41dd86df1686 0x108c19983870d5a) (w 0x239c21b856d0082 0x28c1b789330132 0x9bc16c4099809a 0xee43c684031292)))) (q (q (q (w 0xd841c38b3105be 0x3f446e8197053a 0x108c1a582bd1272 0x1a046b288f11222) (w 0xdbc04c866d0cfa 0x13445683330146 0x253400140838106 0x1b7c2588b428007)) (q (w 0x20c48a40998d5a 0x175c2ee8b2e8107 0x269433b8c750d86 0xe0c10f82f318aa) (w 0x28e45288ab064e 0x10141ff819707b9 0x18141138229048e 0x123c35085d70bba))) (q (q (w 0x1b1436188f71352 0x396199868918aa 0x3940a1c38311f1 0xa8433686730d02) (w 0x28e04180c10146 0x17743ff8dbd11fd 0x23dc4d486a109ca 0x23ec46f88f311fa)) (q (w 0x1a0433f86891766 0x39633686c50a3e 0x1a820a4c5011589 0x2b120d5c5010bae) (w 0x3940d588f712ce 0x2eca072c3330d12 0x39448189290292 0x22b40a182a10666))))) (q (q (q (q (w 0x28e041804d0146 0x2694072c505023d 0x47e45283270706 0x2e4a0a4c40b03c1) (w 0x2bec0cb8149070a 0x1cd20edc33311f2 0x7861798c510ac2 0xccc34d81db11f2)) (q (w 0x269447c41db8286 0x47c0a181db0666 0x10dc072411f886e 0x141456240e5864e) (w 0xc9c1c180e51766 0x23e2072c437114a 0xb2456141db95f6 0x23e4564822b0d62))) (q (q (w 0x1004202826d03b6 0x340408781430d36 0x32c447e41db8666 0x2ecc47d8a6511be) (w 0x1dc484421f886e 0x2b14087829d0453 0x1b1428f821f11f2 0x1a0433f866d0666)) (q (w 0x47c072814303b6 0x28e041804d0146 0x101408782f311f1 0x1bbc0f28247049a) (w 0x14044ca80410b7e 0xccc501867d1a02 0x13405188ad0286 0x11b426940418106)))) (q (q (q (w 0x14ac087824704a6 0x1bcc362814903ca 0x20e356832d132a 0x14ac236851717bd) (w 0x1bcc36281e101c2 0x28e2df86ad065a 0xd12020c0411229 0x257402040e58616)) (q (w 0x2efc1138bda8083 0x2e5457d81c7168a 0xc6c37b8383058e 0x47e33489f6821f) (w 0x81420f81cb15a1 0x1e4c4a4871109e2 0x102c13241438f1a 0xd1c34d41db834e))) (q (q (w 0x40c555831b0d3a 0x33e459042058dee 0xc0c15d81cb1512 0x3c446a83bf060e) (w 0x24bc4958609034e 0x1a6c2ee85d7125a 0x40c28286f70636 0x2aac18d869d040a)) (q (w 0x23e2102c8e70dee 0x43a10fc5cb18ea 0x23e4282821f0bae 0x1bdc18d869b0d3a) (w 0x40c02682051556 0xe1c65b410f8082 0x17d458185630aca 0x94e3408aaa840b)))))))) (q (q (q (q (w 0x20a2087c041021e 0x202440287971076 0x99616b885684bf 0x31d456285d70a09) (w 0x792137c6f7064e 0x3d4020429d849a 0x139412f892a8543 0x26544b585e90a3e)) (q (w 0xc6c48442d7819e 0x2cc413b830285b3 0xb6448483c117f6 0x1bdc49982d7070e) (w 0x1a6c2eb826685af 0x40c15082d705b2 0xa8608786f70082 0x99c0a8821f0461))) (q (q (w 0x26540f2824d048e 0xe0c63a8b450ca2 0x40c49988f9064e 0xe0c13741518dee) (w 0x40c026815111f2 0x774150810f0082 0x10602688e7021e 0x17b459082bf1681)) (q (w 0x1ffc12f8a1d10d6 0xdec52e404d8a8a 0x43e5a183d5147e 0x147c35d8c1109c1) (w 0x106020891482a3 0x18ca0f2c40b15d9 0x17ec1dd421f84ee 0x91e57e822a8463)))) (q (q (w 0x2ab2133c88f0db1 0x257434d831b0666 0x9be48a80410b26 0x166c4b488b50d41) (w 0x164c344892d0b32 0x1bdc137867f0082 0x168410288b28543 0xcc419988b5115e)) (q (w 0x19b42c98689064e 0x24ba102c6f70cde 0x25a421b859f12c2 0x24b449582050d42) (w 0x1042c986890542 0x1bdc137867f0cde 0x83 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,1860040526133649446),(2,92915712589889),(3,56660919438921696033757120483784015878),(4,75264155684696198229573766),(5,98966516727957),(9,828761848580735028),(10,11601829021191935262763360903196611125718982737926),(11,12544191342472704786452),(12,76775645023141753464930473),(13,77682044230915607592468628),(15,8458012419329628244227709013737478),(16,8560118009301034123397),(19,108313439240333),(21,4706086065038592513243473882980516),(23,2031720),(24,1032519367853849179157500076085),(26,224853819301909),(29,10470227989),(30,9076843046387410083975),(31,574466445287720547932240683174),(32,1121502415993438232),(34,76775645023126360369324201),(37,106113676853276),(38,3802443132922105426643010218503071354935459844),(43,92915712589878),(44,11806208974138932330535),(45,11806208975237974040601),(46,1107989424531497141),(47,7969822189595405721735),(48,1153058409375146038),(50,42207857218949957472717436195311771780),(51,1022660578643487147123047915570),(52,38387564205356127059902537),(54,3428041691222687375948176947601432),(59,1294391),(60,1148550411634647206),(64,349852480889676974441953994256429251502216),(65,105325098482642544379115012046137506959839653272070061115478573129),(67,111225344855152482161532969),(68,9408839382824167743641),(70,71939277553794800009076881),(71,633902377584552682065306575001),(72,224308895670348),(73,1144051210053410985),(74,27038940069580326877654232629610338278855155957764),(76,1153061708849864894),(77,6789090944638450384917),(78,9187383873398870638745),(79,99135754527523827859398663),(80,8458079272323211474425080113676294),(81,5192928283219350930101361469464729),(82,108202919607636518030991401),(83,1416251145018555525102685039482850507441192966),(84,3300651863962442258184686106010718856999387140),(85,841829453106500179803148173316),(86,62870636590031125970272392),(88,8560320675683117637768),(90,106113676853272),(91,1153058406086811800),(92,136901479964784),(93,1153058409308160169),(94,5071211535724598421478847825551515),(95,77380624522814936037769240),(97,67102135280663800793260189),(98,141298586419288),(100,7748194939520871445319630086266908),(101,32644834516288609951588393),(102,102767254987942246469640212),(104,8892362069009889566873),(107,15717068780756244143063044),(108,86321931657350),(114,42208039780445848928763135008051560607),(116,1148554809747873961),(117,1044961022799356073),(118,1148554810352246968),(123,1121528812863422633),(125,1031427681043259561),(128,1130533264413204676),(130,3813548622131431906525350036439108),(131,98966516727829),(134,1026919681288339477),(135,77380661402825276366692511),(143,31435797948637401898582036),(144,31435539694223120019259400),(145,11806335077677747380245),(146,105015642783903),(148,140203102052543),(149,74357830281905344559308966),(150,21103604053774806068800322108309798918),(154,9224371956933029240979),(155,1040432681274745001),(157,111225344864159680946511889),(158,72846340961473086442889385),(159,9445854497302006792344),(160,1245239),(161,51346482229181197847209889170368790536),(163,1121523315305283753),(164,5192762379606865021731409528291401),(165,8458012419329628275754555672772614),(166,3023169),(167,1144000075715223573),(168,102768177415220682737557592),(169,77380439695054889046949912),(173,55314591963022661089927189),(174,1085493419445657764),(175,9445818459158333653161),(176,9445602261633785389209),(177,279807093712908628154984661040),(178,418877648245268486),(179,1490975),(180,8744788114220317450372),(181,828761848245624985),(182,1040457421158785193),(183,9371842310234642309262),(185,130307497345198),(186,77380439969805804411355160),(187,3320765254175459262470),(190,74659729681887830950191268),(194,574473093789347045242760929446),(195,1012724416483326093371608711174),(196,11363649248705133256724),(197,761189707597398068),(198,111225344837133136722001948),(201,8449514110451293954201),(209,132503634845865),(212,13134550210374361489413),(213,9445854487954077450393),(214,5192928283214332830174985457311797),(215,3726638649896664727557),(216,6936804533563708219540),(217,42207857218949957472717436196117356701),(222,77380661402819226435420318),(226,31435797993687144550998036),(227,75264044833085625088704680),(235,108203030288100962167349295),(236,1245273),(237,31435797948640150811910164),(238,16712130686),(240,5192913423102770196023201657725076),(242,32644834507279763644162068),(244,1153058405147148342),(249,9445881489759759949993),(250,31435797993686594795110436),(252,250081419057316350360830394372),(254,1992487067235167412230),(255,99517144563764),(262,833265998501306502),(263,9076843046387611910255),(264,1148540514352070815),(265,11342250036),(266,4685941425714227699774),(268,315812612174597928253548054342887035805716),(271,1080995317645164711),(272,15680241429891399876656),(273,172880724408528169120878147695732911669254),(274,9408924951217289207977),(276,1491102),(279,8376949634513990107294835675668521),(280,1148550412037005503),(281,115457101755155197461012511),(282,9445881518898831409310),(283,38387195256937462955843604),(284,9445854487954010316969),(285,122610379227292),(286,130307094978716),(287,77378373745326616365834400),(288,6287861431433450082987026082316294),(291,619027450555899340452879655069),(296,8744747577974843482260),(297,16712130585),(299,9445602261634724995232),(300,1153043558853689374),(301,8560226109437798056007),(302,1333122667058069511),(303,103064911087296948547690516),(304,239479467456824648349209339765881307273126908797321237),(306,762589200042650528713487319046),(307,1535797299304448062),(308,2576116111964812255374536174092313),(311,136905707159616),(314,77380476912868189261078709),(316,314470926191642825358326612016),(321,10469416981),(322,13134568226422474448932),(323,1153058406153371748),(325,38387564200847579227430974),(326,1416251145018555525102685039482850507776753670),(327,819754098428919829),(328,1638489),(329,36906663040680871680211376486872105482689131675673),(330,7221171701023459685195565819568149),(332,69218419646861845674139796),(334,77078208559975535243395237),(337,3394597255470179975188),(338,1040457421158686884),(339,132504104681649),(341,38385793133245025526792196),(342,1040457419345928229),(343,18481884193362856834610301892897669561993338897022743711219716),(344,108203546837467422882455593),(345,435612606965040863805064487948814198652934),(346,1153061707842969759),(348,11363487112520941248532),(353,140202699489439),(354,71946493673769882459112421467768373254),(357,3023157),(359,1121496924073304223),(360,31435318265738591692029960),(362,1819489987679658030),(369,77380439978821253425856566),(372,1112516666678870180),(373,1153058409308299417),(375,1153058405147156582),(376,12080840725),(379,1085493417432391844),(380,1535763210618421277),(381,3320765254175459565586),(382,3394597262067451183133),(384,9408961004756541432034),(385,104465954168998),(396,88520953937948),(415,6752283043033477537945),(416,9408839379524223492253),(417,229263006171156),(420,1022594089789506730268472172638),(422,9445854489602203369526),(423,633900563125844532806663569432),(424,77380439960798605022396440),(425,9371702663459204046949),(428,628940642424331266672850886798),(429,26598766387497142648471569),(430,1153058409375260853),(431,812122821762932697843544432657),(435,71632692198860400835862569),(440,172882219850902846030358025398420930732052),(441,68457533952727112342582673859970367516),(442,1031430430090764457),(443,68626101257039462554892436382337654837),(447,12685000861),(448,5192928283521803727896964444176541),(453,3481969),(460,72846340961463739788607647),(464,136127569736823461263822020091935822331910),(468,9445777926761687392457),(470,92919001325640),(485,140200551833772),(491,633902378211913122306214772894),(493,628948804001824279672353259678),(563,224306412503116),(581,140751247286460),(594,15237582624165078884425),(603,9445881487560468258997),(620,72846340749789059542712456),(638,1878041181351747609),(650,15495814512753783824410),(654,8560158544446727987336),(766,633898146676441616215547707565),(798,7261835529744121302002566739337252),(829,1153058959735431388),(842,9187591057124946780308),(881,1153061708313116862),(882,4624934140076169162931527503552660),(888,1148554808674230456),(889,140204444328124),(895,229254349127700),(897,218254266122244),(898,257510268550930178411675828260),(900,222652312633348),(902,229254349127748),(903,76775866208405513500532884),(904,3481897),(907,2793769),(925,2109588490735310581555671108583432),(926,3514649),(927,3547417),(948,3449129),(949,12544911999784931786840),(950,3547433),(954,128452426897000134244352014),(965,222657145061452),(967,279804976653788186214161260582),(971,3547445),(972,2548009),(974,3137847),(976,3449175),(977,3547447),(994,3547457),(1009,3481929),(1012,224307217989731),(1019,60487095108637490171915278097915912212),(1024,279807698323500489295457026068),(1025,3449173),(1027,32644834507276465109278756),(1033,3514711),(1036,1040435979876753580),(1041,9408870908021760762016),(1044,881506399244266231986032812052),(1047,107598382910851808959569961),(1048,126034354072493372836585513),(1049,1026930674324283433),(1050,1955584580685928644612),(1052,3416421),(1053,3481957),(1056,10957861432924002099238),(1058,314470019275912684102266372134),(1059,3481959),(1067,762589200042650530363560067078),(1073,99136086627472196929921094),(1077,227057339220018),(1078,8560329705973257527465),(1080,9445858997602831007948),(1085,8449437547607555735699),(1090,7969898772228406386757),(1094,77380661380311127192035504),(1096,77380661380311127124476073),(1117,98966515687445),(1128,869299739899117598),(1143,833265441161150488),(1184,8855473083358559150134),(1186,69823140833611887920095368),(1187,3023205),(1188,3383639),(1190,3383607),(1192,1071984270166614182),(1193,14093884496544566927422),(1195,186923151335444),(1196,3383679),(1197,1067452075250319412),(1198,17249017920),(1199,9187523502580310417472),(1200,75264524646615216928915640),(1201,833250047998459944),(1202,136903761535048),(1203,119307280253000),(1204,119305065267224),(1205,140202498072764),(1206,9445854480807251869865),(1208,3468402265406323589140),(1210,1391648023146627120),(1213,140202498072757),(1214,7969822171451248672808),(1216,972846796798476360),(1218,1148519072331514015),(1220,3416405),(1222,833201119059836952),(1225,1337598229742911508),(1226,140754603049148),(1227,14093884496543291547703),(1228,1724914395572043824),(1230,125352446599271),(1232,160950945671151468505186172948),(1234,1112492474403037332),(1235,106115355779241),(1236,8006697660043565269044),(1237,6825997952931338715164),(1239,8191070527389791625358),(1240,1153061708850118846),(1243,59152937982236026147248892085931458596),(1244,3023207),(1245,1153054011127726268),(1247,3320765255823988736044),(1250,846777897163399315),(1251,140204444467390),(1252,1121531560635736217),(1255,77380661380311127191584943),(1258,20737630296),(1259,4464508412845046923284),(1260,70124745022643199228035236),(1262,8855464075059792781364),(1264,9372026978707803414633),(1265,8855464076159304409142),(1266,1153042463503818926),(1268,3416373),(1269,1153054009516851357),(1270,2793781),(1273,3246933231987669106708),(1275,31435797993684394429415444),(1276,828762948898103444),(1277,855785096552505513),(1278,279804976653788186213557207060),(1280,3514709),(1281,140204444549304),(1284,88521223381022),(1285,140752253198397),(1287,9371972920119112179817),(1288,1080989268317249641),(1289,1080990362527146085),(1291,8412616116501197168692),(1292,66526359617556),(1293,8120729620),(1294,3383655),(1296,72846340749789059542728840),(1298,8855464068462723014696),(1299,8523301086745796616327),(1301,9445602261634255134873),(1302,1121498015665127448),(1304,812119194395110487953636663321),(1305,2576123542324171682469133957726216),(1306,3449161),(1309,3320765255821304053764),(1310,11363649242107861958661),(1311,12685058222),(1313,1031424932129874068),(1315,1044961022799618244),(1316,1044961022799618212),(1317,1396149973036736550),(1318,107598235332395619655786537),(1320,89464680070542517336350758),(1322,11437553318590417379366),(1323,107598124629397786098835497),(1326,77380661402821424854696095),(1328,1531279404817907785),(1333,846777897297813668),(1334,1950092727203282982),(1335,1040433780048076967),(1337,8449455563656272453805),(1338,1044961022799282245),(1339,1044961022798503973),(1341,1080989261941514281),(1342,1157562008733728868),(1343,141303955308656),(1344,2190757759251544668352068463411268),(1345,2924841),(1346,1121499673590669445),(1347,314470925933212749247080030237),(1348,1387137825643986969),(1352,1044961022799356068),(1354,1720444882952634419),(1356,9187383865151929393300),(1357,124523528839379409598750790),(1358,1121523316177961144),(1359,1121523314298650777),(1361,9187564047075007660208),(1363,6004048852978029620291194046455844),(1364,9187586561773535666329),(1365,1490969),(1366,1491096),(1367,1153058409375654104),(1368,115461676867485037075882078),(1369,17249017982),(1370,1720444884831707167),(1371,1121500773102272665),(1373,2292130184724220264900957787332628),(1375,89466672372950071207338009),(1379,846777897163571333),(1384,1121523316177813670),(1385,1531279404549349396),(1386,8412562077158187901096),(1388,9076694401758298259591),(1389,1144046262788087982),(1391,8781695141208258961583),(1393,279807698323500495343442067494),(1394,15200626083974682902576),(1395,13171484235866900856880),(1399,7221171701026411524565569530273860),(1404,8523224525002509770911),(1407,9076843046387409870919),(1408,1035937876733272169),(1409,1153058959735431356),(1410,1148548762366910654),(1411,9445602261634590703764),(1416,1080989263015518249),(1420,38387453479834795660148768),(1421,15975348768584749056008),(1424,13208364209916567396390),(1425,1040435979876753589),(1426,8191183131675536392351),(1428,815235655193903236),(1432,12953559214),(1433,77380366227897947212153013),(1436,1540287703718494281),(1439,229254080528404),(1440,31131979875570177766735876),(1441,1153061708849987774),(1443,10921224649951651635236),(1445,12101519019901194674201),(1447,4021840617514677665836),(1448,100617461932185),(1449,140750105714781),(1450,140752253845691),(1454,9187564042126399799464),(1455,14094708658021262041135),(1458,106115691372716),(1459,13208440776058035019846),(1467,9076843046387410583591),(1472,9076667380160534036652),(1473,1153061707239055519),(1479,10330573020586693566469),(1486,1157525167309062198),(1487,13134550210374026240036),(1490,141295700803648),(1494,140754267373677),(1499,89464348029139843910148101),(1502,1720444884026376251),(1504,1819489987478298665),(1505,74357830281905344559374511),(1509,1062970470016843933),(1510,13245230645675735433224),(1512,633899657944396606092508446908),(1513,1153054011127464123),(1514,9076883578782177681577),(1515,9445858998149767930030),(1516,140204444582076),(1517,609136019352261012153051709574),(1518,15532901661179784798246),(1519,633902378359608698477062373582),(1520,77380661420849022000029855),(1521,9408960999255694549160),(1522,1148554810352271576),(1525,11437445232199360462895),(1526,1819524072808636460),(1527,121504155762756),(1533,1153061708312797356),(1534,1148550411634352305),(1535,1121531563320475832),(1536,14093884491596093440062),(1537,633897844075997771393242734740),(1539,30225949719762040749342724),(1540,10920940892388331790341),(1543,1153058409375654072),(1545,9187302805307445731481),(1546,1062977070912282788),(1547,1121531563320582328),(1548,1035953266741813289),(1549,1121526065091354820),(1550,1860043277731438630),(1552,27447730180),(1554,3800484191129942917140),(1558,13134590746619634556964),(1560,3246933234736448290836),(1562,74357719601440902302261449),(1563,9408884439714182586569),(1564,8449455563656138137748),(1566,9445881521099398504670),(1567,1387144422915194909),(1571,140203907670206),(1573,1148553161084362911),(1575,8117414155483744403489),(1576,9187325324955051303060),(1577,4501446939737518915604),(1581,186931808337940),(1582,1153058409308528856),(1583,70124818773587398310961287),(1585,1878068121399910453),(1590,11806488200064943972400),(1592,111225344864159681416273961),(1595,1148550411500036253),(1597,1062977070777794597),(1599,1121523865061089433),(1600,10921224649951651635208),(1601,7969898764533436194951),(1603,140203907653852),(1605,140204444418232),(1607,1121531563320606904),(1610,1040432681274720425),(1611,1121531563320598712),(1612,1121522214787014809),(1614,905316443633033348),(1618,51509674085803495879067913687473897476),(1621,8892371076208741654664),(1622,8523251547150365376678),(1623,9408911461862038323398),(1624,31435871794173687508795433),(1625,1837528577726980174),(1626,9408924972660920205478),(1627,887308094182588581),(1628,71335183677961894706446504),(1632,224853684822022),(1633,1080990362527146057),(1634,210015244632155),(1635,1153058958325833902),(1637,6789217068525815013509),(1641,2140070035821533741060),(1647,1044961022799421613),(1653,84628054310746983263010821),(1654,6789163015433339699335),(1655,1148554810352263394),(1656,1121523865061089449),(1660,2941237),(1662,75564874335441879613825181),(1663,169880721227796),(1664,1121531561642565785),(1666,112163609419941),(1669,869295345544569001),(1672,77380476890271016085127188),(1673,1121531563320213673),(1674,1535784104560762918),(1675,71335183677961896854094021),(1677,4259861581899182231492518598154868792179605508),(1680,1783461190794838047),(1689,1148554810687865054),(1694,30830486416546749686530052),(1695,4685900878472160854060),(1696,122610379243678),(1699,75264192533139553281425462),(1700,136905372393641),(1701,30829305680793252013326340),(1704,1121523314298642585),(1709,1130504673822081193),(1710,38387564200851427920691238),(1712,77380439978821254500040758),(1713,1720444884026515518),(1714,136905774579814),(1717,14832746653),(1719,122610379243724),(1720,1153051260670673052),(1722,71939646596761015184359593),(1729,1121528812863422647),(1730,1071983720276615337),(1732,11437445230550093045801),(1736,38387195256937462955900969),(1737,1040435979809603750),(1738,1062977070778040357),(1739,71335183677961894102401192),(1741,188029843783768),(1742,846828064673895681848946450520),(1748,1441240395807178800),(1749,1112492474403037348),(1751,123324527485173324740878398),(1752,11806488200064944005168),(1753,3800484193328966434857),(1754,272378244514577812723161440294),(1756,1387199398966370324),(1757,34156176249234388490338350),(1761,59485062437019034444343754795411193860),(1762,89464348029149190027550728),(1766,1720444884026400827),(1769,13221437460),(1772,108203546837467972772610086),(1785,69822218406319164579029124),(1786,418884248603820060),(1790,96716463925149483609071637),(1794,191321265004572),(1801,1716580602595712483079160352516826273910212331757895843844),(1808,11363487112520337170452),(1809,402913099869169875388582631721283182804996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s801280 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2454020825304dd 0x81630f86588083 0x94e06a8cff1479 0x158c01286bb02b1) (w 0x9f40b7426f8ace 0x106c1c3848a8543 0x158c2b2802d196e 0xb5e2a485f50b7a)) (q (w 0x2c1a017c041005d 0x35c20cdc19b01c2 0x94a16cc563082e 0x47e06a8413023e) (w 0x37e20c80df04dd 0x5a62b181690acd 0x196a020c0411261 0x2ff430e8c470462))) (q (q (w 0x15242fa82d88463 0x10640e1856684a7 0xb66245841a84df 0xa7c1ff430b8386) (w 0xc6e00c8b65053f 0xc9e49585b111cd 0x105c23784c90cc5 0xcc62b186af054e)) (q (w 0x15242fa8b0317a6 0x20ca1a2c593064e 0xd141a3c8e505ae 0xd16017804105a6) (w 0x164c32d85f5064d 0x28ac12983268697 0x18841a542538b26 0xde4598834b854e)))) (q (q (q (w 0xd16020802f068a 0x239a1b7cb111449 0x2d21bdc92f0b6e 0xd141bd438582ce) (w 0x4f21a2c02f0082 0xe9e0f3821b00e6 0xcbc15b8405070a 0x196c2fa81c8870b)) (q (w 0x29bc31082170042 0xe141c383791662 0xe1619782d3056e 0x59c197816111a9) (w 0x24220b3c32f047e 0x59c05a80fd008a 0xe1448f832f0d96 0xbc2c988ad068a))) (q (q (w 0x59e4d3821a816b 0xe1c1bc8a6f075a 0x164c1a2832f016a 0xcc205ac8ad005e) (w 0x17d45818bd30cea 0x2d605a892c847f 0x8fc11883531271 0x24fa198c593068e)) (q (w 0x35ba1a2c8f10b6e 0x123c0948b430132 0xd1e341896b132a 0xcc6198836f068a) (w 0x16c432d85f51271 0x8c459888f10c42 0xd4e1bc8593054e 0x4a4598862b1609))))) (q (q (q (q (w 0xcc41a9836f068a 0xd4e11889328663 0xe1649785a91255 0x25ac5a185170469) (w 0xcbc0b086830252 0xd4c1c28933046b 0x18ac2c443ab8b26 0x15244948683075f)) (q (w 0x85c10d81c900e6 0x2cc44d38a6f0042 0xcbc1d5838706f2 0x8616985930662) (w 0xde459882a7139d 0x16dc49d85f51606 0x72635685931832 0x22b405a80211259))) (q (q (w 0x22ba010c041005e 0x22ac451823f0b62 0x16c447d40b58b26 0x237a1d5c32512c6) (w 0x247a1d8c8fb0b62 0xec456a82a704a6 0xc2c47b42538756 0x17d411f85650ac6)) (q (w 0x164c05a82530a92 0x2d60108041005e 0x94e47f85b711bd 0x10401780b506f5) (w 0xa9c310865a816b 0xec41298b310bea 0x164c05a83790706 0x2d60108041005e)))) (q (q (q (w 0xb2400780db05d9 0x32ac10e83dd036e 0xe9c48f8073144e 0x23bc1ff88ad02c2) (w 0x84017859311f2 0x2d415b81f70d96 0x269c5378216836f 0x15241ba81b901d6)) (q (w 0x23e44778385042f 0x1040db81f70b26 0x6de01780b50042 0x23dc197807302cd) (w 0xde41c18a6f114a 0x164c05a81b7070e 0x2d64968021005e 0x23c411f85b11271))) (q (q (w 0x6de2c982311252 0x2d0c04c81971a81 0x4a4341897b1046 0xc940db836f068a) (w 0x72447541298662 0xe0c0944197927a 0x2772094c1970662 0x26520e4c903046a)) (q (w 0x27844bd8089047a 0xd4c0e4819b042e 0x24d2044c32f0b26 0x23f40c982251426) (w 0x66e197893d1246 0x29bc47b80730435 0xe1c1bc8383134e 0x4a4197819b0112)))))) (q (q (q (q (q (w 0x164c01080b5115a 0xc2a010c041005e 0xb5c2b285630706 0x23b447485490bea) (w 0x158a044c5931602 0x5742fa81bb05b2 0x164c49580b58a92 0x3f418d890e8253)) (q (w 0xcbc0b080eb11b6 0x4a450888b30a92 0x283a094c6cb0b26 0x66e2c98231016a) (w 0x28444598235127d 0x1352094c1290336 0x196c0ce84850952 0x17d44dd84050cc6))) (q (q (w 0x22c449a82b7065e 0x2242c981291986 0x10dc2dd85b50b5e 0x22bc62f84328253) (w 0x196c6ba85f5094e 0xadc59886210cc2 0x6761bc838714de 0x24ba0ddcb651031)) (q (w 0xc0c486419d833a 0x196c13b827b01fa 0x58459885f511b2 0x22c449a82b7065e) (w 0x224094819d1986 0x10dc2dd85b50b5e 0x10401785930042 0x4a637c837a8043)))) (q (q (q (w 0x24ea0cec6f9125d 0xba0e4c8eb0b6e 0x4a601080410252 0xcbc376808111a9) (w 0x3e400f408181fa 0x20446182bd01a6 0x153434780ff10ee 0xcbc0dd89088103)) (q (w 0x152407580730102 0x1be41c2891f0b26 0x194594408191f2 0x28442c98ac705da) (w 0xb24537816680cb 0x2844039851d00ca 0x22b41978081042e 0x8437686f90082))) (q (q (w 0x19601785930252 0x29bc10d83ad1159 0xe1c1fd837907f2 0x164c094892d00ca) (w 0x24ba032c021005e 0x8437c80650b6a 0x18f2010c02f0082 0x69c3cf8711108e)) (q (w 0x8fc457402f857a 0x23a2032c8ab1166 0x20647288ed047e 0x26ec6b884850cc5) (w 0xadc515892b0bea 0x24bc19780010b26 0x42c980650102 0x16942ce8597033a))))) (q (q (q (q (w 0x19601080410002 0xb7a094c9ab113d 0xaf409480d313aa 0x196a094c361131a) (w 0x24aa0ddc16704ee 0x59c13b865b0bea 0xa9c473891f00e6 0x250210dc0010b26)) (q (w 0x59c46d81df01fa 0x2494476807302c2 0x164c1bc8b310436 0x15b409488ad0002) (w 0x16742d280650712 0x8402080010b2e 0x2cc44d381ba8253 0x258c47f895b00e6))) (q (q (w 0x4a447b88a511be 0x164c032838306f2 0x42cb859d0b4a 0x16740ce80210082) (w 0x19601080410002 0x19402085a30001 0x2d4c41440218042 0x27a44c4883909ca)) (q (w 0x4a61388ade80cb 0x32b20b0c5c70461 0xb1c0f38d0b16ca 0x7ac12341678646) (w 0x16320cec687061a 0xbfc4a8822b0542 0x174c11f41bb859a 0x241c487890b03d7)))) (q (q (q (w 0x247c0f5892a8437 0x42db85b1125e 0x8c61988196844b 0xde4496834b125d) (w 0x169411280011662 0x89600081f70b6e 0xefc46a423591ce 0x3c4484831707fe)) (q (w 0x24bc11a80f5056e 0x3bc0088c06846b 0x13940b4847901e6 0x21dc50d8989080e) (w 0x72434780cf0a92 0x42c988df11d2 0x641de829e847b 0x43414788fd062e))) (q (q (w 0x33aa086c103019e 0x286c4408c070e7e 0x148c37f423f8d1e 0x12c347823f10ee) (w 0x5e407980ef01e2 0x434555831704ae 0x167431c86cb047a 0x12e07a80010b52)) (q (w 0xc3c1638cdf1701 0x72447085490d0e 0x278a086c59311d2 0xc8c2c98941042e) (w 0x3ec0b389348393 0x18e4025810d0392 0x3d400085a90b3a 0x65a025c225046a))))))) (q (q (q (q (q (q (w 0x164c04081b70b2e 0x241c0b0890c8103 0x3c446841619222 0x3d40b0831707fe) (w 0x58615b80010b2e 0x65e49c81eb1251 0x65c0f980f50435 0x206000808102c2)) (q (w 0x24fc0f980f5121d 0x278a040c08111da 0x5864888941068e 0xc5c49480451279) (w 0x8c407a816103e6 0x4040859d0c72 0x278410b893c832f 0x7240f983230b26))) (q (q (w 0x18e40cb80f5021a 0x404085a90b3a 0x286a025c2250096 0x20600089d70aa6) (w 0x12c020410d91f2 0x3d4010404b8042 0xdbc1a588ea832f 0x6120dbc5970a9a)) (q (w 0x24220c2c31703be 0x6dc4d38185021a 0x22ec00085930a9a 0x6de3cb8db8821b) (w 0x57a0c2c1851215 0x1a3c20388770686 0x61445d815f9436 0x726000859301ea)))) (q (q (q (w 0x7ae18b8b6513f5 0x101c44081b70549 0x44a08a1b0d1e 0x3d40c2818b03d6) (w 0x43447389a70392 0xd8400085931662 0x40c0058379070e 0x8941c183891176)) (q (w 0x2e01080410096 0x239c00085b7125d 0x1674022892c8097 0x2424497891f062e) (w 0x8407a804b0002 0x2c37686f90082 0x12e2d981da8017 0x2d432d86211661))) (q (q (w 0x23f44ad82b7016b 0x4362c98a1711fe 0x242c48685f50169 0x57c49a40b5856e) (w 0x164c05a8317027a 0x3ac0f5413d8002 0x284448785490032 0x168c365813d1986)) (q (w 0x16bc2c985bb0112 0x3d421b80010b6a 0x168c044810d019e 0x42dd85b50b5e) (w 0x2c21b80210082 0x4a4316803e821b 0xc5c00c8d8503ce 0x23b42a48b9d10da))))) (q (q (q (q (w 0x330c50880f50b26 0x10400085bb0b6a 0x10dc010810d0df2 0xaa01fc6cb0016) (w 0x242a015c3230372 0xac49a816701ea 0x16ec1c184370112 0x168c2c985af0b6a)) (q (w 0xac476410d8002 0x164c08686f91422 0x10400085bb0b6a 0x10dc010803f0706) (w 0x7cc49e402b8016 0xfe2c9819b016a 0xfc0b081f3127d 0x16bc04485a3032e))) (q (q (w 0x16d42dd802b174a 0x104000800b086e 0x7ac05a890e807f 0xfc1c38b3101ea) (w 0x2242d185930042 0x16ec0158ba50b5e 0x400584370b6a 0x275a005c9150082)) (q (w 0xeba010ca1b055a 0xae341822b14de 0x11bc01fc417148d 0x19d40758d5a8083) (w 0xbac19b8c0e8113 0x43617588ac816b 0x24c2094c5270d89 0x674461410d821a)))) (q (q (q (w 0x2a2417282bb06d6 0x1ae427288090f2e 0x4f62fd81250a3e 0x2f44357842f08dd) (w 0x4f62fc813d0d8a 0x27ac23784c90409 0x1e5c172836b1186 0x147c35784e51012)) (q (w 0x235409e86c90d86 0x23e417881a701e2 0x40c1ef867f016a 0x67209ec9310016) (w 0x4f4086415f824a 0x25a40818504821b 0x4360868927155e 0x4f62e285c7124d))) (q (q (w 0x43609e810d1255 0x11c1cc858508b1 0xdfc461817f0216 0x3c446a86210c9e) (w 0xfca0b0c5fb0016 0x22742688aa304fe 0x1e5439e810b00a2 0x59e17289e90f7e)) (q (w 0x13441bf82a91545 0x60c0bf889d1186 0x124a0b3c36102ce 0x11bc1c984cd049e) (w 0xdfc68886af0d62 0x59c310861f02c2 0x139c27284070a3e 0xb943ca873d1402)))))) (q (q (q (q (q (w 0xf7c47c82f1034e 0x25a417583610016 0x2c1ef8aaf016a 0x91432d40b5827a) (w 0x2d449841618bf6 0xcda05ac10d1256 0xc84282410d92ce 0x4345578c0f02cf)) (q (w 0x2d44938c0f155e 0x2d609e800b07be 0x2d605a86f51261 0x8aa086c61f1869) (w 0xf4c625813d99fa 0x1a0429381bd0d5a 0x17ec37a86ad0d8a 0x32c483418597b2))) (q (q (w 0x17a42fd864d17f6 0x2484491892917b2 0x62e37a85930bba 0x24ac414859b1259) (w 0x202440287971076 0x1b142f4851f09ca 0x33c49986ad17b2 0x65e340869912d2)) (q (w 0x2f940cdc965066d 0x62c0cb89331406 0x1bd405a800b07be 0x14ac28b89c68317) (w 0x17ec19b81850796 0x2f6437986c51352 0x17743568a0317ca 0xf7c0c588f71206)))) (q (q (q (w 0x1fda0c2c6f50016 0x1e5c41d8c2110a2 0x104c2728809100a 0x69c2a289f7081e) (w 0x20d20c5c59b019e 0x9543cb886b0572 0x1564115883f106e 0x17a42fd86a30d62)) (q (w 0x62c28f86c90d8a 0x15144fb80f30826 0x24ac49681a70b36 0x33c00586f50c72) (w 0x1a0437a869912d2 0x65e2ee891e8317 0x36220c5c0b50316 0x6de1cf819d805e))) (q (q (w 0x6f64908923120e 0x24b42cd80cb1211 0x72637a86c30bd2 0x66e34d819b0d31) (w 0x66c33681c91255 0xf7c0c581bd0bba 0x61437a80b50016 0x18945fd418591f2)) (q (w 0xa120c5c37f0722 0x17a441d81bd8b36 0x69c1728d110f26 0x26820f5c6ad0393) (w 0x72c084830d072a 0x1c245e082090406 0x1c4407982c1057e 0x1a8c3c9841318a6))))) (q (q (q (q (w 0x72417289f70cee 0xd840d3859b0a8a 0x24ac0e4c0cf0016 0x7ce3408969125a) (w 0x248449181c91155 0x1a6434e85dd0642 0x1bd405a868103e6 0x280c45b4185830a)) (q (w 0x7740cd41c9866e 0x65c37a800b07be 0x24b40db8908832f 0x6140cb892b0016) (w 0x2fea05ac8f9016a 0x2d449841858c9a 0x114c1218662816b 0x306c0cbcd970aca))) (q (q (w 0x2abc68b85d10a92 0x7ce2e885491836 0x19b43378cb91605 0x8162e886f50bea) (w 0x12240c5823b04b1 0x2654688819f0ad6 0x1bd42fa89330d5a 0x158a10bc2f50ba2)) (q (w 0x230a0cbc5d1032e 0xe8c1bf83e902fe 0xd8442b82550502 0x17d40cb86751606) (w 0x174437a82050d32 0x3cc10b891f0572 0x1f143cb896901e2 0x2d7428f84e51012)))) (q (q (q (w 0x174437a82050d32 0xdfa10bc0b50016 0x19d432c8b030c4e 0x22ac6b581970992) (w 0xc8410b80cf020e 0x1a6460b8b5d0bea 0x2d42e886f5040a 0x3e41cb8cd2832f)) (q (w 0x6943d18d8917d6 0x139415188090342 0x2f841bf41a1857a 0x85e2fa86ad132a) (w 0x2c1ef81970335 0x2d42e886f5040a 0x90c2b240b591f2 0x2d449841979b2e))) (q (q (w 0x1abc29386c6816b 0x2d605a88e68437 0x1a0434d81670d31 0x6162fd818482cf) (w 0x19a416082bf1b85 0x16cc0d38806844b 0x17a420f8a808463 0x2a8c32d8cb50972)) (q (w 0xd54115826d04e6 0x1874623854302c2 0x8d637a85c519de 0x59c499818517b1) (w 0x59a0c2c4370dea 0x7f211dc6f5086e 0x203404f84f10a6e 0x24b421180310fbe)))))))) (q (q (q (q (q (q (q (w 0x102c067823b0b8a 0xbd437a85b303b6 0x1ac45e1822a847b 0x8f4495423f8cea) (w 0x11d42634185830a 0x11142218e0500a6 0x171449684231962 0x33043fe88250476)) (q (w 0x20c406987df013e 0x18e42d981db0816 0x6160c2892b06c2 0x1b142f4851f0461) (w 0x196211dc6ad17b2 0x150c30f8587094e 0x8c40fa846f0bd2 0x69c2d9851f0a4e))) (q (q (w 0x9cc0b7423d8816 0x8ac257812b0487 0x1abc35885fb08de 0x1b143648bd10cea) (w 0x27ac11d867f047a 0x16cc0ed80d31186 0x67449685c50dea 0xe7c07e88d50632)) (q (w 0x8ec499890905e2 0x16cc0ed80d30dea 0x24b211ec1850016 0x1bd449981ad046a) (w 0x2d42d9823d0816 0x295c2a1812a835b 0x24b441d867f0b8a 0xb7431e81cb0f26)))) (q (q (q (w 0x230c15e8a5506fe 0x1d9c3cd81a71212 0x16cc1b088311086 0x102c069823d035a) (w 0x61400585b303b6 0x61647c892b016a 0x158c2b2848b1a09 0x17d437a8b030cea)) (q (w 0x33e416e41ad8ba2 0x15ac2a1819f0afa 0x17440b341db8ac6 0x8bc3ff42358dea) (w 0x230c10b84e11266 0x76c06988d5080e 0xaf40e881a101fa 0x24b448485a70846))) (q (q (w 0x7cc28f800b046a 0x8142e885f516ba 0x10dc0d683610dea 0x239c05a818511f2) (w 0xae442b40b59262 0x6b62de8c14830b 0x24fc49c85ad04bd 0x34cc314846e83b7)) (q (w 0x2dda0edc67f03b6 0x19d452885cb085e 0x24fc49c892908de 0x76c2f48bd90d86) (w 0x76e404876d0cfe 0x82445680330519 0xbac52885ad034e 0x24bc48f892b052e))))) (q (q (q (q (w 0x14b40ed85330a5e 0x20243b6800b09e2 0x24ba019c7ff1292 0x76e272825f0b5a) (w 0x247c52885cb16ed 0x17a43618675125e 0x20243b6867f03b6 0x24ac005841f09ca)) (q (w 0x2602019c4e50066 0xbac17841f392d2 0x69c4954235923e 0x20241b0879705ca) (w 0xce11a84e50066 0x8f649f8e231279 0x15640de85ad1275 0x19a411e8bd90bd2))) (q (q (w 0x69c17282a306c6 0xae4402883b0eda 0x6f627288090f2e 0x47c2d6859b1275) (w 0x69c15182c1037a 0x8f6190869c837b 0x182433382c10099 0x69c0de811f0546)) (q (w 0x24bc495892d0b42 0x215a026c4e50016 0x16842be82550856 0x24dc49a8b4106fe) (w 0x69c33482c1057e 0xd8417282df034a 0x1e5c50e82b9009a 0x2c27288090ffe)))) (q (q (q (w 0x6f6340823c809b 0x242211ec5ed1949 0x14040de424586ce 0x91e49288b3121e) (w 0x25a40db81bd1211 0x672127c92d05e2 0x17920cec099072a 0xc840de82e30a02)) (q (w 0x19f40ce890884a7 0xbc44b48933037a 0x134067892d08de 0x147c29385290066) (w 0x93a0cec92b016a 0x674495824f819e 0x149c2948033009a 0xce00580b50a3e))) (q (q (w 0x69c0ed8a0b05c9 0x139440487971256 0x1b143568932809b 0x3c415a88d4833b) (w 0x6740f9893306fe 0xe546c942578ada 0x29440c686d70396 0x66c3b3885f1126)) (q (w 0xa5c2d685cb00ca 0x19dc351892f123e 0x2c33f83df0d8a 0x82408488ac84e3) (w 0xa5c2d689fd05d6 0x1e4c388892f123e 0x69c138836105ca 0x95c49582718016)))))) (q (q (q (q (q (w 0xcc09c80b5009a 0x24b40f58932809b 0x13c20f5c19d06c2 0x252415c88570072) (w 0x190c434885d0f2e 0x15041ea89b10c0e 0x11ac12a8bdf0a5a 0xd841bf85e908d2)) (q (w 0x19f436286c110e2 0x24e414b85a10d5a 0x2c0f58937126a 0x19442f864284af) (w 0x24b414b85ad0c12 0x2c36485e9125e 0x2d9c0c680c880cb 0x24bc49682970b5a))) (q (q (w 0x280427284e7081e 0x1e5450e89590716 0xd84172878d0f26 0x19600581a700ca) (w 0x2d402682571256 0x7f2026c0330272 0x2eb40654257873e 0x24ec12386ad0b36)) (q (w 0x9143604247927e 0x24cc4b486ad037a 0x91c2d6892d05e2 0xcc0268235019e) (w 0x2a019c92b016a 0x8d4019892b049e 0x17a412f4033809a 0x232446585ad17b2)))) (q (q (q (w 0x69c172836106d6 0x13649588090f2e 0x14b4243825b09e1 0x1ab412c86c110e2) (w 0x24cc2e580f501e2 0x824023891f03e6 0x1e343c989490e22 0x6742d6836105ca)) (q (w 0x139428f856d034e 0x24bc14b84e7080e 0x676495800b009a 0x202446187971c41) (w 0x5fc456424589ca 0x24bc48f89fd05d6 0x91428f827106d6 0x674495800b034e))) (q (q (w 0x7aa0cec033016a 0x134272892b0a3e 0x94c456404d8016 0x27f40db817f1212) (w 0x1941b5892f125a 0x1340d382450a3e 0x2d40ce892b0016 0x3fc11e404d8066)) (q (w 0xaf401781d10196 0xbac0de88c7117a 0x230446285010b5a 0x34c06a81071192) (w 0x2c05a8033009a 0xce5738c2c805f 0x239a026c1cb15c5 0x49440c402f805e))))) (q (q (q (q (w 0x49433c81ba80cb 0x472065c15f00ca 0x256468d41078642 0x20243ff812d0f2e) (w 0x13940ed82a3023e 0x294208fc5ad034e 0xc2444d81cb0eda 0x1cea096c6771562)) (q (w 0xa4a028c0510306 0x1c243fe88251c0a 0x57e07780f31842 0x104c5db871709cd) (w 0x57c3cb8188833b 0x9a427882bf102a 0x38140538d3d08c6 0x3bc610811f104a))) (q (q (w 0xa5c2d6819d01e6 0x88a053c00b125e 0x14bc29982a301e6 0x217c41c8b9e82bf) (w 0x14bc0af818d1bea 0x9e20afc00b0a66 0x381426285ed17da 0x1ff441281c50066)) (q (w 0x1514304811f0e12 0x29c07980ef1842 0xa5c028819d02be 0x24bc2d681a70016) (w 0x29e38482d480a3 0x3e412e83eb039a 0x253438887bf14aa 0xb843c6879313d2)))) (q (q (q (w 0x69c15e81af073e 0xb841608094823f 0x34fa04ac7650f1a 0x2544ac83491b9a) (w 0x103c0e981cf0bda 0x27dc6da80330826 0xc8449685450c12 0x22b408f89091aa2)) (q (w 0xa5c0d385ad00a2 0x2acc497891f1256 0x41a028c00b0272 0x22b44b4889d00de) (w 0x24240bc817f0302 0x16b41b5811f13fa 0x247c49588c3052e 0x2d40288933125e))) (q (q (w 0x14601786e90016 0x73452887991495 0x1efc02c406f873a 0xb5416e878f13d2) (w 0x69c14b80ff0e12 0x46202cc06f057a 0x1d9c12e41078642 0x1c2416a8db0823f)) (q (w 0x74c0e785ed0152 0x36d401987bd0eca 0xc8449686090692 0x69c02c89091aa2) (w 0x247c2d6800b052e 0x20c43df83ea8153 0x1c2423382d5081e 0x3fc06380d51982))))))) (q (q (q (q (q (q (w 0x16b414b839f00de 0x57c083890882bf 0x14dc299852f1412 0x230c17889690152) (w 0x33c060800b125e 0x24ac06380d501a6 0xbc05a80511566 0x31ec688402f91ce)) (q (w 0x1461d485ff0912 0x5ca054cb3f0f7d 0x87c4d841078d62 0xf4c4c285bf0a7a) (w 0x19f419081671706 0x6061618b8282e7 0x175c0c4ca031265 0x60407888d4835f))) (q (q (w 0x6bc356833700a2 0x2c1ef85d71266 0x1a620d7c91f0206 0x25a448f85d703ba) (w 0x6be01781af0377 0x71607980ef0741 0x1b1c30081250279 0x6be55981ae827b)) (q (w 0x7220edc6ad0701 0x7262eb86990a02 0x7762ff85290d81 0x6bc06781bb005d) (w 0x2e3c15541af9566 0x1cfc3e2829707e2 0x1b64107892c8377 0x107c0dd83e31802)))) (q (q (q (w 0x1ffc4a4895909e2 0x152449641eb9012 0x11e400880c902d2 0x139427380ab080e) (w 0xe8c0c287951402 0x203444983eb09e2 0xa5c2a6814b0f7e 0x1e7460040c98016)) (q (w 0x90416e420f9b12 0x256403389e9177a 0x440b44067929a 0x4627380ab080e) (w 0x3cc2a6800b03d6 0x13418640ab91ce 0xf3c2f485a10c12 0x147c09e86c7125a))) (q (q (w 0x19d433c85430a92 0x230c0f580ab09ca 0xa5c1b0836b06d2 0x3c446a88e701e6) (w 0x322026c0ef0016 0x3bc02681c502fe 0x1a0464c88ad01e6 0x239c00582970a9a)) (q (w 0x42026c91f0bae 0x3e449680070a92 0x24241cf80ff041e 0x239c2a6800b009a) (w 0x32a008c91f0bae 0x1a8c170819f1522 0x802026c5490cce 0xb540e58709034a))))) (q (q (q (q (w 0x1b54303860f0b12 0x1b2c0778109009a 0x1db42a48361052e 0xa5c3e283f10f2e) (w 0x2ae23b8b4e809b 0x1824064cc710c86 0x3cc026892d0b42 0x1ffc40289590716)) (q (w 0x230c00b81911012 0xa5c2a6836b06d2 0x2c1ad889d11aa 0x1efc4c48016809b) (w 0x1340e283eb02fe 0x13600582970a9a 0x202407980ef0375 0xdac1b483e3002e))) (q (q (w 0x3cc0c240cb8016 0x5fc00b88090f2e 0x1341d180cb038a 0x15343408c99115a) (w 0x247c2eb800b052e 0xdac0038016809b 0x1efc3cd83eb1b12 0xe7c07c80ff003e)) (q (w 0x14bc0268909057a 0xa5c00885370a66 0x1534005892f11ce 0x1ac2278168800f) (w 0x45c2a4867f0b0e 0xf7c107892d01ca 0x175c473892f0d96 0x242407e88d5073e)))) (q (q (q (w 0xfc2008c00b1932 0x1ef41008085012e 0x1e7c4a687110eea 0x1c9430781cd14aa) (w 0xa5c384870305aa 0x3fc484404d873e 0x13616d804c810b 0xfac3de80670f7d)) (q (w 0x14cc0428709009a 0x3f41cf83190022 0xa5c64c8909057a 0x239c178891f12d2) (w 0x34c06a80c7125e 0x6bc00380c1019e 0x2d4005802f0a9a 0x6a40fc8202800f))) (q (q (w 0x23e2008c0ff03ae 0x1e5c15c4007800e 0x67c53a84fc805f 0x5fc085873b0e6e) (w 0x13602a82970b72 0x11ba033c04b1255 0x1ab40ee837f0252 0x1524180862b0c52)) (q (w 0x10e432240978b7e 0xe2c60d84f10bd2 0x1e343c984071292 0xdac15e8c3f1862) (w 0x10dc0b388c31212 0xc0430380970b7e 0x16e403385bf0a92 0x8a2033c00b052e)))))) (q (q (q (q (q (w 0xe4431582b517f6 0x230c495823b06fe 0x25c46140cb81a6 0x24bc03380d30196) (w 0x32c02540679266 0xbe44ab40cb9256 0x331c484851f057a 0x2c21b88c302ce)) (q (w 0x34cc31589c70d5a 0xa0c2df80970cfe 0x19c29680cb012e 0x41c36440679266) (w 0x99204bc37f0d8a 0x3cc0e7873713d2 0x1540bf8abb0216 0x81a065c36b052e))) (q (q (w 0xd8442b804903a6 0x147c04b86c504aa 0x1e5c4c482b912ae 0x25e40a880d0eda) (w 0x68430083cb1211 0x331c1bf851f17b2 0x14b469989c704f6 0x24b4211809709e2)) (q (w 0x19f4356800b1256 0x24bc2dc82970096 0x103411240978016 0x2cfc42382b9187e) (w 0x205440688110f2e 0x11b42958cc6820f 0x271c5ef827b08d2 0x41c278852d1a66)))) (q (q (q (w 0x230c49685b90846 0x19f4356800b125e 0xdfc0ed4097812e 0x3624484817307a2) (w 0xdca083c67d072a 0x191425d810982ee 0x15fc36081d30bd2 0x11bc30385090a4e)) (q (w 0x77408380991362 0xc4423838b1256 0x203440889490f46 0x19f43568437102a) (w 0x2c49782970b72 0xf2c11440318846 0x2f64495860114ba 0x2f7c317837f0476))) (q (q (w 0x2ce42968d33138e 0x1ab4178892d0062 0x25c06380d30cfa 0x24cc04b80d31186) (w 0x282018c8e700ce 0x10cc00a879b092a 0x107c02180f914aa 0x3942c485870396)) (q (w 0xaf407e808511aa 0x14140b381131212 0x31742df8549050e 0x10dc1ef856d0cfe) (w 0x32200ac92b0d96 0x20143cb838b0572 0x2ada033c2971012 0x18041c9812506ae))))) (q (q (q (q (w 0x254a042c6c10d8a 0x1a8c55b83951332 0x32c45680850cee 0x5c28f813906d6) (w 0x242446a806712ae 0xdc429b85330a5e 0x54496860900d2 0x24bc49585b9052e)) (q (w 0x2c025803107be 0x1db455f8ad0802b 0x139c1688809083e 0xfaa042c0550b72) (w 0x202403387c50da2 0x3bc0bb4097852e 0x108c02a82d101e6 0x49c29785148133))) (q (q (w 0x1c0c1b184670e82 0x47c16e8ab51982 0x199424a879712b2 0x262440185eb0cd2) (w 0x7d423788090ffe 0x14a42938a610462 0x31c06a80d30a3e 0x24ac20581a70b72)) (q (w 0x34846d740a18016 0x1c0c0fe85ed0bd6 0x47c278882f1982 0x26244a489591076) (w 0x69c2dc87ff100a 0x33c06a80590816 0x129454d40c9818e 0xa52065c4210976)))) (q (q (q (w 0x41e41c883106c2 0x11c44e81990229 0x1d9c3ef820906be 0xc840648a61020e) (w 0x35406080591212 0x69c14b85b9018e 0x41e005892b0816 0x24241c8832100c9)) (q (w 0x2354504815f1806 0x32c08385370a5e 0x2c060892b0142 0x12bc1214107925e) (w 0x161c021843303e2 0x3f446a80e50b12 0xa1c0b381131212 0x153462e85bf0a92))) (q (q (w 0x15b4365843707be 0x41c461410b8cfe 0x5406982f10216 0x15fa083c0310016) (w 0x7f401b8047179a 0x33c17a83210136 0x182421182970b72 0x8bc07f8108806f)) (q (w 0x14bc084c0371212 0x108c03485370a66 0xbc449785b9125a 0x34c018800b020e) (w 0x564738015018e 0x1e2c5a78bed02c5 0xa4627873a8063 0x1af435d819f004a))))))))) (q (q (q (q (q (q (q (q (w 0x230c60d856702d2 0x154042804d080e 0x15242df82970b72 0x5a012c04b1256) (w 0x26244ac84a5198a 0x2022014c85f10ba 0x2bc27380471636 0x66403d8407033e)) (q (w 0x306c2b28d97032e 0x4ec25c85e9113a 0x4e40148c710c86 0x16fc00582970b72) (w 0x33144df40298a92 0x256425282b90812 0xe6c1d18797167e 0x9e4434885f10ba))) (q (q (w 0x13614b85b90c92 0x159c0cf814305c9 0x15242df84070882 0x19c4498cc4810b) (w 0x12ec04284e7167e 0x12c2dc800b009a 0x190c16582e4809b 0x306c2b385e9033e)) (q (w 0x14bc03384e7080e 0x230c1b5804d0a66 0x16fc14b85b90052 0x2c025892b0a92) (w 0x262406682028053 0x13640a880d0eda 0xd6406181c11521 0x5bc0978273001e)))) (q (q (q (w 0x10c09c8319135e 0x21646a84af0956 0x103415c8b4f055d 0x139c4f4838b0a46) (w 0x25c3df87c312ae 0x214461836b07d6 0x13c429b852f0da2 0x10c21981cb009a)) (q (w 0x18342c38589083e 0x9445680290c0e 0xf7c33f85bf0a92 0xa5c2dc86e9086e) (w 0x2c0258ab31256 0xc40178868804b 0x2ada014c2970c92 0xbe092822b059a))) (q (q (w 0x2fb4321814d07d5 0x2c94017822d169e 0xa4260889d032a 0xc84291836b0f16) (w 0x19c4568957002e 0x14bc48488d50132 0xdc429685370a66 0x94496860900d2)) (q (w 0xa5c2dc8ab30096 0x251c04340258016 0x16e42f584bd173e 0xd8409686c68053) (w 0x47c15583ea805f 0x17b401788310f7e 0xbe0d382970bd2 0x256408f8ab503f9))))) (q (q (q (q (w 0xbc41788371072 0xc840148df50d4a 0x24b44848a610cfe 0x2c03480590192) (w 0x33c06380d50b72 0x284065840b034e 0xa606988c30a9a 0x1ec03f803d00e9)) (q (w 0x94436381590cea 0x2c94032869706fe 0xdc496809b0232 0x57c48486810642) (w 0x14dc29788d50632 0x32c05080290a5a 0x230c06084370a9a 0x2b92014c0d30016))) (q (q (w 0xbe25d84a50c1a 0x17a45a7822d1b2d 0x16e46388643097a 0xe9412b4031852e) (w 0x256427886d9084a 0x33c018885d1292 0x16e40058297005e 0x81c0248176806f)) (q (w 0x20544a4876d06e6 0x162420f81cb09e2 0x34c01b86070b0e 0x2c14b802f018e) (w 0x2b4201bc5490b72 0x31c420f843f1902 0x1db43d0838b09e2 0x331444d8895112e)))) (q (q (q (w 0x212024c2970b72 0x10cc4098899156a 0x162420f804309e2 0x1a9402486070b0e) (w 0x19fc2df8549006e 0x10dc1ef8069125a 0x34c46182f10b72 0x98201bc00b1256)) (q (w 0x1db43e280cf01a6 0x12f4221404b90d2 0x28d4025840909de 0x16fc2a4803110c2) (w 0x16e414b802f1256 0xa401b852f0a6e 0x24bc012800b05e2 0xc600a8ab30dd2))) (q (q (w 0x16e400584230211 0x10ca025c0c701a6 0x161c2c48043010a 0x16fc2a480310c0e) (w 0x14bc025892d0cfe 0x24ac01780370a6e 0x34c17888c30052 0x24bc2dc8297004a)) (q (w 0x2c21b83df1566 0x23e447380150dd2 0x36ba003c0b5000e 0x13bc61084bd17da) (w 0x28c46e280ef0e12 0xa5c02a819d1696 0x5620585b9013e 0x14a4267807d0925)))))) (q (q (q (q (q (w 0xb92012c5ff082e 0x1c498402992ea 0x27a454a82de8063 0xfac3de87bf12b2) (w 0xe7c4ba82de806f 0xc4409b404b857a 0x1562cd8a4c809b 0x2f0a02cc3350139)) (q (w 0x171c08640678d0e 0x1ee194819280eb 0x34203ec5b906bd 0x1bac0c5407f8652) (w 0x21e2e88960810b 0x36d204bc6eb042d 0x167c03440998b36 0x23e18e808e80d3))) (q (q (w 0x2712019c5950065 0x102c6d9409b871e 0x27e1bf813c813b 0x24ca050c67f192d) (w 0x16fc0c440af97c6 0x2be0038315015e 0x2ab205ac32d153d 0xa745ec40c3865a)) (q (w 0x247a064c38f02d6 0x30c60780cb8b96 0x24ba061c9330dd2 0x19fc28286990b8a) (w 0x20a066c6e9086e 0x28449740838222 0x336066832d01a3 0x1ba421b808315dd)))) (q (q (q (w 0x102c19680c91916 0x32615a80768107 0x1f444e8083147e 0x2b4c40287e31076) (w 0x2ab4484892b0816 0x1ba406686390b72 0x280c19685048107 0x1ba404185bf18ba)) (q (w 0x239c06184371266 0x323a041c007015e 0x49418340af8bba 0x1a0418a8a6b037e) (w 0x18045ec40c3858e 0xc1c5f184b70796 0xb1c34083150dd2 0x1ffc0fd8c1c819b))) (q (q (w 0x41e5698c2505a2 0x42600380cd1265 0x42e1c780e11349 0x4362b28bdd0f81) (w 0x21e60b866f010d 0x42089c10f07ad 0x2874001883b01f2 0x20243ff88050eda)) (q (w 0x2ab2001c54503a2 0x259c64540118212 0x1c4998011065a 0x47e68a8ad28023) (w 0x49e30388470149 0xf5459c89b11022 0x28c0878a3f0a5a 0xcb450180ed11aa))))) (q (q (q (q (w 0x47c49580fd115a 0x24b40e884230b4e 0x1ba433e89091556 0x42400888e71266) (w 0x230a008c0070106 0x1c4406e87c300b6 0x72c0f78203001e 0x67c5918309072a)) (q (w 0x28fc5358a8505da 0x24ac14b85ad15f2 0xb1c340892f11aa 0x235202dc3150142) (w 0x16fc2a48cdf00ca 0xc5400580f100b6 0x25a4065869e80b7 0x1a04003831500b6))) (q (q (w 0x72c420820280b7 0xe3c5358309033e 0x345ed4083858e 0xbb40e380e7044e) (w 0xb1c3408315150a 0xa5c304808300ba 0x2bc497892b0b42 0x247c0818681062a)) (q (w 0x30a006c00b125a 0x1a0418a88d500ba 0x36078800d00bb 0x72c63889b91641) (w 0x18c22b83090972 0x36c203800f15b2 0xb1c54282ed020a 0x175c49585450b26)))) (q (q (q (w 0x20e18a86810d3e 0x28fc6098a8711a9 0x230c04180a386c2 0x22b414b860916a2) (w 0x25a46c1891f125e 0xb1c02d892d001a 0x44003800b062a 0x1f0c2f48220801b)) (q (w 0x394046405b8aca 0x22c0b84083885e 0x149c0998135001e 0x644041846f0d5e) (w 0x2d44564025804a 0xcb428086a08107 0x1bd42ee88ad0117 0x30e003800d1556))) (q (q (w 0x139c3b681871965 0xc4248ae309ca 0xa5c15886091aba 0x166c10a80ff125e) (w 0x24ac0e8839f0a8a 0x29b2065c00b125a 0x3004422889b0cd2 0x147c40040dd8c12)) (q (w 0x39e36186c50bd2 0xd84173805b07d5 0x1a84336866f01ce 0xa5c30489690d32) (w 0x22c45888b30b42 0x32c2eb800b073e 0x242455580830186 0x16e0038011001a))))))) (q (q (q (q (q (q (w 0x18c3e18da90239 0x36c101800f0e22 0x39e6d589a5033e 0xd8435e810d07d5) (w 0x24bc2d0829701ce 0x1404554866f04de 0x24b40e888ad065a 0x30c06585d700b6)) (q (w 0x2c484839f0106 0x1c008800d1556 0x1774045400d923e 0x34473405b8dea) (w 0x242418a8d82801b 0x20e08184370a0a 0x1db44ac87e30029 0x2b4c40487ff100a))) (q (q (w 0x242402e892f1256 0x3d4041800b01e2 0x24ac2058106802b 0x164c02ec92d0846) (w 0x10dc04386f506ba 0x37ca041c9090142 0x19438783091996 0xf7c1ed8065858e)) (q (w 0x5445686810d96 0x17653d805d0016 0x181c4a48d9b0b0d 0xe941f88b190f7a) (w 0x19446a817b0a6e 0x2d4449782971186 0x16fc2a48a9d0a0a 0x2c365843707be)))) (q (q (q (w 0x29ca032c05d0d02 0x2adc6098125147e 0x24b4034853711aa 0x17403288ad125e) (w 0xb4c5168083058e 0x24aa02ec909002a 0x42c64785930292 0x21c37a838f01c2)) (q (w 0x24aa032c437065a 0x28449681d1023e 0x10dc456832d010e 0x20243b68aa680d3) (w 0xa5c495831915a6 0x3840b5819f125e 0x22b419680fd0272 0x1740348a7b0016))) (q (q (w 0x36ec0f24083802a 0x1b5c30786650d4a 0x2b4c3ff89590db2 0x13e0278a3a8117) (w 0x102c43182d1097a 0x13bc56988050fc6 0x3fc1b2808b0a5e 0x20243e283eb01f2)) (q (w 0xbc49588c315a6 0x29ec041892f052e 0x5402e8069073e 0xf408a40838016) (w 0x26c0e18a09001e 0x19fc19680e102d6 0x2d1a01ec5490b7e 0x181c44d85890eda))))) (q (q (q (q (w 0x1a94024819f132e 0x19fc20381770ace 0x16e401785490b7e 0x12607c80ff052e) (w 0x26241f5814509c5 0x2c6444d88930f8a 0x1484027408b8db2 0x107c4b881210a46)) (q (w 0x12404586070b0e 0x19fc1cf80ff01f2 0x16e401785490b7e 0x3e417d4049852e) (w 0x190c0558648809f 0x51427188050716 0x2a41f583f106da 0xfc40bc816e8117))) (q (q (w 0x11c056409b8f8a 0x1f9c03e8445113a 0x12bc13582730136 0x10c21981f1094e) (w 0x181c2c38589083e 0x124297804f0116 0xa5c01788d51186 0x152401e892f0b72)) (q (w 0x19fc041854d0b7e 0x3f41cf82f5086e 0x17403488ad0d96 0x2b4a021c00b002a) (w 0x29ec495892d0006 0x138a001c92f052e 0x262442e808b031a 0x3e44218a1d02ee)))) (q (q (q (w 0xa2c304857f0a5e 0x24b40e8842301fe 0xc2dc802f0a9a 0x1a4021892f052e) (w 0x2c02e839f002a 0x1c008800d11ce 0x3618f89088007 0x241a008c5cd0312)) (q (w 0x2acc6b080b70bc6 0x16540024015801a 0x2c0a9835102ea 0x165406240438206) (w 0x1ba453f8a7d127a 0x326448840438086 0x10c2ec8a031252 0x46008800d002a))) (q (q (w 0xa00ac5930009 0xcd40a040118022 0x540c480110006 0x99a008c00b0006) (w 0x147c18384e5072a 0x89c075809f0cf2 0x10e34082cf0112 0x9fc44e818307e1)) (q (w 0x11341ca821d011a 0x19e42b5830708aa 0x89c07581b50c62 0x14a4293846f059e) (w 0x11467886810d76 0x89c16740499a92 0x1ac4075822a809f 0x124027809f0cea)))))) (q (q (q (q (q (w 0x14cc00b88090f8a 0x4e4021852d0a5e 0x24b42ca892b0c12 0x3c446a8d49008a) (w 0x1400a86cb123e 0xb3a00bc0b90016 0x2274038821d036a 0xdac0e2827f0536)) (q (w 0x24ac00b88c302fe 0x14022892d0b2a 0x7a446a8d490172 0x1b2c00a8909123e) (w 0x23e400580f10206 0x25a46784017801a 0x5400b80439212 0x5e008800b0006))) (q (q (w 0x135a022c3351159 0x129c2ff843500be 0x101c22d845f0ac6 0x142ca82191256) (w 0x22b4496892f00e6 0x1a7c337891f11aa 0x25a4022814701ee 0x3d4005801501fa)) (q (w 0x23e40018011002e 0x1af422a856a8023 0x5e07d80b10372 0x126483850519e1) (w 0x1654027c0931259 0x2e410980171256 0x12448481e919e2 0xcac07482d30206)))) (q (q (q (w 0x54021800b002a 0x5e00180110016 0x1ec024c5951255 0x22b4496892f0426) (w 0x25a40a380f7123e 0xb4c195801701ea 0x4fa008c0030022 0x19f437480050b26)) (q (w 0x40c21b800b1222 0x2c00a8cf0802f 0x40c21b80170a0a 0xc7c453401781ea) (w 0x16ac002405d866a 0x54501405f927e 0x1c6005805f00d3 0x22dc33e86e9027d))) (q (q (w 0x1664002407d886e 0x280c37a80bf0107 0x2c03e833500e2 0x540018011002e) (w 0xd3a038c0030016 0x10dc19a88b70dd2 0xc00880170312 0xc005801500e2)) (q (w 0x351c2cf890e802f 0x342828cf101ee 0x40c21b800b000a 0x36005801501ea) (w 0xd34038c6f5125d 0x2c00a85990b56 0x10dc043892e80fb 0x2242cf804e8113))))) (q (q (q (q (w 0x3402e807d1256 0x2c00289090d96 0x16ac03882ee809f 0x1400688ad0b32) (w 0x34022405d8016 0x24aa006c0030022 0x17421b892f010e 0x106c0118218808b)) (q (w 0x15241528a49080e 0x13c429781768047 0x252425280f901fe 0x27cc170843b0f1a) (w 0x24b415e8023033e 0x1142cf892b11f2 0x13c00a8437001a 0x4400b805d0016))) (q (q (w 0xc00580050006 0x16646b28d12801b 0x5e005800500be 0x6c34f81110a09) (w 0x2c40dc823902fa 0x5c49c40238656 0x16ac068892c802f 0x2c002832b0b32)) (q (w 0x5421b80231256 0xc008800d0016 0x69c4c98a508007 0x24ac0e882bd125e) (w 0x66c0e489090bba 0x19f43748c8b0642 0x247c0f988f9115a 0x13cc1ef88e71266)))) (q (q (q (w 0x3600184f909ea 0x183433286a5136d 0xdc36c899706c6 0x13b40e685ad052e) (w 0x20ec37a8a55125e 0x1e4c557894d12b2 0x6dc170892d0f1a 0x31fc484839f057a)) (q (w 0x69c27c88ad09e6 0x320c06c81188023 0x6a404a40379412 0x69c44989591072) (w 0x14dc11940458a8a 0xdac1ca8028809f 0x13c01b88c30606 0x72c0e985ed008a))) (q (q (w 0x242404c80330642 0x24bc11b8609052e 0x164c2e585dd125a 0x247c27981a70022) (w 0x4627c88ad09ea 0x10c422780d9022d 0x226c36c86070b0e 0x4cc05e40298f46)) (q (w 0x2a4401381568067 0x13a4012819f0a3e 0x27a44c4852d05c2 0xaf4365879b0052) (w 0x1bd433f8c991212 0x15242eb8aaf01be 0x3942c44025880e 0x1b2c1ef8a550396)))))))) (q (q (q (q (w 0x3652013c5490cfe 0x27a401982e10d6a 0x5a4013879b004a 0xf7c46a831901be) (w 0x152433f82bd073e 0x12c1b588c306c2 0x239c37a892f052e 0x175c5578c991212)) (q (w 0x326448480fd11f2 0x1b142038c5a804b 0xce34c866d05d2 0x182410784eb0149) (w 0xcc37a892f0b42 0xb7c1708361033e 0x1e7c4f48989108e 0x944968d890f36))) (q (q (w 0x175c484839f057a 0x22b4008892b1932 0x13cc473891f11f2 0x372008c4f909ea) (w 0x44006402589da 0x8dc495400d8006 0x24b40d589091266 0xbac19981bd0de2)) (q (w 0x247c47c88ad122a 0x13cc006895d11ce 0x3600184f909ea 0xe7c2cd81d10049) (w 0xce0ec80028023 0x2d4446182c70145 0x156c4428648808b 0x210c50e883910ba)))) (q (w 0x18c18481cb1642 0x67c06d800f15b2 0x1145358a8505da 0x24bc3048681058e) (w 0x16c1968c8b1266 0x17605a892d0a8a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991336),(1,136897251442708),(2,92915712589889),(3,1121495274537025624),(4,75264155684696198229573766),(5,720960),(6,1121495274537025556),(8,314470925933374894777725018153),(9,828761848580735028),(10,128104446754881),(11,628948804001788243175061258313),(12,76775645023141753464930473),(13,77682044230915607592468628),(15,8458012419329628244227709013737478),(16,571997515388563105374590640148),(17,9187523509728411295913),(18,314470925970277390124197535782),(19,28319370992773085644559852309513800575184254984245),(20,232740301890349197595436135605469131750023454383652926),(21,77077581330138582339649705),(23,38387564205347879715938352),(24,98967321772120),(25,136899399188500),(26,224853819301909),(27,7969898764533234868254),(29,10470227989),(30,75264155698196550945808414),(31,1044961022799618249),(32,8560320698775345152201),(33,75264192321435179912970264),(34,41376055197361360626903569202072264752),(36,125351909728359),(37,38385793119740276307787796),(38,127005875413161),(39,14093884491596093202463),(40,5192915898680617388450627434487828),(42,13134545706772720951337),(43,92915712589878),(44,1121506819476553881),(45,1121528811856765081),(46,41376602866987106132323269758922793008),(48,1153058409375146038),(50,75264524416892048614555721),(51,8892375605650314944687),(52,9408960975065498452033),(54,3428041691222687375948176947601432),(55,34155880939180379420876841),(58,9076883578784056991945),(59,1294391),(60,1148550411634647206),(61,1031434827734524057),(63,1085493416425758873),(64,4464566977782278955028),(65,6235463423206690988097),(66,1148550408815698077),(67,1121528813735968952),(71,77380661326238790377005209),(72,224308895670348),(73,1144051210053410985),(75,9408947495606724845725),(78,463926293130977321),(80,136905372786872),(83,19647295310230786880356356),(87,1121531563320352952),(88,8560320675683117637768),(90,1121523314298626201),(93,1153058409308160169),(95,77380624522814936037769240),(100,1153061707842969655),(102,1148554806459539624),(107,15717068780756244143063044),(116,1148554809747873961),(117,1044961022799356073),(123,1121528812863422633),(125,1031427681043259561),(128,1130533264413204676),(137,5192928282312250687460830977900725),(145,11806335077677747380245),(146,105015642783903),(147,128457186346152573771636777),(149,74357830281905344559308966),(160,1245239),(163,1121523315305283753),(165,8458012419329628275754555672772614),(167,1144000075715223573),(168,102768177415220682737557592),(173,55314591963022661089927189),(174,1085493419445657764),(176,9445818464106941227181),(178,418877648245268486),(180,70126147164355531113824388),(181,828761848245624985),(182,1040457421158785193),(183,9371842310234642309262),(192,1153061706031095967),(203,71335183677961894102442152),(209,132503634845865),(213,9445854487954077450393),(214,1085497268072390820),(216,6936804533563708219540),(217,42207857218949957472717436196117356701),(219,38387195256942960648298537),(222,1153058408301519001),(236,1245273),(240,5192913423102770196023201657725076),(255,99517144563764),(258,9187591070321837768872),(262,833265998501306502),(263,314470925933343354736255344681),(264,1148540514352070815),(265,11342250036),(266,4685941425714227699774),(269,129757070459037),(276,1491102),(282,9445854489052178874389),(287,75869172064397314860966060),(314,77380476912868189261078709),(323,1153058406153371748),(325,38387564200847579227430974),(328,1638489),(332,69218419646861845674139796),(345,435612606965040863805064487948814198652934),(354,71946493673769882459112421467768373254),(362,1819489987679658030),(372,1112516666678870180),(375,1153058405147156582),(376,12080840725),(379,1085493417432391844),(382,3394597262067451183133),(396,88520953937948),(403,125355600846953),(415,6752283043033477537945),(416,9408839379524223492253),(443,68626101257039462554892436382337654837),(445,131952670613609),(447,12685000861),(450,131956697145449),(453,3481969),(460,72846340961463739788607647),(485,140200551833772),(563,224306412503116),(620,72846340749789059542712456),(766,633898146676441616215547707565),(829,1153058959735431388),(842,9187591057124946780308),(881,1153061708313116862),(882,4624934140076169162931527503552660),(898,257510268550930178411675828260),(900,222652312633348),(902,229254349127748),(903,76775866208405513500532884),(927,3547417),(948,3449129),(949,12544911999784931786840),(971,3547445),(977,3547447),(994,3547457),(1012,224307217989731),(1036,1040435979876753580),(1048,126034354072493372836585513),(1052,3416421),(1085,8449437547607555735699),(1094,77380661380311127192035504),(1096,77380661380311127124476073),(1184,8855473083358559150134),(1186,69823140833611887920095368),(1188,3383639),(1190,3383607),(1196,3383679),(1198,17249017920),(1199,9187523502580310417472),(1203,119307280253000),(1206,9445854480807251869865),(1214,7969822171451248672808),(1216,972846796798476360),(1220,3416405),(1226,140754603049148),(1230,125352446599271),(1234,1112492474403037332),(1252,1121531560635736217),(1260,70124745022643199228035236),(1266,1153042463503818926),(1268,3416373),(1270,2793781),(1276,828762948898103444),(1281,140204444549304),(1284,88521223381022),(1292,66526359617556),(1293,8120729620),(1294,3383655),(1296,72846340749789059542728840),(1299,8523301086745796616327),(1301,9445602261634255134873),(1305,2576123542324171682469133957726216),(1311,12685058222),(1313,1031424932129874068),(1320,89464680070542517336350758),(1322,11437553318590417379366),(1328,1531279404817907785),(1335,1040433780048076967),(1339,1044961022798503973),(1345,2924841),(1356,9187383865151929393300),(1366,1491096),(1369,17249017982),(1370,1720444884831707167),(1384,1121523316177813670),(1386,8412562077158187901096),(1389,1144046262788087982),(1391,8781695141208258961583),(1407,9076843046387409870919),(1409,1153058959735431356),(1433,77380366227897947212153013),(1436,1540287703718494281),(1441,1153061708849987774),(1450,140752253845691),(1455,14094708658021262041135),(1509,1062970470016843933),(1514,9076883578782177681577),(1515,9445858998149767930030),(1521,9408960999255694549160),(1527,121504155762756),(1535,1121531563320475832),(1540,10920940892388331790341),(1552,27447730180),(1563,9408884439714182586569),(1564,8449455563656138137748),(1566,9445881521099398504670),(1567,1387144422915194909),(1571,140203907670206),(1573,1148553161084362911),(1576,9187325324955051303060),(1585,1878068121399910453),(1590,11806488200064943972400),(1595,1148550411500036253),(1603,140203907653852),(1605,140204444418232),(1610,1040432681274720425),(1612,1121522214787014809),(1614,905316443633033348),(1621,8892371076208741654664),(1622,8523251547150365376678),(1623,9408911461862038323398),(1625,1837528577726980174),(1632,224853684822022),(1633,1080990362527146057),(1634,210015244632155),(1635,1153058958325833902),(1647,1044961022799421613),(1654,6789163015433339699335),(1664,1121531561642565785),(1672,77380476890271016085127188),(1694,30830486416546749686530052),(1701,30829305680793252013326340),(1704,1121523314298642585),(1713,1720444884026515518),(1736,38387195256937462955900969),(1739,71335183677961894102401192),(1742,846828064673895681848946450520),(1769,13221437460),(1772,108203546837467972772610086),(1790,96716463925149483609071637),(1801,1716580602595712483079160352516826273910212331757895843844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s801280 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x24cc02e80111211 0x1684279832d1916 0x24bc14b80b5125a 0x4627a891f00b6) (w 0x24240e8839f0049 0x1684008892b1932 0x2d4496805b125e 0x322c49984f5123e)) (q (w 0x2cca008c4f3065a 0x24542eb869d0706 0x16c008895f12ba 0x13d427988e7123e) (w 0x340198011865a 0x63c02c400d8006 0x1e3413f8376804b 0x230c1b58c3f0096))) (q (q (w 0xaf407e88d5004a 0x25b4039804312ba 0x13e448f897d0bc6 0xcc47c84f3066a) (w 0xc27a800d03ee 0x2c40248212804b 0x178c039892d125e 0x22b448f832b05a6)) (q (w 0xcac019c14701ee 0x13d427c800d004a 0xe498800309e6 0x147c20381010d8d) (w 0x9657f86d8801b 0x30418a89f90075 0x12e1c7803a8093 0x2ab202cc0af0d2a)))) (q (q (q (w 0xc0ec80070092 0x24bc14b80448093 0xbb44738933125a 0x3040058007058e) (w 0x1a041908bff0006 0x11602485011aa2 0x20dc01b8959009d 0x23e406980551186)) (q (w 0x24ac496895d125e 0x137400888e71266 0x35440de8bff008a 0xc34083211932) (w 0x28ca01bc0490a02 0x46c08c804702f2 0x24b449782970b42 0x2d447389331212))) (q (q (w 0x2c003832d00b6 0x12428080030182 0x6dc4954045806e 0x24b41998205122a) (w 0x177411a86a10d32 0x239c28084370dea 0xa40b4404f91f2 0x172c2808549004e)) (q (w 0xe7c107892d0cfe 0x24bc47c88e71212 0xb5441887668053 0x69c2d6806f0412) (w 0x11c03580291256 0x235418c8709022e 0x140427680fd01fe 0xa5c46188f91212))))) (q (q (q (q (w 0x24cc060892f11ce 0x9fc6c8892a8053 0x8d451581ab125a 0xa448a895d0666) (w 0x31c06a88c3009e 0x24cc48488f901a6 0x11426e801111ce 0x1240018437006e)) (q (w 0x1c1ef870e8053 0x1a0400180c10016 0x59201bc0490642 0x169c04e80ff042a) (w 0x194496892b1186 0x247c19680a1010e 0x116148800b073e 0x1d9c07c8c0901ad))) (q (q (w 0x1b9428f80ff0e1a 0x30409c838f1412 0x11e20582d30206 0x2982027cdfd07e1) (w 0x1efc4c480ff02ca 0x24ac02388c3009e 0x1c12023c8e70016 0x67c49682bb03a2)) (q (w 0xe3c0b5803d18a2 0xa5c2dc839f065a 0x5ba01ec00b125e 0x2b6c13e827b032a) (w 0x14c5688589113a 0x67c10182090396 0x15242df82870036 0x16e4196856d0cfe)))) (q (q (q (w 0x376200dc54d125e 0x6c496842303a2 0x1ef43e08a1d0ed2 0x11c01e88c3009e) (w 0xa5c07e802f11aa 0xe7c022892f0b72 0x247c47389331212 0x2c0038037065a)) (q (w 0x30402480290522 0x2b52003c9310006 0x934179401b86fa 0xa651f822b132a) (w 0xbe374867d0225 0x14ac13685170dc5 0x17d42e982750cb6 0x28fc3128c770cf6))) (q (q (w 0xde37586ad1606 0x6c5eb8c4b00ed 0x19f43568aad065a 0xf65f189090dd2) (w 0x1792022cbe31559 0x6c28080290192 0x114196869b1916 0x3045f18909007a)) (q (w 0x24c4374867d0006 0x1b7a00dc0070062 0x2ce41ea8811024e 0xbc07e852d11aa) (w 0x259c1be8a3f0846 0xa1c645859303c2 0x2424556832d0d36 0xf7c00d854d019a)))))) (q (q (q (q (q (w 0xc060800b0062 0x1ba433e88e70d5a 0x294200dc0071262 0x24ac0e880551506) (w 0x17742eb8909125e 0x26040de88f9122a 0x441488d010d32 0x13cc27a84dd03b2)) (q (w 0x239c33e86e90036 0xc00386cb1262 0x460a78902800f 0xc6200dc2f10005) (w 0x34c484802981fa 0x1c54c89c90d02 0x23e400d80030182 0x545018928805f))) (q (q (w 0x167c49f40318016 0x2fc00b8005010e 0xcd4018800b0206 0x2acc19a800b00d2) (w 0x5e01780070036 0x1c030859300ad 0x2c04180068063 0xa2c2cf806c807b)) (q (w 0xf44958087125e 0xe7c0818007066a 0x247c496800b0062 0x1c00d83350176) (w 0x247a018c017005e 0x24c484403d805e 0x5c3658007125a 0x1142cf892e808b)))) (q (q (q (w 0x15c01e80310dea 0x5440aa403d800e 0x29bc4c4837f0262 0x3ac004879b03c6) (w 0x23542a4802719da 0xc6449688c31256 0xbd4069859f0b56 0x2c37a892f01fa)) (q (w 0xc0608007066a 0xf448f80050b26 0x6c00380170062 0x1647c802f0016) (w 0x178c54c80290085 0x13d447c80d30522 0x30400d8103000a 0x3da002c0070006))) (q (q (w 0xc060832b00b2 0x6ca004c007000a 0xec496838f1872 0x3a419580030182) (w 0x240038015000a 0x106464e40178016 0x6e14c887b0162 0x6c49585950025)) (q (w 0xb4c004892f002e 0x5400180c10656 0x247c00380050016 0x1a7c02589a48013) (w 0x10dc28280030182 0x1c002832b0012 0x242c980128013 0x1c002832b05a6))))) (q (q (q (q (w 0x1404039811a8013 0x304003891f0656 0xe00480050006 0xbbc49585990425) (w 0x10dc01182d30dea 0x24ac2d581fe8027 0xb4c0118013125e 0x10dc0048007000a)) (q (w 0x2c00380150006 0x13e427a80328007 0x14195800309e6 0x28fc0d84003800e) (w 0xe0018930800b 0x25344f487bd0565 0x352c16a8a550f36 0x1e384839f057a))) (q (q (w 0xc004c3270001 0x286c00684e48027 0x21dc4c480010b26 0x3600184f70d1e) (w 0x5647385a51259 0x158c173823f0ed5 0x1a1c2a481ad19be 0x262400480150bea)) (q (w 0xcf42c9868f10ee 0x13dc00583df0676 0xdec00180010d12 0x1b0a004c0030002) (w 0x18741e585fb02c2 0x5e35686eb188e 0x11bc10d80111435 0x16ec4948075007e)))) (q (q (q (w 0x9242b1840711e2 0xc00085931b2e 0x462fa81ad0a92 0x8e2a480750081) (w 0x34c461831902b1 0x1b1c3518ab511f2 0x26244ac84e10a3e 0x286c43b88750182)) (q (w 0x92412580110d1e 0xc4c34380171b2e 0x6b400484f70016 0x17d42a48563080e) (w 0xc00085930026 0x17d45f786c68013 0x112c241841a802f 0x161c0f6820d0cba))) (q (q (w 0x1ac411586210256 0x337c17380170cda 0x101c01680090672 0x1a242a481ad0ac6) (w 0x13dc00583df0b26 0x4c2fa80030002 0xc00a80008013 0x29dc17240098012)) (q (w 0x164c069836b1436 0x1a3c44087970002 0x241bd402789ee 0x42004c0030002) (w 0x42c98197111a 0x4c2a485f50006 0x28fc11f80168053 0x17d42b1840719be))))))) (q (q (q (q (q (q (w 0xb62a480670d0e 0x4600886eb0051 0x44124866d002d 0x101c0d684f71b2e) (w 0x4c2fa85490ac6 0x4600180010b26 0xdc014c5bb123d 0x4008893311ce)) (q (w 0x400a80130006 0x8c01440118006 0x5c33686af11ce 0x158c20381ad0492) (w 0x164c00985f50a92 0xbe00184f70002 0xe3c10d89a50045 0x24241cf81231186))) (q (q (w 0x138444087c50012 0x30434788771312 0x442b184071436 0x15240178d97005a) (w 0x164c00580130bea 0x2600184f70002 0x4004802911cd 0xc00080150006)) (q (w 0x2b7c13d88188013 0x13c2008c0010b26 0x4e1d28537004a 0xc000800906f5) (w 0x68c2fe802a8013 0x30f41e68caf0a76 0x1ab43758c470c3a 0x18746ce8c3c802b)))) (q (q (q (w 0x164c49986ad0dd6 0x1a3c43a89490002 0x2242011c00309ee 0xf340d1822b0bf6) (w 0x24cc3758c471896 0x96011866f0012 0x10ec00e84951a79 0x139427085410166)) (q (w 0x2f54663851f0a2e 0x14b4278841f0072 0x24cc3758c47187a 0x8c3378675004a) (w 0x26242b680090002 0x1a3c43a894910ee 0xe6200ec00309ee 0x8e000859303ce))) (q (q (w 0x9600085971259 0x7600e892b0006 0x24b2012c0251255 0x30840484029933a) (w 0x11e42098e1309e2 0x33c50d84e5080e 0x42d785930d12 0x21dc4c488810e7e)) (q (w 0x13dc34788751292 0xcfc18e8a20805b 0x247c01688ad00e6 0x16bc0f3856d0b26) (w 0xbe47c892b0002 0x103c2708cb30ab9 0x1b5416d84670cca 0x31b466286d91ac6))))) (q (q (q (q (w 0x33046a58b5f04c6 0x20407f80f901aa 0x15b4484839f14aa 0x262444087a30f8a) (w 0x21d44ac88771072 0x23e449584f70d1e 0x19e418e8c948063 0x25640168013115a)) (q (w 0x21d448f88d51292 0x15b42c984f70d1e 0x24ac00085af0d0e 0x7dc018802f11f2) (w 0x13dc005801d0012 0x7600180250006 0x2f2c07f8255000d 0x138428f88c31212))) (q (q (w 0x31c06a88771312 0x286c013868f0046 0x7dc27b800b1266 0x101c075856d0a9a) (w 0x152400a85f50ac6 0xc00085930012 0x224200ac01d11f2 0x6b437580790416)) (q (w 0x2400e89330bea 0x1a1c00988d48047 0x21d411489591292 0x42c984f70d1e) (w 0x13dc00580150046 0x4e001801d0a92 0x247c047803b00a1 0x1bac4ca8181010a)))) (q (q (q (w 0x24b449985a30d5a 0x742fa80010b26 0xc27b80130012 0xb744f684e0802b) (w 0x5742b1819f080e 0xbf446140238bea 0xd84011866f012e 0x321c4ca82bd0a3e)) (q (w 0x5449989090dd6 0x742fa80010b26 0xc27b800b0012 0xc7403984d8802b) (w 0x3c45a188ad0796 0x1440cf852b0a2e 0x247c46180d31a22 0x321c4ca8685010a))) (q (q (w 0x23542d186ad0dd6 0x42c9892d1266 0x4c004801d0bea 0x8a400a800309ee) (w 0x52a00ac8f9002a 0x3407980ef06c2 0x1a3c43b854d019e 0xbda011c00309ee)) (q (w 0xd8420382e5033e 0x17d4004800d09ce 0x21dc4c488810f2e 0x3600184f70d1e) (w 0x14dc36c856f09e1 0x1cc0ad88d5074a 0x168c48f8023115a 0x25240048001125a)))))) (q (q (q (q (q (w 0x2c347887512b2 0xb12012c00309ee 0xaf407f81d5014e 0x24b4484839f14aa) (w 0x3406380d5004a 0x7dc34788810f46 0x742fa854d0012 0x13dc00580150026)) (q (w 0xaca006c8f90006 0x1f141cf82bd01fe 0x4e34788810f2e 0xca40398cab0009) (w 0x340268008802b 0x279432b8944803b 0x36c0078a270862 0x32ac51f800501c6))) (q (q (w 0x147c456832900e6 0x101c4c484e501ea 0x247c3478a1b10ee 0x449589090b5e) (w 0xc27b800d0012 0x544564005803a 0x24242d7891f01ea 0x7400280c11256)) (q (w 0xc00680090002 0x1600180010052 0x5c1c7803b1435 0x19d417b840700fe) (w 0xc27b81b902ba 0x160048005001a 0x3651f8b550455 0xc00080050709)))) (q (q (q (w 0x19e4166802a801f 0x560f383cb195a 0x79c15d81250619 0x180400f88d50d0e) (w 0x3cc07880ef125a 0x22b42ce85b50046 0x2400088f9125e 0x21dc007854d000a)) (q (w 0xbc400184f70d1e 0x4400a8018802f 0x152407580010b26 0x1400180010b26) (w 0x46004831d001e 0x56496859d125d 0x1400080170022 0x8448440118006))) (q (q (w 0x3c00482f111f2 0x5e008800309ee 0x400b81411281 0x5e00180050022) (w 0x119c27084730c8d 0x1b0c6b1851f0bd2 0xd8430782890d8a 0xe7c00980070d4a)) (q (w 0xf7c34489330df6 0x25644c4800903ee 0x24bc43e838b10ea 0x1fa463186a301fe) (w 0x1a3c43b800f0a9a 0xc27b800b000a 0x30dc1088340800f 0xc6446a80070056))))) (q (q (q (w 0x31c06a80fd007e 0x16d40108035123e 0x9c49789091186 0x15b42a480eb11f2) (w 0x3c00480010b26 0x13dc00580050022 0x400a80170006 0x5b2003c0050006)) (q (w 0x3c00380031ba6 0x2764182400b8012 0x1af435f800d03be 0xb1c0dc856b05d2) (w 0x3607d838d0622 0x13dc00684071431 0x1c00780090b26 0x22ca006c0030002))) (q (q (w 0x2449280f500f6 0x46003800f000a 0x2504008859d1259 0x40058cc3001a) (w 0x2422005c0050006 0x2400380c11486 0x360058141001e 0x34194801b123d)) (w 0x304002892f0b6a 0xc00085930016 0x780070012 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h11 h28 h42 h43 h48 h58 h59 h62 h64 h112 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u126 := (R (R (R Z4139 u48 48) u62 62) u112 112)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s801280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1010 u28 28),Z1655,(R u126 Z2797 126)⟩,⟨⟨(R Z296 u69 69),Z3864,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1187,(R u37 Z1914 37),(R u121 Z3029 121)⟩,⟨⟨(R u11 Z533 11),Z4047,(R u11 Z533 11),(R u11 Z533 11)⟩,Z1372,Z2269,Z3319⟩,⟨Z791,Z1538,Z2627,Z3543⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3746,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),(R u43 Z1770 43),Z2839⟩,⟨⟨Z371,Z3919,Z371,Z371⟩,Z1214,(R u37 Z1972 37),(R Z3104 u122 122)⟩,⟨⟨Z621,Z4106,Z621,Z621⟩,Z1430,(R u42 Z2336 42),Z3375⟩,⟨Z894,Z1561,Z2654,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3784,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1102,Z1831,(R Z2880 u64 64)⟩,⟨⟨Z459,Z3949,Z459,Z459⟩,(R u57 Z1245 57),Z2030,(R u126 (R Z3205 u122 122) 126)⟩,⟨Z683,(R u21 Z1449 21),(R (R Z2430 u107 107) u112 112),Z3445⟩,⟨Z928,Z1586,Z2676,Z3616⟩⟩,⟨⟨⟨Z175,Z3828,Z175,Z175⟩,(R u21 Z1141 21),(R u37 Z1873 37),Z2910⟩,⟨⟨Z497,Z4018,Z497,Z497⟩,(R (R Z1312 u28 28) u58 58),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3260⟩,⟨(R u11 Z730 11),Z1500,Z2580,Z3505⟩,⟨Z968,Z1608,Z2692,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1015 u28 28),(R u42 Z1723 42),Z2811⟩,⟨⟨(R Z326 u5 5),Z3871,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1191,(R u101 Z1936 101),Z3052⟩,⟨⟨(R u11 Z570 11),(R (R Z4056 u48 48) u112 112),(R u11 Z570 11),(R u11 Z570 11)⟩,(R Z1391 u75 75),Z2276,Z3325⟩,⟨(R Z801 u48 48),(R u126 Z1542 126),Z2642,Z3557⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R u43 Z1783 43),Z2849⟩,⟨⟨Z377,Z3925,Z377,Z377⟩,Z1218,(R u101 Z1987 101),(R u57 Z3124 57)⟩,⟨⟨(R Z640 u5 5),Z4113,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1434,(R u126 Z2375 126),Z3390⟩,⟨Z899,Z1569,Z2658,Z3598⟩⟩,⟨⟨⟨Z151,Z3792,Z151,Z151⟩,(R u85 Z1107 85),Z1844,(R Z2884 u64 64)⟩,⟨⟨(R u42 Z472 42),Z3957,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u121 Z1268 121),Z2043,(R u126 (R Z3210 u122 122) 126)⟩,⟨Z689,(R u21 Z1458 21),(R u121 Z2516 121),Z3469⟩,⟨(R Z934 u81 81),Z1591,Z2680,Z3632⟩⟩,⟨⟨⟨Z181,Z3832,Z181,Z181⟩,Z1154,(R u101 Z1889 101),(R u57 Z2927 57)⟩,⟨⟨(R Z508 u106 106),Z4026,(R Z508 u106 106),(R Z508 u106 106)⟩,Z1331,(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u126 Z3291 126)⟩,⟨(R u11 Z741 11),Z1511,(R Z2592 u122 122),Z3510⟩,⟨Z972,(R Z1627 u28 28),Z2753,Z3661⟩⟩⟩,⟨⟨⟨⟨Z35,Z3721,Z35,Z35⟩,Z1024,(R u42 Z1730 42),Z2823⟩,⟨⟨Z346,Z3881,Z346,Z346⟩,Z1196,(R u101 Z1941 101),(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨Z606,Z4064,Z606,Z606⟩,Z1422,(R u37 Z2290 37),Z3331⟩,⟨Z805,(R u126 Z1546 126),Z2646,Z3566⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3769,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u21 Z1078 21),Z1801,(R Z2854 u117 117)⟩,⟨⟨Z406,Z3933,Z406,Z406⟩,Z1222,(R u101 Z1998 101),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z647,(R (R Z4138 u48 48) u112 112),Z647,Z647⟩,Z1438,(R u43 Z2395 43),Z3425⟩,⟨(R Z908 u17 17),Z1575,Z2662,Z3603⟩⟩,⟨⟨⟨Z158,Z3817,Z158,Z158⟩,(R u85 Z1111 85),Z1853,Z2889⟩,⟨⟨(R u42 Z477 42),Z3965,(R u42 Z477 42),(R u42 Z477 42)⟩,(R Z1282 u81 81),Z2056,Z3231⟩,⟨Z710,(R u21 Z1467 21),Z2551,Z3475⟩,⟨Z945,Z1597,Z2684,Z3641⟩⟩,⟨⟨⟨Z186,Z3841,Z186,Z186⟩,(R u85 Z1159 85),Z1905,(R u121 Z2937 121)⟩,⟨⟨(R u43 (R u11 Z519 11) 43),Z4033,(R u43 (R u11 Z519 11) 43),(R u43 (R u11 Z519 11) 43)⟩,(R Z1339 u122 122),(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3297⟩,⟨(R Z772 u75 75),(R Z1524 u62 62),Z2606,Z3519⟩,⟨(R Z983 u81 81),(R (R Z1631 u28 28) u64 64),(R (R Z2777 u53 53) u62 62),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3737,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1039,Z1754,(R Z2830 u53 53)⟩,⟨⟨Z359,Z3885,Z359,Z359⟩,Z1201,(R u37 Z1960 37),(R Z3099 u122 122)⟩,⟨⟨(R Z614 u75 75),Z4075,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1426,(R u101 Z2317 101),Z3351⟩,⟨Z814,Z1556,Z2650,Z3572⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3776,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u21 Z1082 21),Z1819,Z2859⟩,⟨⟨(R u65 Z437 65),Z3943,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1231,Z2011,(R u126 Z3192 126)⟩,⟨⟨Z671,Z4147,Z671,Z671⟩,Z1442,(R Z2406 u48 48),Z3434⟩,⟨Z924,Z1582,Z2666,Z3611⟩⟩,⟨⟨⟨Z163,Z3824,Z163,Z163⟩,(R u21 Z1131 21),Z1867,Z2906⟩,⟨⟨Z486,Z3974,Z486,Z486⟩,Z1296,(R u121 Z2109 121),(R (R Z3236 u59 59) u64 64)⟩,⟨Z723,(R u85 Z1487 85),(R Z2563 u58 58),Z3498⟩,⟨(R Z959 u17 17),Z1601,Z2688,Z3649⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3860,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1169 85),(R u37 Z1910 37),(R u121 Z2943 121)⟩,⟨⟨(R u43 (R u11 Z528 11) 43),(R (R Z4041 u48 48) u112 112),(R u43 (R u11 Z528 11) 43),(R u43 (R u11 Z528 11) 43)⟩,(R u11 Z1355 11),(R u43 (R u42 Z2227 42) 43),(R u126 Z3305 126)⟩,⟨Z777,(R u126 Z1530 126),(R Z2615 u59 59),Z3525⟩,⟨Z990,Z1645,(R u126 Z2793 126),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1011 u28 28),Z1657,(R u126 Z2799 126)⟩,⟨⟨Z308,Z3866,Z308,Z308⟩,Z1188,(R u101 Z1932 101),(R u121 Z3036 121)⟩,⟨⟨Z565,Z4049,Z565,Z565⟩,(R Z1388 u75 75),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3321⟩,⟨Z794,(R u126 Z1539 126),Z2630,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3747,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),(R u43 Z1773 43),Z2840⟩,⟨⟨Z374,Z3922,Z374,Z374⟩,Z1215,(R u37 Z1973 37),Z3105⟩,⟨⟨Z622,Z4107,Z622,Z622⟩,Z1431,(R u42 Z2347 42),Z3384⟩,⟨Z896,Z1562,Z2655,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3786,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),Z1839,(R Z2881 u64 64)⟩,⟨⟨(R u42 Z463 42),(R (R Z3952 u48 48) u112 112),(R u42 Z463 42),(R u42 Z463 42)⟩,(R u57 Z1248 57),(R Z2032 u48 48),(R u126 (R Z3206 u122 122) 126)⟩,⟨Z684,(R u21 Z1452 21),Z2488,Z3446⟩,⟨Z929,Z1587,Z2677,Z3617⟩⟩,⟨⟨⟨Z176,Z3829,Z176,Z176⟩,(R u21 Z1142 21),(R u37 Z1875 37),Z2911⟩,⟨⟨Z499,Z4019,Z499,Z499⟩,(R Z1313 u58 58),(R u42 (R Z2139 u41 41) 42),Z3261⟩,⟨(R u11 Z731 11),Z1501,(R Z2588 u122 122),Z3506⟩,⟨Z969,Z1609,Z2693,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,(R u42 Z1726 42),Z2813⟩,⟨⟨Z331,Z3872,Z331,Z331⟩,Z1193,(R u101 Z1937 101),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z591 u28 28),Z4057,(R Z591 u28 28),(R Z591 u28 28)⟩,(R Z1392 u75 75),(R u37 Z2278 37),Z3326⟩,⟨(R Z802 u48 48),Z1543,Z2643,Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u43 Z1785 43),Z2850⟩,⟨⟨Z379,Z3928,Z379,Z379⟩,Z1219,(R u101 Z1995 101),(R (R Z3129 u53 53) u62 62)⟩,⟨⟨(R Z643 u5 5),(R (R Z4133 u48 48) u112 112),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1435,(R (R Z2377 u106 106) u112 112),Z3399⟩,⟨Z901,Z1571,Z2659,Z3599⟩⟩,⟨⟨⟨Z155,Z3810,Z155,Z155⟩,(R u85 Z1108 85),Z1845,(R Z2885 u64 64)⟩,⟨⟨Z473,Z3960,Z473,Z473⟩,(R u121 Z1271 121),Z2044,Z3211⟩,⟨Z690,(R u21 Z1461 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3470⟩,⟨Z936,Z1592,Z2681,Z3635⟩⟩,⟨⟨⟨Z182,Z3833,Z182,Z182⟩,(R u85 Z1156 85),(R u101 Z1891 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R Z510 u106 106),Z4027,(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1336 u122 122),(R u43 Z2175 43),(R u126 Z3292 126)⟩,⟨(R u11 Z743 11),Z1512,(R Z2593 u122 122),Z3512⟩,⟨Z980,(R (R Z1628 u28 28) u64 64),Z2765,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1035,(R u42 Z1732 42),Z2824⟩,⟨⟨(R Z349 u69 69),Z3882,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1197,Z1957,(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨Z610,Z4067,Z610,Z610⟩,Z1423,(R u37 Z2296 37),Z3337⟩,⟨Z806,Z1547,Z2647,Z3568⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1079 21),(R (R Z1813 u97 97) u107 107),(R Z2855 u117 117)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3936,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,Z1223,(R u101 Z1999 101),(R u121 Z3144 121)⟩,⟨⟨Z648,(R (R Z4140 u48 48) u112 112),Z648,Z648⟩,Z1439,(R u43 Z2399 43),Z3427⟩,⟨Z920,Z1577,Z2663,Z3608⟩⟩,⟨⟨⟨Z160,Z3820,Z160,Z160⟩,(R u85 Z1112 85),Z1855,Z2892⟩,⟨⟨(R u42 Z478 42),Z3966,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1288,(R Z2058 u112 112),(R (R Z3232 u59 59) u64 64)⟩,⟨Z719,Z1470,Z2557,Z3488⟩,⟨Z946,Z1598,Z2685,Z3642⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,(R u85 Z1166 85),(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨(R u43 (R u11 Z521 11) 43),Z4034,(R u43 (R u11 Z521 11) 43),(R u43 (R u11 Z521 11) 43)⟩,(R Z1340 u122 122),Z2223,Z3299⟩,⟨(R Z773 u75 75),(R Z1525 u62 62),Z2607,Z3521⟩,⟨(R Z985 u81 81),(R (R Z1632 u28 28) u64 64),(R (R Z2778 u53 53) u62 62),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3742,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1040,(R (R Z1760 u97 97) u106 106),(R Z2832 u53 53)⟩,⟨⟨Z360,Z3886,Z360,Z360⟩,Z1202,(R u37 Z1969 37),(R Z3100 u122 122)⟩,⟨⟨(R Z615 u75 75),Z4076,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1427,(R u101 Z2322 101),Z3352⟩,⟨Z815,Z1557,Z2651,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3780,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),Z1821,Z2862⟩,⟨⟨(R u65 Z441 65),Z3944,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,Z2017,(R u126 Z3198 126)⟩,⟨⟨Z672,Z4150,Z672,Z672⟩,Z1445,Z2424,Z3436⟩,⟨Z925,Z1583,Z2667,Z3613⟩⟩,⟨⟨⟨Z164,Z3825,Z164,Z164⟩,(R u21 Z1132 21),Z1868,Z2907⟩,⟨⟨Z488,Z3977,Z488,Z488⟩,Z1305,(R (R (R Z2112 u97 97) u106 106) u107 107),(R Z3237 u59 59)⟩,⟨Z724,(R u85 Z1488 85),(R Z2565 u58 58),Z3500⟩,⟨(R Z960 u17 17),Z1603,Z2689,Z3651⟩⟩,⟨⟨⟨Z287,Z3861,Z287,Z287⟩,(R u85 Z1170 85),(R u37 Z1911 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u43 (R u11 Z530 11) 43),Z4042,(R u43 (R u11 Z530 11) 43),(R u43 (R u11 Z530 11) 43)⟩,(R u11 Z1358 11),(R u43 Z2231 43),(R Z3315 u112 112)⟩,⟨Z780,Z1532,(R Z2616 u59 59),Z3528⟩,⟨Z992,Z1647,(R u126 Z2794 126),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3712,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1013 u28 28),Z1658,(R Z2802 u117 117)⟩,⟨⟨(R Z322 u5 5),Z3868,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1189,(R u101 Z1933 101),(R u121 Z3038 121)⟩,⟨⟨(R u11 Z566 11),Z4050,(R u11 Z566 11),(R u11 Z566 11)⟩,Z1389,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3322⟩,⟨(R Z799 u48 48),Z1540,Z2639,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3749,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u43 Z1774 43),Z2841⟩,⟨⟨Z375,Z3923,Z375,Z375⟩,Z1216,Z1983,(R u57 Z3117 57)⟩,⟨⟨Z634,Z4110,Z634,Z634⟩,Z1432,(R (R Z2353 u48 48) u62 62),Z3385⟩,⟨Z897,Z1563,Z2656,Z3589⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3787,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1104 85),Z1842,Z2882⟩,⟨⟨(R u42 Z466 42),Z3953,(R u42 Z466 42),(R u42 Z466 42)⟩,(R Z1256 u17 17),(R Z2033 u48 48),(R u126 (R Z3207 u122 122) 126)⟩,⟨Z687,(R u21 Z1455 21),(R u57 Z2490 57),Z3458⟩,⟨(R Z930 u81 81),Z1588,Z2678,Z3619⟩⟩,⟨⟨⟨Z177,Z3830,Z177,Z177⟩,(R u21 Z1143 21),(R u37 Z1879 37),(R u57 Z2923 57)⟩,⟨⟨Z502,Z4022,Z502,Z502⟩,(R (R Z1314 u28 28) u58 58),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3262⟩,⟨Z734,Z1503,(R Z2589 u122 122),Z3508⟩,⟨Z970,Z1614,Z2696,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1020,(R u42 Z1727 42),Z2814⟩,⟨⟨Z335,Z3875,Z335,Z335⟩,Z1194,(R u101 Z1938 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z602,Z4058,Z602,Z602⟩,(R Z1393 u75 75),(R u37 Z2284 37),Z3327⟩,⟨(R Z803 u48 48),(R u126 Z1544 126),Z2644,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R Z1788 u33 33),Z2851⟩,⟨⟨Z404,(R (R Z3931 u48 48) u112 112),Z404,Z404⟩,Z1220,(R u101 Z1996 101),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R Z644 u5 5),(R (R Z4134 u48 48) u112 112),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1436,Z2382,Z3412⟩,⟨Z903,Z1573,Z2660,Z3601⟩⟩,⟨⟨⟨Z156,Z3813,Z156,Z156⟩,(R u85 Z1109 85),Z1846,Z2886⟩,⟨⟨(R u42 Z474 42),Z3963,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u121 Z1274 121),Z2049,Z3225⟩,⟨Z692,(R u21 Z1462 21),Z2541,Z3471⟩,⟨Z941,Z1595,Z2682,Z3637⟩⟩,⟨⟨⟨Z184,Z3835,Z184,Z184⟩,(R u85 Z1157 85),(R u101 Z1895 101),(R u121 Z2935 121)⟩,⟨⟨(R Z511 u106 106),Z4030,(R Z511 u106 106),(R Z511 u106 106)⟩,(R Z1337 u122 122),(R u43 (R u11 Z2177 11) 43),(R u126 Z3294 126)⟩,⟨Z748,Z1514,Z2594,Z3515⟩,⟨Z981,(R (R Z1629 u28 28) u64 64),Z2766,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3724,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1036,(R Z1735 u33 33),(R Z2827 u53 53)⟩,⟨⟨Z354,Z3883,Z354,Z354⟩,Z1199,Z1958,Z3088⟩,⟨⟨(R Z612 u75 75),(R (R Z4070 u48 48) u112 112),(R Z612 u75 75),(R Z612 u75 75)⟩,Z1424,(R Z2299 u41 41),Z3339⟩,⟨Z808,Z1553,Z2648,Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R (R Z1817 u97 97) u107 107),(R Z2856 u117 117)⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z3937,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,Z1225,(R u101 Z2000 101),(R u126 Z3186 126)⟩,⟨⟨Z651,Z4141,Z651,Z651⟩,Z1440,(R u43 Z2400 43),Z3428⟩,⟨Z922,Z1579,Z2664,Z3609⟩⟩,⟨⟨⟨Z161,Z3821,Z161,Z161⟩,Z1129,Z1859,Z2898⟩,⟨⟨(R u42 Z479 42),(R (R Z3972 u48 48) u112 112),(R u42 Z479 42),(R u42 Z479 42)⟩,Z1293,(R Z2059 u112 112),(R (R Z3233 u59 59) u64 64)⟩,⟨Z720,(R u85 Z1475 85),Z2560,Z3495⟩,⟨Z954,Z1599,Z2686,Z3644⟩⟩,⟨⟨⟨Z190,Z3858,Z190,Z190⟩,(R u85 Z1167 85),(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨⟨(R u43 (R u11 Z522 11) 43),Z4035,(R u43 (R u11 Z522 11) 43),(R u43 (R u11 Z522 11) 43)⟩,Z1341,(R u43 (R u42 Z2225 42) 43),(R u126 Z3301 126)⟩,⟨(R Z775 u75 75),Z1527,Z2610,Z3522⟩,⟨(R Z988 u81 81),Z1634,(R u126 Z2790 126),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3743,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,(R (R Z1763 u97 97) u106 106),Z2837⟩,⟨⟨Z364,(R (R Z3909 u48 48) u112 112),Z364,Z364⟩,Z1206,(R u37 Z1970 37),(R Z3101 u122 122)⟩,⟨⟨(R Z616 u75 75),Z4078,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1428,Z2325,Z3359⟩,⟨Z820,Z1558,Z2652,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3782,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1084 21),Z1822,Z2863⟩,⟨⟨(R u65 Z449 65),Z3945,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1239 57),Z2023,(R u126 Z3199 126)⟩,⟨⟨Z677,Z4153,Z677,Z677⟩,Z1446,Z2428,Z3437⟩,⟨Z926,Z1584,Z2674,Z3614⟩⟩,⟨⟨⟨Z165,Z3826,Z165,Z165⟩,(R u21 Z1133 21),Z1869,Z2908⟩,⟨⟨Z491,Z3980,Z491,Z491⟩,(R (R Z1310 u28 28) u58 58),(R u42 Z2132 42),Z3258⟩,⟨(R u11 Z725 11),(R u85 Z1490 85),(R Z2566 u58 58),Z3501⟩,⟨(R Z962 u17 17),Z1605,Z2690,Z3652⟩⟩,⟨⟨⟨Z288,Z3862,Z288,Z288⟩,(R u85 Z1171 85),(R u37 Z1912 37),(R u121 Z3026 121)⟩,⟨⟨(R u43 (R u11 Z531 11) 43),Z4043,(R u43 (R u11 Z531 11) 43),(R u43 (R u11 Z531 11) 43)⟩,(R (R Z1363 u28 28) u59 59),(R u42 Z2238 42),Z3317⟩,⟨Z785,(R u126 Z1533 126),(R Z2618 u59 59),Z3534⟩,⟨Z995,Z1653,Z2795,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3713,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1014 u28 28),Z1712,Z2806⟩,⟨⟨(R Z323 u5 5),Z3870,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1190,(R u101 Z1934 101),(R u121 Z3040 121)⟩,⟨⟨(R u11 Z567 11),Z4053,(R u11 Z567 11),(R u11 Z567 11)⟩,(R Z1390 u75 75),(R (R (R Z2272 u106 106) u107 107) u112 112),Z3323⟩,⟨(R Z800 u48 48),(R u126 Z1541 126),Z2641,Z3553⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u43 Z1782 43),Z2842⟩,⟨⟨Z376,Z3924,Z376,Z376⟩,Z1217,(R u101 Z1985 101),(R u57 Z3118 57)⟩,⟨⟨(R Z639 u5 5),Z4111,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1433,(R u126 Z2365 126),Z3388⟩,⟨Z898,Z1566,Z2657,Z3593⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,(R u85 Z1106 85),Z1843,(R Z2883 u64 64)⟩,⟨⟨(R u42 Z469 42),Z3954,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u121 Z1265 121),(R Z2035 u48 48),(R u126 (R Z3209 u122 122) 126)⟩,⟨Z688,(R u21 Z1456 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3467⟩,⟨(R Z932 u81 81),Z1589,Z2679,Z3620⟩⟩,⟨⟨⟨Z178,Z3831,Z178,Z178⟩,(R u21 Z1144 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2925 57)⟩,⟨⟨(R Z507 u106 106),(R (R Z4025 u48 48) u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,Z1325,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3263⟩,⟨(R u11 Z735 11),Z1506,(R Z2591 u122 122),Z3509⟩,⟨Z971,Z1620,Z2698,Z3660⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3719,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1023,(R u42 Z1729 42),Z2815⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,Z1195,(R u101 Z1939 101),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z604,Z4061,Z604,Z604⟩,Z1421,(R u37 Z2285 37),Z3328⟩,⟨Z804,(R u126 Z1545 126),Z2645,Z3564⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,(R u21 Z1077 21),Z1797,Z2852⟩,⟨⟨Z405,Z3932,Z405,Z405⟩,Z1221,(R u101 Z1997 101),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z645,(R (R Z4137 u48 48) u112 112),Z645,Z645⟩,Z1437,(R u43 Z2394 43),Z3424⟩,⟨(R Z906 u17 17),Z1574,Z2661,Z3602⟩⟩,⟨⟨⟨Z157,Z3816,Z157,Z157⟩,(R u85 Z1110 85),Z1848,Z2888⟩,⟨⟨(R u42 Z475 42),Z3964,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u121 Z1277 121),Z2050,Z3227⟩,⟨Z695,(R u21 Z1464 21),Z2547,Z3472⟩,⟨Z943,Z1596,Z2683,Z3639⟩⟩,⟨⟨⟨Z185,Z3837,Z185,Z185⟩,(R u85 Z1158 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2936 121)⟩,⟨⟨(R u43 (R u11 Z516 11) 43),Z4031,(R u43 (R u11 Z516 11) 43),(R u43 (R u11 Z516 11) 43)⟩,(R Z1338 u122 122),(R u43 (R u11 Z2188 11) 43),Z3295⟩,⟨(R Z771 u75 75),Z1517,Z2600,Z3517⟩,⟨Z982,(R Z1630 u64 64),(R (R Z2774 u53 53) u62 62),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1037,Z1750,(R Z2829 u53 53)⟩,⟨⟨Z358,Z3884,Z358,Z358⟩,Z1200,(R u37 Z1959 37),Z3095⟩,⟨⟨(R Z613 u75 75),Z4071,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1425,(R u101 Z2304 101),Z3341⟩,⟨Z809,Z1554,Z2649,Z3570⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3775,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u21 Z1081 21),Z1818,(R Z2858 u117 117)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3939,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,Z1226,Z2009,(R u126 Z3187 126)⟩,⟨⟨(R Z669 u69 69),Z4144,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1441,(R u43 Z2401 43),Z3433⟩,⟨Z923,Z1580,Z2665,Z3610⟩⟩,⟨⟨⟨Z162,Z3823,Z162,Z162⟩,(R u21 Z1130 21),Z1866,Z2905⟩,⟨⟨Z480,Z3973,Z480,Z480⟩,Z1294,(R Z2061 u112 112),(R (R Z3234 u59 59) u64 64)⟩,⟨Z721,(R u85 Z1478 85),(R Z2562 u58 58),Z3496⟩,⟨(R Z957 u17 17),Z1600,Z2687,Z3645⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3859,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1168 85),(R u37 Z1908 37),(R u121 Z2941 121)⟩,⟨⟨(R u43 (R u11 Z525 11) 43),Z4038,(R u43 (R u11 Z525 11) 43),(R u43 (R u11 Z525 11) 43)⟩,(R u11 Z1353 11),(R u43 (R u42 Z2226 42) 43),(R u126 Z3303 126)⟩,⟨(R Z776 u75 75),Z1529,Z2613,Z3524⟩,⟨Z989,Z1641,Z2792,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3745,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),Z1765,Z2838⟩,⟨⟨Z370,Z3918,Z370,Z370⟩,Z1213,(R u37 Z1971 37),(R Z3102 u122 122)⟩,⟨⟨Z617,(R (R Z4105 u48 48) u112 112),Z617,Z617⟩,Z1429,Z2329,Z3372⟩,⟨Z883,Z1560,Z2653,Z3577⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3783,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),Z1825,Z2875⟩,⟨⟨(R Z455 u75 75),Z3946,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u57 Z1242 57),Z2024,(R u126 Z3204 126)⟩,⟨⟨Z678,Z4164,Z678,Z678⟩,Z1447,(R (R Z2429 u107 107) u112 112),Z3439⟩,⟨Z927,Z1585,Z2675,Z3615⟩⟩,⟨⟨⟨Z172,Z3827,Z172,Z172⟩,(R u21 Z1140 21),Z1870,Z2909⟩,⟨⟨Z496,Z4017,Z496,Z496⟩,(R (R Z1311 u28 28) u58 58),(R u42 Z2135 42),Z3259⟩,⟨(R u11 Z729 11),Z1496,(R Z2567 u58 58),Z3503⟩,⟨Z967,Z1606,Z2691,Z3653⟩⟩,⟨⟨⟨Z290,Z3863,Z290,Z290⟩,Z1182,(R u37 Z1913 37),(R u121 Z3027 121)⟩,⟨⟨(R u43 (R u11 Z532 11) 43),Z4046,(R u43 (R u11 Z532 11) 43),(R u43 (R u11 Z532 11) 43)⟩,Z1369,(R u42 Z2239 42),Z3318⟩,⟨Z789,(R u126 Z1536 126),(R Z2619 u59 59),Z3540⟩,⟨Z1001,Z1654,(R u126 Z2796 126),Z3707⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
