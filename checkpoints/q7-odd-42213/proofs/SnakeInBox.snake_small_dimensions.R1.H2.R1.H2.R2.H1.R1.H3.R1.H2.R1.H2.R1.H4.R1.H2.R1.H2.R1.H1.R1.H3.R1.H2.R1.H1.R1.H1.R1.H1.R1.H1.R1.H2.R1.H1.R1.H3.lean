import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 9076653869361651925142) (lf 16577781943) (lf 9518817198302440767492)) (node (lf 1220629) (lf 7084410014100092207262) (lf 3440961) (lf 1220629)) (node (lf 12953329823) (lf 14027448521) (lf 2064419) (lf 12953329823)) (node (lf 11611185293) (lf 132506789404873) (lf 11611185293) (lf 11611185293))) (node (node (lf 10000375941) (lf 136901614280857) (lf 139104999932092) (lf 10000375941)) (node (lf 100615582834835) (lf 581699) (lf 3514795) (lf 100615582834835)) (node (lf 55528357437477) (lf 14967070875) (lf 15772057652) (lf 55528357437477)) (node (lf 62125695639569) (lf 1941739) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 110510650499207) (lf 139101174472891) (lf 3326211) (lf 110510650499207)) (node (lf 120407194820755) (lf 127007083520135) (lf 12080840756) (lf 120407194820755)) (node (lf 10846928735012479320070) (lf 1144036915530023070) (lf 1638595) (lf 10846928735012479320070)) (node (lf 8855301943827497320592) (lf 140203907735783) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 918828892453707908) (lf 35738356146207) (lf 3522857) (lf 918828892453707908)) (node (lf 87421577519247) (lf 14027432133) (lf 92369580261406) (lf 87421577519247)) (node (lf 8560118009301034107016) (lf 1062977070778040516) (lf 16644866148) (lf 8560118009301034107016)) (node (lf 11363464594523139899412) (lf 1007667) (lf 11363464594523139899412) (lf 11363464594523139899412)))) (node (node (node (lf 1597573) (lf 101717107974313) (lf 16712122552) (lf 1597573)) (node (lf 3557007381) (lf 1581121) (lf 3227975) (lf 3557007381)) (node (lf 12953329817) (lf 14027432137) (lf 100066832859176) (lf 12953329817)) (node (lf 1433647) (lf 128108608430249) (lf 1433647) (lf 1433647))) (node (node (lf 13221666949) (lf 136901614182553) (lf 14093889002893577273406) (lf 13221666949)) (node (lf 819742003734659206) (lf 1859779) (lf 3252619) (lf 819742003734659206)) (node (lf 99517413531813) (lf 16980353243) (lf 13423263798) (lf 99517413531813)) (node (lf 132503030849705) (lf 1941613) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 110510650499205) (lf 139101174472877) (lf 3547567) (lf 110510650499205)) (node (lf 51131384569883) (lf 1044949476249747652) (lf 15302066276) (lf 51131384569883)) (node (lf 127005875314855) (lf 14899970208) (lf 2031811) (lf 127005875314855)) (node (lf 3959873587) (lf 140203773452495) (lf 3959873587) (lf 3959873587))) (node (node (lf 43432789811215) (lf 69823216607263) (lf 3440941) (lf 43432789811215)) (node (lf 8191075032088930599054) (lf 15906480325) (lf 16644292638) (lf 8191075032088930599054)) (node (lf 1925293) (lf 131407277777095) (lf 2031846) (lf 1925293)) (node (lf 846777897163571348) (lf 2023651) (lf 846777897163571348) (lf 846777897163571348)))) (node (node (node (lf 1335443) (lf 101717107875993) (lf 8523833435) (lf 1335443)) (node (lf 99516339658901) (lf 11806492703664705503264) (lf 3342667) (lf 99516339658901)) (node (lf 417827) (lf 16174948497) (lf 125355600674856) (lf 417827)) (node (lf 12819226791) (lf 136904835899593) (lf 12819226791) (lf 12819226791))) (node (node (lf 10134610055) (lf 12819341499) (lf 1148555360443678910) (lf 10134610055)) (node (lf 828746454143238280) (lf 11953940561512599404548) (lf 3383707) (lf 828746454143238280)) (node (lf 125905424130181) (lf 139103053652125) (lf 16644489270) (lf 125905424130181)) (node (lf 97318390276241) (lf 139104396091597) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 110512261243017) (lf 139100905906333) (lf 3359007) (lf 110512261243017)) (node (lf 121506572181645) (lf 1044949476249731208) (lf 17046896766) (lf 121506572181645)) (node (lf 6715398561535624495238) (lf 8634112179769926238370) (lf 1638507) (lf 6715398561535624495238)) (node (lf 12148170899) (lf 9372022478413690945710) (lf 12148170899) (lf 12148170899))) (node (node (lf 927837191354310790) (lf 140200686117047) (lf 3473717) (lf 927837191354310790)) (node (lf 35736342749213) (lf 15906480269) (lf 12214255651) (lf 35736342749213)) (node (lf 1925307) (lf 9076843046387410583718) (lf 2031723) (lf 1925307)) (node (lf 1499191) (lf 2056371) (lf 1499191) (lf 1499191)))) (node (node (node (lf 9463472261) (lf 106115288703129) (lf 16980598971) (lf 9463472261)) (node (lf 3691175955) (lf 869299194305118368) (lf 3359063) (lf 3691175955)) (node (lf 1466531) (lf 778263) (lf 139649252048936) (lf 1466531)) (node (lf 8781505959783715618958) (lf 132506789159081) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 7305658333200028598407) (lf 35738221977629) (lf 70927023743041) (lf 7305658333200028598407)) (node (lf 32437673631771) (lf 1630279) (lf 15436218384) (lf 32437673631771)) (node (lf 8412490009117514285188) (lf 14967070879) (lf 15772155968) (lf 8412490009117514285188)) (node (lf 132504104607913) (lf 8855504637150434525356) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 95118293082253) (lf 35738356244511) (lf 3227943) (lf 95118293082253)) (node (lf 8117414157133615890572) (lf 1794255) (lf 15436316700) (lf 8117414157133615890572)) (node (lf 10920940892388331913224) (lf 13134550210374361710628) (lf 17047289982) (lf 10920940892388331913224)) (node (lf 1482805) (lf 1085498367919390896) (lf 1482805) (lf 1482805))) (node (node (lf 7674638256168252833928) (lf 140200551866551) (lf 3506487) (lf 7674638256168252833928)) (node (lf 10805829789) (lf 16040730831) (lf 1884195) (lf 10805829789)) (node (lf 12685025453) (lf 136904835916005) (lf 16644964464) (lf 12685025453)) (node (lf 100617327796375) (lf 16712130791) (lf 100617327796375) (lf 100617327796375))))) (node (node (node (node (lf 1106053) (lf 9076626847213796245654) (lf 136905775456441) (lf 1106053)) (node (lf 29139004465171) (lf 9371810785588751548574) (lf 3522881) (lf 29139004465171)) (node (lf 106113677893785) (lf 132505178595529) (lf 17046683683) (lf 106113677893785)) (node (lf 15906218149) (lf 132506789404841) (lf 15906218149) (lf 15906218149))) (node (node (lf 11074117765) (lf 106115288604825) (lf 1139548160517701820) (lf 11074117765)) (node (lf 87421443301511) (lf 1614019) (lf 3391845) (lf 87421443301511)) (node (lf 29139809902597) (lf 9224371956933029675162) (lf 16644472884) (lf 29139809902597)) (node (lf 62126769446929) (lf 1958123) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 92919001325703) (lf 139100906021045) (lf 3350935) (lf 92919001325703)) (node (lf 981886983818403986) (lf 1035941177349128326) (lf 12215058486) (lf 981886983818403986)) (node (lf 100617059377319) (lf 14967087265) (lf 1884227) (lf 100617059377319)) (node (lf 1466419) (lf 132507192058063) (lf 1466419) (lf 1466419))) (node (node (lf 1171471) (lf 69823350956063) (lf 3244331) (lf 1171471)) (node (lf 122606218076311) (lf 14832771277) (lf 13423067166) (lf 122606218076311)) (node (lf 10994736881380318609442) (lf 1062977070778040484) (lf 139653278580836) (lf 10994736881380318609442)) (node (lf 1387141674136010772) (lf 811059) (lf 1387141674136010772) (lf 1387141674136010772)))) (node (node (node (lf 1204359) (lf 101717107974297) (lf 136905708339384) (lf 1204359)) (node (lf 86321931657363) (lf 11806208975238779502624) (lf 3342663) (lf 86321931657363)) (node (lf 12953329809) (lf 114912724066449) (lf 105564391079976) (lf 12953329809)) (node (lf 11879702695) (lf 136905372803301) (lf 11879702695) (lf 11879702695))) (node (node (lf 13221798021) (lf 7084382990303170461848) (lf 14093889002892771967038) (lf 13221798021)) (node (lf 101715631349911) (lf 1613893) (lf 3449251) (lf 101715631349911)) (node (lf 125905692598437) (lf 139103053766813) (lf 125356540198966) (lf 125905692598437)) (node (lf 106114751783057) (lf 62129722662989) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 92919001325701) (lf 139101174472861) (lf 3358995) (lf 92919001325701)) (node (lf 51131384602653) (lf 936859236700815496) (lf 1884312) (lf 51131384602653)) (node (lf 127004935774343) (lf 14899871904) (lf 17047249022) (lf 127004935774343)) (node (lf 3691405331) (lf 140203773452463) (lf 3691405331) (lf 3691405331))) (node (node (lf 87420906365063) (lf 106115691405495) (lf 3375413) (lf 87420906365063)) (node (lf 8191210140627843104918) (lf 13758931085) (lf 139648580960286) (lf 8191210140627843104918)) (node (lf 1532079) (lf 9076870068535266394310) (lf 2064614) (lf 1532079)) (node (lf 828761849185206420) (lf 2023635) (lf 828761849185206420) (lf 828761849185206420)))) (node (node (node (lf 1597587) (lf 136901614297257) (lf 8523833403) (lf 1597587)) (node (lf 99516071190661) (lf 11806492703664571285536) (lf 3375445) (lf 99516071190661)) (node (lf 811043) (lf 119860928987282) (lf 15436415016) (lf 811043)) (node (lf 16040452263) (lf 128108474212521) (lf 16040452263) (lf 16040452263))) (node (node (lf 11208417415) (lf 1548349) (lf 1148555360443547838) (lf 11208417415)) (node (lf 828750302635278472) (lf 125907840344261) (lf 3441023) (lf 828750302635278472)) (node (lf 125906229502117) (lf 1826911) (lf 139650191573046) (lf 125906229502117)) (node (lf 132503030833321) (lf 139104396091565) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 24740957921293) (lf 7084401006900703232156) (lf 3408159) (lf 24740957921293)) (node (lf 8117288054694580748428) (lf 12175328519692063703106) (lf 10469269532) (lf 8117288054694580748428)) (node (lf 8486285992611741450374) (lf 1876069) (lf 16107765872) (lf 8486285992611741450374)) (node (lf 12550856883) (lf 70926084202605) (lf 12550856883) (lf 12550856883))) (node (node (lf 6493974569610265067656) (lf 106115691307167) (lf 3522869) (lf 6493974569610265067656)) (node (lf 35736342749201) (lf 1695823) (lf 12215148598) (lf 35736342749201)) (node (lf 1053944579064430754) (lf 9076870068535266164902) (lf 2031851) (lf 1053944579064430754)) (node (lf 1396149973036711974) (lf 1859763) (lf 1396149973036711974) (lf 1396149973036711974)))) (node (node (node (lf 10000343173) (lf 136902151184565) (lf 17114816699) (lf 10000343173)) (node (lf 3691241495) (lf 869299194036617376) (lf 3424599) (lf 3691241495)) (node (lf 1859747) (lf 188022797156374) (lf 13423247412) (lf 1859747)) (node (lf 1450033) (lf 136904835670185) (lf 1450033) (lf 1450033))) (node (node (lf 1122313) (lf 35738221912093) (lf 3227907) (lf 1122313)) (node (lf 50029859676187) (lf 5302181895) (lf 16644177936) (lf 50029859676187)) (node (lf 1368103) (lf 17114587343) (lf 131954281152576) (lf 1368103)) (node (lf 7084346957107568115856) (lf 1957999) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 112710479126669) (lf 35738356211759) (lf 3375401) (lf 112710479126669)) (node (lf 86441664234464075638292494) (lf 1053962173398220994) (lf 16644276252) (lf 86441664234464075638292494)) (node (lf 128104984289445) (lf 130307766132963) (lf 15436906596) (lf 128104984289445)) (node (lf 1387141674136125476) (lf 1085498367650955440) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 10109040946669330530323) (lf 140200551866527) (lf 3522871) (lf 10109040946669330530323)) (node (lf 88521357598865) (lf 14966972615) (lf 1884323) (lf 88521357598865)) (node (lf 11879686285) (lf 128108608659657) (lf 139654083887216) (lf 11879686285)) (node (lf 135801968320663) (lf 16712130743) (lf 135801968320663) (lf 135801968320663))))) (node (node (node (node (lf 1204357) (lf 9076653869361651826838) (lf 16712122600) (lf 1204357)) (node (lf 1946329107) (lf 9371810785588751483038) (lf 3547567) (lf 1946329107)) (node (lf 10805813401) (lf 114912858284177) (lf 17046986878) (lf 10805813401)) (node (lf 15906349229) (lf 136904835915977) (lf 15906349229) (lf 15906349229))) (node (node (lf 13221601413) (lf 136902151184553) (lf 139104060407996) (lf 13221601413)) (node (lf 100615985504407) (lf 1630403) (lf 3482023) (lf 100615985504407)) (node (lf 55528894308389) (lf 1810525) (lf 139650057355316) (lf 55528894308389)) (node (lf 106114751783081) (lf 1925347) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 110511187370119) (lf 139100906021021) (lf 3449251) (lf 110511187370119)) (node (lf 981886983952621714) (lf 110514274869385) (lf 12886147136) (lf 981886983952621714)) (node (lf 127005338443943) (lf 14899970256) (lf 1884355) (lf 127005338443943)) (node (lf 3691421747) (lf 140203907735759) (lf 3691421747) (lf 3691421747))) (node (node (lf 17043571204103) (lf 69823216705567) (lf 3309867) (lf 17043571204103)) (node (lf 122606218043535) (lf 15906513101) (lf 125354929586206) (lf 122606218043535)) (node (lf 1433773) (lf 1044961022799544484) (lf 1925350) (lf 1433773)) (node (lf 103915996881045) (lf 203417839222834) (lf 103915996881045) (lf 103915996881045)))) (node (node (node (lf 1335431) (lf 136901614297269) (lf 16712007864) (lf 1335431)) (node (lf 99516071190675) (lf 11806492703664705601584) (lf 3244363) (lf 99516071190675)) (node (lf 303139) (lf 16174948553) (lf 13087604776) (lf 303139)) (node (lf 12819243183) (lf 132506789388489) (lf 12819243183) (lf 12819243183))) (node (node (lf 2617319431) (lf 9150449853405433594024) (lf 14093884496544365527102) (lf 2617319431)) (node (lf 720660063086346376) (lf 6778626117) (lf 3416479) (lf 720660063086346376)) (node (lf 99517145063557) (lf 16980353229) (lf 15436529718) (lf 99517145063557)) (node (lf 132504104607919) (lf 62129722662957) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 110511187370117) (lf 139100905971885) (lf 3391773) (lf 110511187370117)) (node (lf 85837127663781805736280084) (lf 1044945627757707400) (lf 1925272) (lf 85837127663781805736280084)) (node (lf 127005875364007) (lf 14765654176) (lf 15302459492) (lf 127005875364007)) (node (lf 12282405043) (lf 9372026984762366017742) (lf 12282405043) (lf 12282405043))) (node (node (lf 113809185431687) (lf 106115691405471) (lf 3391797) (lf 113809185431687)) (node (lf 1318945) (lf 15906611405) (lf 11275624488) (lf 1318945)) (node (lf 1925295) (lf 9076870068535266394278) (lf 17047535742) (lf 1925295)) (node (lf 846776247694688404) (lf 2023603) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 873787397950718084) (lf 136901614297241) (lf 17114833147) (lf 873787397950718084)) (node (lf 810733704834072708) (lf 106115691421881) (lf 3391829) (lf 810733704834072708)) (node (lf 1351843) (lf 565269) (lf 15771959336) (lf 1351843)) (node (lf 12819226767) (lf 136905372803273) (lf 12819226767) (lf 12819226767))) (node (node (lf 13355901063) (lf 35738222026805) (lf 1148555359906676926) (lf 13355901063)) (node (lf 828750302635262088) (lf 125907571875973) (lf 3506559) (lf 828750302635262088)) (node (lf 125906229436549) (lf 8523603999) (lf 13423345728) (lf 125906229436549)) (node (lf 106114751766673) (lf 139104127590605) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 42333143965709) (lf 9298023808194401632412) (lf 3490079) (lf 42333143965709)) (node (lf 8117414157133615939732) (lf 1695949) (lf 13423050780) (lf 8117414157133615939732)) (node (lf 1384489) (lf 13134568226422340206660) (lf 2031816) (lf 1384489)) (node (lf 12282388627) (lf 132507057856721) (lf 12282388627) (lf 12282388627))) (node (node (lf 7674566190327676371080) (lf 140200686117039) (lf 3359031) (lf 7674566190327676371080)) (node (lf 35736342732817) (lf 14027448519) (lf 12885426211) (lf 35736342732817)) (node (lf 90673421238059478307602444) (lf 1908841) (lf 2064619) (lf 90673421238059478307602444)) (node (lf 1396149973036711958) (lf 1126035161941164210) (lf 1396149973036711958) (lf 1396149973036711958)))) (node (node (node (lf 11074084997) (lf 101716973658265) (lf 139105000063196) (lf 11074084997)) (node (lf 3691175943) (lf 869298094524989600) (lf 3490135) (lf 3691175943)) (node (lf 1351717) (lf 14967087323) (lf 125356405981236) (lf 1351717)) (node (lf 35737416572945) (lf 893035) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 22541129293831) (lf 33538661785629) (lf 3252619) (lf 22541129293831)) (node (lf 87421711769747) (lf 1468216364241534982) (lf 1245219) (lf 87421711769747)) (node (lf 30239724216359) (lf 14966972575) (lf 16644571200) (lf 30239724216359)) (node (lf 8855301943827497320616) (lf 69826572574799) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 112710479093893) (lf 35738356211743) (lf 3408169) (lf 112710479093893)) (node (lf 86441664369572614550798358) (lf 7315497029) (lf 139648446742556) (lf 86441664369572614550798358)) (node (lf 8560118005452542083208) (lf 130307766132933) (lf 15772450916) (lf 8560118005452542083208)) (node (lf 1387141674136125460) (lf 1085497268139327664) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 10134659219) (lf 140200551833775) (lf 3375425) (lf 10134659219)) (node (lf 106113677910169) (lf 16040845519) (lf 2031651) (lf 106113677910169)) (node (lf 15906250925) (lf 128108608659625) (lf 2064632) (lf 15906250925)) (node (lf 7010591510958326464662) (lf 17114783975) (lf 7010591510958326464662) (lf 7010591510958326464662))))) (node (node (node (node (lf 1335429) (lf 106115288719541) (lf 136905708339384) (lf 1335429)) (node (lf 1946329093) (lf 9371810785588483047582) (lf 3227973) (lf 1946329093)) (node (lf 10805780625) (lf 16174948559) (lf 98967321215016) (lf 10805780625)) (node (lf 15906218125) (lf 136904835915945) (lf 15906218125) (lf 15906218125))) (node (node (lf 11074183301) (lf 136902151184537) (lf 2089087) (lf 11074183301)) (node (lf 100615582834823) (lf 1728707) (lf 3391859) (lf 100615582834823)) (node (lf 55528088969221) (lf 6241755165) (lf 13087719478) (lf 55528088969221)) (node (lf 97318524493969) (lf 2056427) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 110512261111943) (lf 139101174472885) (lf 3514795) (lf 110512261111943)) (node (lf 33537051025429) (lf 128106595131529) (lf 1638552) (lf 33537051025429)) (node (lf 100616656707719) (lf 122060556337312) (lf 2031683) (lf 100616656707719)) (node (lf 3557187603) (lf 140203907735727) (lf 3557187603) (lf 3557187603))) (node (node (lf 25840603766799) (lf 69823216672799) (lf 3326251) (lf 25840603766799)) (node (lf 7010483411371519295630) (lf 14832738501) (lf 15436333086) (lf 7010483411371519295630)) (node (lf 1532077) (lf 1062975421309026468) (lf 16108011632) (lf 1532077)) (node (lf 846777897163571364) (lf 2056439) (lf 846777897163571364) (lf 846777897163571364)))) (node (node (node (lf 1597575) (lf 106115288719513) (lf 2056315) (lf 1597575)) (node (lf 86321931657349) (lf 96718788228421268288176160) (lf 3293515) (lf 86321931657349)) (node (lf 319523) (lf 14027399313) (lf 13423149096) (lf 319523)) (node (lf 16040468655) (lf 132506789388457) (lf 16040468655) (lf 16040468655))) (node (node (lf 4764852231) (lf 9150449853405299277976) (lf 1148555360443678942) (lf 4764852231)) (node (lf 828750302635278484) (lf 6778560517) (lf 3359103) (lf 828750302635278484)) (node (lf 125906229469349) (lf 16980353181) (lf 15772074038) (lf 125906229469349)) (node (lf 106114751766697) (lf 139104396091621) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 110511187435657) (lf 139100905971869) (lf 3440925) (lf 110511187435657)) (node (lf 85837127663781805736230924) (lf 1044949476249747592) (lf 2031768) (lf 85837127663781805736230924)) (node (lf 127005875298439) (lf 15504023779) (lf 1884360) (lf 127005875298439)) (node (lf 12550840499) (lf 8855513644349823500462) (lf 12550840499) (lf 12550840499))) (node (node (lf 927837190414786694) (lf 106115691372719) (lf 3424565) (lf 927837190414786694)) (node (lf 18144022470673) (lf 14832738445) (lf 12080021539) (lf 18144022470673)) (node (lf 1532067) (lf 8781695141208057757862) (lf 16108052592) (lf 1532067)) (node (lf 846777897163456660) (lf 2056419) (lf 846777897163456660) (lf 846777897163456660)))) (node (node (node (lf 1089541) (lf 106115288703145) (lf 16980599003) (lf 1089541)) (node (lf 1237015) (lf 106115691421873) (lf 3424597) (lf 1237015)) (node (lf 1368227) (lf 186923151294484) (lf 16644374568) (lf 1368227)) (node (lf 16040583343) (lf 136905372803241) (lf 16040583343) (lf 16040583343))) (node (node (lf 13356032135) (lf 35738221977645) (lf 1148553160883421374) (lf 13356032135)) (node (lf 17044376608787) (lf 1026932878448541828) (lf 3539327) (lf 17044376608787)) (node (lf 6641602578041397330052) (lf 17114587355) (lf 15436611648) (lf 6641602578041397330052)) (node (lf 132504104607917) (lf 139104127590573) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 86321394720901) (lf 1564735) (lf 3293473) (lf 86321394720901)) (node (lf 8117414155484147122316) (lf 1794253) (lf 125354795368476) (lf 8117414155484147122316)) (node (lf 10920940892388331929636) (lf 13134568226422340206628) (lf 2064584) (lf 10920940892388331929636)) (node (lf 6863008549520194945170) (lf 1085498367919587536) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 7674638256168252850312) (lf 105015911309471) (lf 3408183) (lf 7674638256168252850312)) (node (lf 1297054836638056464) (lf 14966989007) (lf 1638563) (lf 1297054836638056464)) (node (lf 11879686309) (lf 62129454227497) (lf 17047576702) (lf 11879686309)) (node (lf 1396149973036613654) (lf 17114800375) (lf 1396149973036613654) (lf 1396149973036613654)))) (node (node (node (lf 13221568645) (lf 136901614280873) (lf 139105000063164) (lf 13221568645)) (node (lf 87421443301523) (lf 565315) (lf 3318163) (lf 87421443301523)) (node (lf 29140078370853) (lf 14832853147) (lf 15436513332) (lf 29140078370853)) (node (lf 62126769446953) (lf 876643) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 22541129293829) (lf 106115557187765) (lf 3293443) (lf 22541129293829)) (node (lf 120407194837147) (lf 127007486189767) (lf 11275534376) (lf 120407194837147)) (node (lf 30239321546759) (lf 17114587295) (lf 1638467) (lf 30239321546759)) (node (lf 8855234388183685070992) (lf 69826572574767) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 918828891648401540) (lf 69823350956087) (lf 3457321) (lf 918828891648401540)) (node (lf 86441664369572614550765582) (lf 5167947789) (lf 10603487262) (lf 86441664369572614550765582)) (node (lf 8560118009301034123400) (lf 130307766132901) (lf 131956697071716) (lf 8560118009301034123400)) (node (lf 1387137825643986964) (lf 1007715) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 10403111059) (lf 140200551768223) (lf 3408193) (lf 10403111059)) (node (lf 10805829785) (lf 14966972559) (lf 2031779) (lf 10805829785)) (node (lf 12684992677) (lf 136905372803303) (lf 17047683198) (lf 12684992677)) (node (lf 9076653869361651925158) (lf 17114783927) (lf 9076653869361651925158) (lf 9076653869361651925158))))))
set_option maxRecDepth 65536 in
private def p1652298 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f60fe83ed0409 0x128a102c1cd0401 0xbac02f44a3895a 0xbae258849880bf) (w 0xdb22c0c4b108e9 0x7d22c1c3ed07e6 0x12cc23c842907c2 0x126c24e8445088e)) (q (w 0x26c0e281f4888b 0x126e25884ae888f 0x12ce29e82290a15 0x5ca2c2c0ff0165) (w 0x1132136c26d04e6 0x10542104273895a 0x161e1cd840c889b 0x146c28385898452))) (q (q (w 0x12b423f458b8a46 0x163e11384b28b1b 0x12cc2c782230a2d 0x87411085168967) (w 0x11be255846e8b1f 0x14a22c8c58108d5 0x142628485310b0e 0x13a4271858709c1)) (q (w 0x1256256849489c3 0x131c2648391099d 0x16362c6846c8b27 0x12fc2628225099d) (w 0x12ac24b44bf8966 0x113e0678317089e 0x163c28382290a45 0x12ae20a841e892f)))) (q (q (q (w 0x11f2262c25f0851 0x160423e45078962 0x120423781e28b1f 0x6bc0b944818516) (w 0x6e60dc829c8b2b 0x10922cbc30d0699 0x127c2474599875e 0x123e0b182d308ca)) (q (w 0x119a2cdc3fb0811 0x802233c1630886 0xdc0ae459d87fe 0x16861f183588b3f) (w 0x5ca2d1c24f0841 0xb8416745a58832 0x5dc0b942e1859a 0x11b6256846c8b4f))) (q (q (w 0x152627f85490029 0x16a610882290a61 0x7a20eac1d50029 0x9e40b945ab849e) (w 0x12be28384ae8b5b 0x16be08a811702b9 0x15e22d8c3ff0405 0x58a2d9c57f0872)) (q (w 0xfdc204446588ca 0x3fc19f834a8b6b 0xc7e18f83488b6f 0x7022dcc32f0b45) (w 0x75410145bb82ee 0x7560a484010582 0xbec18e82e705b5 0x16ea173c34b069a))))) (q (q (q (q (w 0x7f40af815d04fa 0xecc0d983dc8b77 0x16ae0e685aa8b7b 0x40e081824b0539) (w 0x10ba2dfc04f0159 0x12a421d45c1882a 0x5ca2e1c00108c6 0x12322e2c243049a)) (q (w 0xed41b045c78952 0x172e0e281f28b93 0x946122825102e5 0x5ca220c4430881) (w 0x7ac0f4827702fe 0x127213bc1cd040a 0x4940ab44438942 0x74c0b9415786ee))) (q (q (w 0x127612f85ca83a7 0x220dc41b02e5 0x80221dc43d0876 0x10f608b814d03a6) (w 0x11ea230c44908c1 0x5140b9447b8892 0x11262248472828b 0x58a239c5c302c5)) (q (w 0x1234169416388c6 0x6c60d8817288c7 0x7a2246c19f02ad 0xf8426245c382fe) (w 0x173e02b80d88b9b 0x10a22e8c3b706c5 0x129422f45d387c2 0x106e1d3841a88bf)))) (q (q (q (w 0x10c2252c25d03ed 0x141c24c45d5882a 0x11d4258845a8933 0x141e12e85ca88eb) (w 0x9522ebc0510169 0x16440ee425582fe 0x17661fc84048b23 0x176e19a82630851)) (q (w 0x17760ef83e306ad 0xfb420f835f03cd 0xd7e206840907ce 0x107c1f8817703cd) (w 0xcfc21945df82fa 0x73c09c81e68bc3 0xd3c1b6416782ce 0x2d400e81ea8bc7))) (q (q (w 0xce406145e58126 0xc241a640c381ce 0x19c23940e7865a 0x37c05c80b700ca) (w 0x10b2032c0ef01ba 0x6c057406787a6 0x8c412a401b8166 0xa6a05cc1eb03d2)) (q (w 0x6dc0b942558316 0xa6414e826b04de 0x10b6135817287a7 0x7fa155c2ab0595) (w 0x107a239c3ff04e2 0x107c2ba45e7875e 0x169e0c685a68bd3 0xa740f481ef039e)))))) (q (q (q (q (q (w 0x17b61f981e68bd7 0x7fa220c4410001 0xa1212ac26f04aa 0x9f42d642858462) (w 0x17be09a81ea8b5b 0x9f4218819303fd 0x80a0c9c3ff082a 0x6460e682050322)) (q (w 0x5ca13ec4af0855 0x12be1f384190322 0xa1610281910509 0x2a22e1c5c303d5) (w 0x120a2f8c0050006 0x95c0ff4483890a 0x17ce0c581fc890b 0xa12102c5ad0409))) (q (q (w 0x7340f4819104ee 0x8161ff82048323 0x9de0e681930b89 0xa162b381a10971) (w 0x12e61868381059d 0x406080826d0535 0x17d6124824102e5 0x17de2fa818f0ba9)) (q (w 0x17ce13785f30535 0x12e229dc1a10a75 0x171c24344b98582 0x10ca158c2b105a6) (w 0x9ee20d817304f6 0x17ac1f883a1083d 0x106e123829903d2 0x10d621a83e7086d)))) (q (q (q (w 0x10de273809b0a59 0x2a60e681d10151 0x8e01181810271 0x8a02fc02500bd) (w 0x4640eb4023822a 0xf461d183d083af 0xb0a1e6c3a30799 0xe8c1e742c3854a)) (q (w 0xd461548350879f 0xada153c2a70625 0x45c0a842b78546 0x54e08b815282a3) (w 0x4e2189c3a10771 0x45409b4139822a 0xee608a85a6826f 0xaf20a0c10f0281))) (q (q (w 0x26c25242bd8542 0x93612685de890f 0x10f2173c2a305cd 0x5bc0b3443d8802) (w 0x5be15281d482cf 0x1ea000c43f0001 0x11a40ba407b8896 0x75624882d282eb)) (q (w 0x1142152c4a707c9 0x12c403d42d38962 0xa9625682a480f7 0x11621f2c4a108a9) (w 0x12a4244443f8952 0x114624f84568897 0x52000c49f0001 0xaa400a42a38546))))) (q (q (q (q (w 0x115628680148553 0x5222bc5410029 0x149c00a44598a96 0x562a2801488d3) (w 0xb6a009c01305b5 0x3c16d40098012 0xb6e08d8350801f 0x115208dc11b0551)) (q (w 0x13dc22b42a989da 0x1156282845886a3 0x5222bc4f308d1 0x10f40fe401589f6) (w 0xa5e14b85f6887b 0xa2a22cc1250bb9 0x11a612e84470b1e 0x122609285a103b5))) (q (q (w 0x4e2248c0450971 0x760f585c3003a 0x122623684a30911 0x2400780130a91) (w 0xad4168449f8ae6 0xa8a250c38d061a 0x1522252c0a70142 0x7d2050c0a70142)) (q (w 0xdc2253c25d0136 0x1082254c1490802 0x111a256c313030a 0x16b42ce44b184ce) (w 0xc341cc82ce8973 0x10cc0cb828089db 0x7aa279c4150b82 0x107227dc1cd025a)))) (q (q (q (w 0x2dc03d44ad895a 0x9e41dc407b838e 0x160c0af815d03fe 0x5241ff83c10706) (w 0x9e611c8468838f 0xe0e0e28591088d 0x9d414d446984ba 0x10b213ac5f5052e)) (q (w 0xa7414c81ab036a 0xa5e137829a836b 0x6ae0da85f50356 0x79a0dac2750531) (w 0x59c0e78275804e 0x9340c6817302cf 0xa6e20d829d0532 0x79c17681830625))) (q (q (w 0xf9c1f6841f0842 0x10840be85a4885b 0x10542194505884a 0xa6e123829a8a1b) (w 0x59e0e7816703d1 0x7b418983f10845 0x364011805900b6 0x72e0e581f480b7)) (q (w 0xc4a293c3770ac1 0x11522a0c41f05da 0x11562bb8009001e 0x151602b804900f1) (w 0x124004830500f1 0x994214404980ae 0x73410381e880f3 0xc161cf8356840f))))))) (q (q (q (q (q (q (w 0x1082103c247040d 0xc120f6c1ed07e2 0xac1514305873a 0xe7e1d981388547) (w 0x1702151c1150545 0x9f414843b3878a 0xfc620c842284fb 0x160424d85cd03e9)) (q (w 0x152e20b849e8847 0xa8a2c1c419083d 0x4c22a42a3801e 0x6b40b944558aee) (w 0x4540f341ad836e 0x16040fa41b78232 0xadc166458f88fa 0x97c21142e185c2))) (q (q (w 0xb6e1d282da8847 0x1676167801f0591 0x7a229dc19d0a75 0x65c1e7427584ea) (w 0xf3e15b82ca832f 0x9fe1e3827f0861 0x79a2d0c3f70809 0xfb420f8275073e)) (q (w 0xc041a5439f87ce 0x1ba19ec33d0b4b 0xce407580e9032a 0x18c03b406f85b2) (w 0xa0c0b5828680c7 0xbfc018807081d3 0xbbc068806080e3 0x1d403b817b0042)))) (q (q (q (w 0x1862f880948043 0x34602680930169 0x1072075c3430841 0xa9c1fa4195875e) (w 0x9c41ff81b48507 0x17d40d68296836b 0x10b2138c3d30482 0xae41b54287873e)) (q (w 0xbbe1fc8406852f 0x3720a9c03302a5 0x42c0d540c98192 0x6ae10b81b88217) (w 0x6e610e812f03dd 0x7721a1c301068d 0x92c212439f8112 0x36400c80ac87a7))) (q (q (w 0x105413f4019811e 0x3ee07d85be84ff 0x1762203c0ff015d 0x89c20645a7870a) (w 0xfe41bf84048b7f 0x17361bc85d88b8f 0x10ca2eec0f90691 0x65e1fb842f032e)) (q (w 0x65a18fc321063d 0x10540ca4197867a 0x160e1d785828bbf 0xc8a250c04d0941) (w 0xd3c1b243238652 0x864084841a8bd7 0x17e607f83408bef 0x151c2a183850a7d))))) (q (q (q (q (w 0x150e1fc85428a7f 0x7d60e2825f03e9 0x151c29f85430809 0x150e028801c8a7f) (w 0x2b22fdc24f0b31 0x52c0ae45fd808a 0x17fe18682d08297 0x2ca300c14902b9)) (q (w 0x166a301c0a7008a 0x524101459b842a 0x7c01480b08c0b 0x4bc04681ea803f) (w 0x182602880b28c0f 0xeca2a1c5430161 0x10fc0a043b38676 0x6060c081368283))) (q (q (w 0xada21fc20903d1 0xb26164859d05d2 0x167609781cf03cd 0x4da2cac1a50b29) (w 0xd840bf860b8056 0x10741f7817f86c6 0xfc22ccc3af0b32 0x3a1f8c17304a2)) (q (w 0x5ca306c3010612 0x108420e81850462 0x13e61fc84f8830b 0x13ee104809309f5) (w 0x10220a6c14d0bc5 0x178e27e84f989f2 0x12f42f1822109f9 0x183e09985d08bc7)))) (q (q (q (w 0x175207ec0fd0531 0x1672308c3c107fa 0x76a10bc217047e 0x61c189423f8892) (w 0x11dc24e418785e2 0x103c20a82a50a06 0x13bc0898111021e 0xcbc21041138bc6)) (q (w 0x22411984d3054b 0x43408881df03b6 0x1782086c5e309de 0x140c12b84df07ee) (w 0x160424e85cb0a0e 0x13d4089810d08d6 0x166c27884f9044e 0x178c277810f097a))) (q (q (w 0x3f2086c50109fa 0x14405640fd8446 0x44617b834c821f 0xc4a089c4010299) (w 0x89c204414d82fa 0x41c188834a82fb 0x1c6072807085e3 0x1ea072c21d0c0d)) (q (w 0x3c413c407b8106 0xdbc1f483728107 0x3960e880e4843b 0xb820e8c38b0b31) (w 0x17ea014c2cd0052 0x4c1514279865e 0x10940c380d88547 0x1407c80c4830f)))))) (q (q (q (q (q (w 0x8c09c80d701b2 0x105c19585a28047 0x3e6187834c81af 0x5740b0818b0361) (w 0xd220d8c12f0b3a 0x73421f41118222 0x7142c7828c85ef 0xeb4247436f84be)) (q (w 0x4341ac835705ba 0x99c04d81f685bb 0xc02083ce83ef 0xd5e24582bc8083) (w 0x1102032c10d00c9 0x43421d4373821a 0x608680008877 0x119a21fc10d08c9))) (q (q (w 0x4340b14441821a 0x436086848e82c7 0x22e045808f0a91 0x15b2224c3f70b81) (w 0xf72232c3f707f2 0x45c0a24467875e 0x8640684145843a 0x5940b582528917)) (q (w 0x12e40a181d282cb 0x82c2f7414383fa 0x8e41cf41d38126 0xe7e200860483fb) (w 0x123e1d083a70bd1 0x12761d083a7083d 0xe8c1b6803706d5 0x112c15e4037874a)))) (q (q (q (w 0x1f405a42bd88c6 0x75c1fa407d8166 0xdae1c8840c83af 0x54e0ff81530401) (w 0xd820ffc37306ad 0x123a1abc3630c16 0x163414643738466 0x112e197825287eb)) (q (w 0x101211fc23f096d 0xdc0a8446387f6 0x8942b283f906da 0x118c1d183a502da) (w 0x5a4110844a806f 0x107424e84cd02e2 0x15d401b83a70742 0xfdc19f842e806f))) (q (q (w 0x1592112c3a3074e 0x159201bc03705de 0x15bc1bfc03706fe 0xeb41d5810c874b) (w 0x15941fc8408821b 0xe9c197841c8757 0xa54247442f8742 0xeac20185770862)) (q (w 0xa561d183a7006e 0x10bc140820d04a5 0x5a4255820d844a 0x10c41d0817102da) (w 0xdc1d584030aee 0x15d414a83a3074e 0x157409281da844b 0x11fc236856506f2))))) (q (q (q (q (w 0xdfc2b7819f051a 0x148412f8373038a 0x88429c852f0a2a 0x133411382150452) (w 0x76e01b83ab044a 0x15dc255820d0ba9 0x5a429c84390aea 0xe840b8816d0746)) (q (w 0x76c01b83ab0806 0x89c2664037874a 0xde2b983ab006e 0x49e09382af06b1) (w 0xf4a0b4c30f068d 0x48421f416d865e 0x5c61fe85c08243 0x7fa0edc38d08cd))) (q (q (w 0x82c2d541ff8542 0x82c2d8420d8122 0x896123829c842b 0xdc2114c037095d) (w 0x45c0b94281829e 0x804101826b04de 0x6dc20d4201806e 0x91c26182190212)) (q (w 0x4241124207840e 0x104c03c42958432 0xabe082859680f3 0x58a1a3c32f09ad) (w 0x115212cc25904c2 0x31c14543598672 0xabe19782ae818f 0xdc608f823d03c5)))) (q (q (q (w 0x17021b9c20f08e5 0x72a1bcc3fd0796 0xedc09b41cb8132 0x5ce01b8172826f) (w 0x9b2173c03705cd 0xdc21e426d806e 0x94601b825086ff 0x16b21d0c0370771)) (q (w 0xdc08043a3806e 0xe9601b85f48203 0x9ea1d3c0370b89 0xdc0c8427b806e) (w 0x9de01b82768323 0x71a102c0370409 0xdc00441c7806e 0xa6e01b829a8013))) (q (q (w 0x3a1d5c0370a09 0xdc009400f806e 0x12601b80488027 0x9c20d6c0370359) (w 0xdc0da4271806e 0x42e01b810a836b 0x16520c2c0370309 0xdc30643b9806e)) (q (w 0xfc601b83f087a7 0xa8a0d8c0370361 0xdc0a242a3806e 0xde01b8142828b) (w 0xa6a0a1c37308ad 0xdce12381b7836e 0x52090c0010241 0x560048013001e)))))))) (q (q (q (q (q (q (q (w 0x100e02883990bfd 0x45608c811503d5 0x50a217c097015d 0x464003800d022e) (w 0x4c15440078022 0x10642a0400d8012 0x9341dc83ab042e 0x91c11281ab034a)) (q (w 0x45e13b82f68023 0x4661f681cf09e5 0xbb4189827f04f5 0x10841f681190252) (w 0x6e40f481ef0956 0x17aa0a1c117082a 0x8dc21f41ab86fa 0x4142eb41b9846a))) (q (q (w 0x85e02884ec83df 0x12ac21f8189074d 0x8520c4c3a9075a 0x1440584147828e) (w 0x9440d38072842b 0x15c06980d901c2 0x6a40d9817280af 0x1e00381b480e7)) (q (w 0xaec06d80bb03a9 0xe8c01b40d3805e 0x36e0c783a6806f 0xe9c03983c707b1) (w 0x107420f82e30486 0x50a039c4150762 0x3c00640e181d6 0x9ac0b9400d81ce)))) (q (q (q (w 0x69e0e6839e8287 0xe241cf83f30951 0xa740d7826c8367 0xee408040fd81fa) (w 0x3f607e82490482 0x1612080c26f0285 0x3fc07e414380a2 0x5be0b781b281fb)) (q (w 0x43a0d9c18302e5 0x2440f741b5820a 0x7be052840683ab 0x15a2112c4fb0141) (w 0x8120d3c225034e 0x8040c842258142 0x113a0c8c1cd0b86 0x15619382ad00aa))) (q (q (w 0x23405081470a91 0xe9c05c41478126 0x7340a340b983d2 0x69e0d384ce828f) (w 0x102c1cd859b098d 0x13020d3c1a707f6 0x69e0aa81a70b16 0x1742100c38705dd)) (q (w 0x824291412b8256 0x15220d3c1a70426 0x58204fc09f0146 0x27a051c3990352) (w 0x155426780ff01a2 0x6a6188834c81a3 0x3462aa80d10285 0x15a2037c0c100dd))))) (q (q (q (q (w 0xe3c1b140c186f2 0xedc0b94143875e 0x8d62e881728427 0x14410b83990b3d) (w 0x90e1c485688483 0x7ac054803302ba 0x52a124c051042a 0x24c2a485690712)) (q (w 0x1440688249011a 0x420a5c555099e 0xb5c1a040118212 0xd1415b82fb04db) (w 0x9be2018217061a 0xbac17082b90635 0xa3c2b4847d0712 0x9bc19682b684f7))) (q (q (w 0xb541e7426f8806 0xe240cc83cd05f2 0xd401882e102b6 0x73c05481730066) (w 0x68c13d823303d2 0x8542eb81070976 0x136c078805109fe 0x109c096812903aa)) (q (w 0xc62bc84e9066a 0xce1c482c10051 0xc404685490ad2 0x14421380e904de) (w 0x14f4298825d0136 0xd4c27484ff0022 0x1cc15b4031825a 0xccc06040738806)))) (q (q (q (w 0xae412182e08153 0x11f417580a90636 0x8cc1d381a3051e 0x175c08380e10976) (w 0x4429e80f100a2 0x34427481d509b6 0xd4c0398579082a 0x2a627f84cf0aaa)) (q (w 0x1134255832d0625 0x15fc03980a903ca 0x52c094812d0062 0x97404d855506a6) (w 0x13fc2be80110a7a 0x133c06884e90a62 0x6c42e881c08063 0x15241d382410bda))) (q (q (w 0x5740b080930316 0x4bc07283930492 0x15f400880310ac2 0x133c2aa80d100a2) (w 0x8d2018c4ff034e 0x62c1d3859d0bda 0xe4c054c15d02c2 0x1032070c12f00a2)) (q (w 0x17e41a240e9872e 0xb5416b82e5069a 0x2a2096c4ad083a 0x153a054c12f0b5e) (w 0x161c204814b87f2 0x80428f40318062 0x133a018c0310a46 0x87c0aa815b892e)))))) (q (q (q (q (q (w 0x125c26041618062 0xc60b0803102aa 0x82427f8147022d 0x122c0508608822f) (w 0x16ca0a3c2090212 0x13ec08b80e104de 0x3440a3853d0afa 0x13fc26785550412)) (q (w 0xfec28441178a62 0x55408b821f0812 0x2342a441178062 0x12c021811a828f) (w 0x3941c780a90286 0x17c400f4043825e 0x12c039826e8097 0x1554201804301a2))) (q (q (w 0x15f427f81f1099e 0x15a41e481708087 0x12e194832d093e 0xcec27f80c1074d) (w 0x79c094831280e7 0x90c16840a98956 0x1074256830905d2 0x15540708051082a)) (q (w 0x15fa060c4cf09fe 0x2a42bc843900e6 0xcb424f833b0232 0x34407080c10652) (w 0x10e42bf84cf0aaa 0x7c414480430af2 0x133a021c57d09fe 0x15f4021853d0022)))) (q (q (q (w 0x56c27f81170062 0x87c074404382aa 0x87c10085670086 0xc601884390086) (w 0x87c10085b50ad9 0xb0a018c0430062 0x1ce16682d105ea 0x1ca054c0bd0a91)) (q (w 0x29c09882b50c02 0x1441c982110142 0x2240da84da80e7 0x11a427540a78102) (w 0xe1c1cd854e817b 0x85c17384028183 0xcdc24f40d1861a 0x39619f85dc81c3))) (q (q (w 0x782074c33f032d 0x151425d4117823a 0x12208cc19b0346 0x12ec18580570656) (w 0x13fc0cd81a30232 0xca4196849e8093 0xcf4194849e80af 0x4662aa80e70692)) (q (w 0x180208dc0e70aa9 0xce424f411d8712 0x3fc08c4129867a 0x46c0944119899e) (w 0x133c07f85550232 0x92c0d283aa8233 0x32c06441298206 0x4be2cd852c8193))))) (q (q (q (q (w 0x176426585890a9d 0x92c15240c18182 0x56e1c284048287 0x58626583f9098e) (w 0x5c629685a70a51 0x65e29483910a55 0x105421882fd0a19 0x86c12382868333)) (q (w 0x69e1c88404834b 0x6c619c831f0645 0x424008835f036d 0x872008c2470436) (w 0x12142e941b58786 0xf0c1ed41b78386 0x70e0a785488383 0x4de1b0813706c9))) (q (q (w 0xd92094c32f0251 0xf7209ac2b5026a 0x6b415982a30606 0xfbc1b18361082e) (w 0x6b61d785e70b06 0x6aa0e7c3cb06d9 0x13a2098c2b50262 0xc0424f41ab8232)) (q (w 0x6b61c681ac83ab 0xd420edc30d03b5 0x3e0098009001e 0x17220dac2bf0369) (w 0xc0c0e041e18566 0xce02380328383 0x12d4023c5d303bd 0xfa40bf85e683cb)))) (q (q (q (w 0x5fe1c583af07ce 0xffc0f4c3b300ad 0x5dc1b142018bbe 0xbc4117420986ae) (w 0x94c0dd823102a6 0xf44197817905fa 0xfcc1a781950bce 0x80410483e907de)) (q (w 0x76c18683d7031e 0x54e2aa838d075e 0x5e606c80190301 0x15320c0c5a70ab1) (w 0x169c2a941958b4e 0x44420b80148377 0x132c082812d01ce 0x41407384ac8403))) (q (q (w 0x153c2b684cb082a 0x8fc2624209865e 0x103c1198333038a 0x4b40c383490a52) (w 0x49421c81050b36 0x56c0ca81bb098e 0x109c197808107f2 0xcbc100854e82b7)) (q (w 0x3a607f80e8832b 0x4f424684750b95 0x106410941bb84b6 0xed4198841c8403) (w 0xdac1fd822a8427 0xb942564215834e 0x87e082834c8437 0x94421082010849))))))) (q (q (q (q (q (q (w 0x4c15381d68403 0x444279835b066e 0x166c08285a101ca 0x914197841d07ee) (w 0x4e20a8213054a 0x136409781c503f9 0x8e412f83f481cb 0x39626c812f01ca)) (q (w 0x4be2b3819f0872 0x9620ebc32f0401 0x9740a0c2610282 0xb441b482ca83fb) (w 0x175419b849f0612 0x8061fe850d0332 0x3e2109c0e10691 0x3cc26d84bb065e))) (q (q (w 0x3e62aa80ed01e2 0x56411b802d0281 0x11841498291091a 0xddc092819f0906) (w 0x104036826c805b 0x22c160814f0072 0x173a01cc04f015a 0x22c0564041811e)) (q (w 0x152a036c2c1058a 0xcbc08d84210222 0x17a047c4cf020a 0x2b40bc804f0ba2) (w 0x10bc1b7414181b2 0x148c1448531045a 0x10cc0cc80e0829f 0x5941da818501c3)))) (q (q (q (w 0x105427f844d083a 0x31619080c482cb 0x126c23685d303b9 0x5e6146847d08fe) (w 0x71412f83f503b9 0x74e0e681d2830b 0x5a20dac3810369 0x7c40034169820e)) (q (w 0x2e005806e800f 0xac2037c22301f9 0xa8415e40fd853e 0x4361ce810c83bb) (w 0x4a205cc1150171 0xc1416e41158446 0x1e10780068253 0x4441a483b506b1))) (q (q (w 0x8842064223883a 0x8be07f833c8457 0x1132115c3950455 0x1012118c233068e) (w 0x166c0b8423588ca 0x67c04184d8846f 0x147c2b3820909ce 0x15b420a80e90a26)) (q (w 0x8dc1a985a7072a 0xca4196800e8413 0xcfc224834905f2 0x129c27180ff0b6e) (w 0x7140ef846b0b02 0x143c28d8559024a 0x58411a82370412 0x13442c985a0801f))))) (q (q (q (q (w 0x88c11980bc8413 0x14cc1978105054a 0xca422a40bd8b36 0x3fc111833d01ce) (w 0x2f426e808309d6 0x158c0bf857b033e 0x146429285590a66 0x166c20285a107ce)) (q (w 0x15641c88562817b 0x11a404182308447 0x144428e819f09ca 0xe541c8855f01d2) (w 0x153a074c4150b4e 0x3a4118c54d0b9a 0x166c05e81970446 0x652007c00f0412))) (q (q (w 0x6c400a40bd855e 0x10dc07f833d01ce 0x77c235858103ea 0x144c0b88125038a) (w 0xfac1f385a70b36 0x3619e800c81d3 0x58428f80e90809 0x4ba074c00f0b4e)) (q (w 0x109c289851f017a 0xca4096412f8b4e 0x3fc0064195882e 0x3a41ca812e801b) (w 0x3a6007816106a6 0x274000803f01ed 0x564148823908a2 0x6e40fa84470396)))) (q (q (q (w 0x160422f847f030a 0x11b421c819f0376 0xdd42a9846b08e2 0x171c12f81c503be) (w 0x153c29481250bb2 0x3a428785510a36 0x3c29f81610b36 0x131c10a84c881d3)) (q (w 0x61411982a481ef 0x159c21c819f01ca 0x144c0b8855b02fe 0x169c20283e70b36) (w 0x3c074828901ee 0x4ba072c5a70a3e 0x3dc07283950722 0x8c4007828901d2))) (q (q (w 0xfdc0be400f81d2 0x11940be853681cb 0x3a62d3800f0996 0x14d426380e50ab1) (w 0xa72072c00f01d2 0x14da074c41f029a 0x12c4273412f8b7e 0x16040738015067a)) (q (w 0x77c29b846b0212 0x16420a6c1c5024a 0x99c07484470466 0x5f427080e707ce) (w 0x142c25f800d0212 0x4bc1ca8195029a 0x3942138237038a 0x3c2d3835302c2)))))) (q (q (q (q (q (w 0x5f2006c5a70a3e 0x58400685350296 0xe442ad400d801e 0x3411885a7025e) (w 0x108a006c00f02c2 0x139c21b847d066a 0x10e40cf822f051a 0x3e12f8567002a)) (q (w 0xfe42cd82370ada 0x16d4096832d032a 0x144c1b5840907ce 0x8ac1b5842d0466) (w 0x153c110840907f2 0x56110840907f2 0xfe41b581a50a6d 0x42072c2210812))) (q (q (w 0x54072853509ee 0x36060800d02c2 0x16f41618035006d 0x1441868217038e) (w 0x802008c3ff0766 0xfbc30740158056 0xe9c2c185e702e6 0xebc1c683d7031e)) (q (w 0x8a201ac56103b6 0x7342f381e70266 0x6c3018146806f 0x82c05280ff03de) (w 0x17f405480d48037 0x244197824f0032 0x63406140a581fe 0x5ec0de816902d6)))) (q (q (q (w 0x1ac03b802100ea 0xc3c04680930a92 0x1ae07f804f01f6 0x2fc02e83430011) (w 0x36406a809f01c6 0x244197824f014a 0x26c0d5400981fe 0x12ac0b381b280eb)) (q (w 0x82c0c9827703ce 0x79c0998204814b 0x82c0e982770142 0x12e025844c8153) (w 0x46c18e82ff093d 0x41c17881a900ee 0x66c0ce84bb009e 0x1584092848100ef))) (q (q (w 0x8e4078815304c6 0x46426d853109d2 0x133c18682af00ea 0x148c14485170aaa) (w 0x11e23680468187 0xa44016847f096e 0x494131819f0872 0xc3c01c8168805b)) (q (w 0x15c401680f30976 0x8e426d81050a62 0x10e4274826302f2 0xd4c2bf8517033e) (w 0xb62aa84cf0ad2 0x50403682810115 0xdec1a78401026e 0xb42b085690032))))) (q (q (q (q (w 0x8e426d832f020a 0x13a413181790466 0x155426785310232 0x10e42918319012e) (w 0x15fc0618579033e 0x2ba00cc00d0a2e 0x3fc26d80450116 0x8b427482390b0a)) (q (w 0x640f8809b030a 0x30c2bc8439033e 0x145c2aa84cf0a46 0x25c144800d0afe) (w 0x152424885688033 0xd4c2a1808d0126 0xf5a01cc20b039a 0xebc0ed803701b6))) (q (q (w 0xe601c8561071a 0xc3403a85310416 0x342aa84cf09fe 0x4a2036c019012e) (w 0x1d61bb81270242 0xb0424f800b0a91 0x4d410e81e1057e 0x1d42b0837b069e)) (q (w 0x104420981f30276 0x128c26285d307be 0x11fc2b485810936 0xeec1de83bf08fa) (w 0x27407a827d0522 0x136c25d825f0132 0x3fc004806b0a62 0x133c2a385710036)))) (q (q (q (w 0xc6404b82890aaa 0x67c2bf84390032 0x3428b806d0af2 0x23404981c28017) (w 0x15a420081910406 0x26c29881cd0416 0x25c00c800b09d2 0x2e00684cf09fe)) (q (w 0x37c027810700c5 0x66c0ce82d30976 0x4940f1848108d6 0x11a429881530ac2) (w 0xa2428b85230472 0xabc26d80f1061a 0x4642748555099e 0x126418d4019801a))) (q (q (w 0x674031c2b90516 0x41c01584bb0596 0x9d42f281eb0466 0x73428b804d0126) (w 0x28401c406b8416 0xc3427f820b00d6 0x133c15784db01e2 0xcd413180190aaa)) (q (w 0x342bf811909d2 0x62c0a840398016 0x1b61c081b50382 0x1084164823300c5) (w 0xd141a08417083a 0x12441c0806d00ae 0xabc26d80f1061a 0xcd41318555099e))))))))) (q (q (q (q (q (q (q (w 0x342bf811909d2 0x342b480390016 0xc3403b403986a6 0x18c01c803480c7) (w 0x13a419a82630032 0x133c27f830d0232 0x342bf85170aaa 0x126c02340198016)) (q (w 0xe623e847f006b 0xb2023c00d0231 0xcbc25d80410142 0xa4426d80ed01e6) (w 0x5e401c82330472 0x14c402384e904c6 0x67c2bf8439099e 0x148c09280190af2))) (q (q (w 0x77a016c00d0a2e 0xb40e2842308d6 0x642bc84390016 0x145c29181250afe) (w 0xcd40d5402d801a 0x342bf802d0073 0xbc1ef8074805b 0x176c03c80b70176)) (q (w 0x128c06e80df0636 0x11fc16982eb0936 0xa441de83bf08fa 0x3c419a826304fa) (w 0x83400d84db09d2 0x155426785470ae2 0x67c2bf84390016 0x3428b80190af2)))) (q (q (q (w 0xc3c155402f805a 0x10625d8317009e 0x12ea023c0f50196 0x244274805b01e6) (w 0x11c26d832f0012 0xa4415c823301da 0x11f4249831b051a 0x15542678423088a)) (q (w 0x15e40cf84390016 0xb41a985170032 0x15fc017853104be 0x342bf8039001a) (w 0x8e404784da805b 0x98c0bc802f8466 0x15fc21c811909d2 0x145c00c8579033e))) (q (q (w 0x15fc01c800d0a46 0xae4023405b801a 0x124c18d828d0522 0x97c211844508fa) (w 0x6c004853109b6 0x342bf8555099e 0xdec14b831a8013 0x15a41758401069e)) (q (w 0x9f414883bb08fa 0x10e410684db01e2 0xfc200dc57f04c6 0x31402c835d02d6) (w 0x2b416582cf00fe 0xc3c0b480d501b2 0x12ec1978091009e 0x3b407880f309b6))))) (q (q (q (q (w 0xa3414882b90466 0x108c222847d0636 0x13a4131801b0a62 0x155426784ff0012) (w 0x26006857f0872 0x16c004800d0071 0x15e40cf802d0ac2 0x15fc28b800b0032)) (q (w 0x83c1384009801a 0x66248806c8017 0x53411981ad0ac1 0x14c400c82670706) (w 0x165c19480570016 0x15fc28b855509fe 0x46427484cf0212 0x2e00680090a7a))) (q (q (w 0x6e22e803508b5 0x77c22c83e100cd 0x11b4251849b005b 0xddc22e845b0036) (w 0x11b40f2401b824a 0x5d201ac45307ca 0x8f41d6805308de 0xe609281a106e2)) (q (w 0x11b425184b50059 0x19422983e5006a 0x22c04b84db0072 0xec01f80b50166) (w 0x151c2b8801b02b2 0x6e09283770342 0x5c18d80d30001 0x1ec02a8441087e)))) (q (q (q (w 0x25c05082d305d6 0x17cc23580ef0072 0x92c1d281e309b6 0x99413482990466) (w 0x15c4092801b04ae 0x13a419a85170a8e 0x2c2bc857f0232 0x12ec2aa81090c06)) (q (w 0x14f410784ff0216 0x2e00684cf0012 0xb1c15a84a50165 0x107c1f785d106ce) (w 0x9ac08083a1076e 0x5e107829d0532 0x6e1f483f304a9 0x6c1b2837b0ad1))) (q (q (w 0x13415a80b5004e 0x5c1d285f30142 0x13fc107800b0ac2 0x14f426781090aaa) (w 0x102005c00d0012 0x23c26d80c900ca 0xc6c08f81230572 0x12541f2844303be)) (q (w 0x8cc23b847908da 0x99c04d8383088e 0x15c40058531038a 0x145c2aa84cf0a8e) (w 0x15fc08c84e9066a 0x1c41a5400b801a 0x11418780210166 0x6342a481bf0756)))))) (q (q (q (q (q (w 0xa6c14c808d035a 0x86420d848b049a 0x2c2918295048e 0x13fc004853d0212) (w 0x260068555099e 0xf4a005c1e90b2d 0xd341a4808b066e 0x8e426d832f030e)) (q (w 0x95c07040178466 0x15e40cf80170902 0x46c29e80f90016 0x10542aa84cf000e) (w 0x4941a9811909d2 0xf40fe400787fe 0xddc01c815702b2 0x10c42b483c10af2))) (q (q (w 0x1204238825708be 0x14f411c819d03c6 0x41c08484db0976 0xffc00380ed020a) (w 0x13a420a84cf0ae2 0x145c09280090232 0xff40704007801a 0x14f408485690236)) (q (w 0x160422384a704ae 0x14c40e281df08d6 0x145c2678125000e 0x2408c84e9082a) (w 0x4441094007801a 0x15c19d85a48017 0x2e2aa811b0016 0xc5c16f80bb01f9)))) (q (q (q (w 0x9cc24a80cf019a 0x1204145812308fe 0x15c179819904ae 0x14c41ff8165064a) (w 0x1c2b082390106 0x46427485710a46 0x67408284db01da 0x42429e81070976)) (q (w 0x145c26780090016 0x7340524007801a 0x1054075804a802f 0x2ec03481dc8037) (w 0xccc06e831b01be 0x121c09f856906f2 0x11f4169858105d6 0x8cc1d380550516))) (q (q (w 0x14c404d825d0036 0x13fc2b88353002e 0x136c076811909d2 0x41c25d819d020a) (w 0x2400581090a7a 0x1c0068517099e 0x13fc0e680a88043 0xd3c1bd81ce805b)) (q (w 0x121c09d856907fa 0xd6145847d0b02 0x97400d8233074e 0x842b0802d0a62) (w 0x12ec29e819d000e 0x2c07681070212 0x145c004811909d2 0x342aa84cf09fe))))) (q (q (q (q (w 0x9c08e8568800f 0x2d403e808b012a 0x155402882110c06 0x13a401784688013) (w 0x6bc18940218232 0x17c404a816d0206 0x12fc05a807d0c12 0x2429880210a7a)) (q (w 0x1440aa80d10236 0x148c2678555000e 0x26006811906a6 0x5cc16c84190505) (w 0xb6c16181f903f6 0x7c08e815d0146 0x16f401580050006 0x13b4186840304de))) (q (q (w 0x45a001c0510732 0x180424d846d036e 0x11fc1c481490802 0x10e4147856908fa) (w 0x16a400185790346 0x8e413184690a62 0x42426d84bb0a7a 0x240768105020e)) (q (w 0x13fc08c84e9066a 0x133c2aa800700a2 0xd4c00685230afe 0x1740ea82d08007) (w 0x35404f8025017e 0x16028810f01b2 0xe2400280330115 0xb842f8810e800b)))) (q (q (q (w 0x111418d82b90052 0x14427483350136 0x12004c5310afe 0x8cc11c84db065e) (w 0x8440398608800b 0x7c0108530803f 0x155400380030ac2 0x860068523099e)) (q (w 0x2d403e80610c11 0x14f425f806f022a 0x55427f801f0042 0x133c2aa800700a2) (w 0x7e00680030ac2 0x1cc2b4813102dd 0x8e423485310b52 0x42427484db0a7a))) (q (q (w 0x158400f80ff020a 0x1c27f85230006 0xe00684cf0aaa 0x3400381d90085) (w 0xe6400840038006 0x2841d180148023 0x18040af85bb02ee 0x14427f83890292)) (q (w 0x16a427f80110ad2 0x136c11c84690a62 0x14f408c84e9020a 0x2c08381090a46) (w 0x133c2aa80070006 0x7640184011801a 0x2c084853d0022 0x3426780070006))))))) (q (q (q (q (q (q (w 0x74c2e182248007 0x1e27f820b039a 0x7b420c81830045 0x16e412780d7084a) (w 0x3fc2f8400d865e 0x170c05a80b10272 0x10241f6801d03d6 0xf6a008c2210b36)) (q (w 0x56c29a4015831a 0x171c287851b02fa 0x762d383f90302 0x58400e80bd0a9d) (w 0x1354044851a803b 0x147c04484d8803f 0x8e00f85a70043 0x86a00ec003003a))) (q (q (w 0x10740b0821f07aa 0x8c2d08415065e 0x58200ec003003a 0xc040801d0022) (w 0x69c1f381428023 0x761a984c701ee 0x10e419c843706dd 0x159c29b800f050a)) (q (w 0x166c0b8856d0a3e 0x87c18783490b9a 0x414073836b044e 0x69c1f382a50466) (w 0x7442e68513065e 0x17342a7801d065e 0x442e680030042 0x5f4009801e801f)))) (q (q (q (w 0x109c1fb8209034e 0x441a98003001e 0x8841b5854e801f 0x442e6800f02c2) (w 0x3e4131828a801f 0x14ec244853d08fe 0x12ec29382330496 0xc3c2748579030e)) (q (w 0x15841a68119061a 0x2c2bf8555065e 0x136c18a84cf020a 0xc04085230112) (w 0x32008c00f0a2e 0x3600880030102 0x150c09c809700d5 0x82c0e681eb0b86))) (q (q (w 0xe0400a86108027 0x6c1d383c70ad2 0x155418684ff0016 0x3c41318012802b) (w 0xcd429882070a7a 0x11f406380dc8027 0x3c423c858107ca 0xc6c03481fe803b)) (q (w 0xb4c17584bb01be 0xa2c2cb847d020e 0x58c00c823b00ae 0x4f40e4843b0ad2) (w 0x740fb84a7027e 0x151c2b880f100c6 0x7c419a85550a2e 0xdca00cc2670136))))) (q (q (q (q (w 0x4a00ec1090432 0xc3400a857f0032 0x46427485550102 0xd52009c01d0a7a) (w 0xf8c0e480010312 0x128c24384a7027e 0xa2c23e847f0b02 0x14c400d825d0466)) (q (w 0x151c2b880170016 0x464274856109fe 0x14f428b819f0a4e 0x4341aa4001803a) (w 0x10a403c83df0822 0xef41df849b0946 0xa4413e847d08fe 0x15fc19a82630872))) (q (q (w 0x15e4293819f0002 0x7429e80f10026 0x151c18a811909d2 0x133c00885610a2e) (w 0x3426d8085010e 0x133a000c003001e 0x3c08c400d801e 0x15a41bd81128023)) (q (w 0x3cc0a7827d0776 0x14f4131819f0872 0x92c2bf85790976 0xc3418783330466) (w 0xd242aa808f0016 0xcbc0eb8105069a 0x204291808909b6 0x428b84ff0006)))) (q (q (q (w 0x3c00884e9001a 0xf640c684348027 0xe9c19d8307078a 0x13fc2ef84ab00ae) (w 0xe9c01b4015875e 0xf5c050820b031e 0x76c250830d0a62 0x13fc2aa8019071a)) (q (w 0x15fc13c84db075e 0x6b429e4015802a 0x2140c78015074e 0xc3426d83d7010e) (w 0xebc13c838d03b6 0x3400084ff0006 0x1554009801109d2 0x97401a4015801e))) (q (q (w 0x14f411983a70a76 0x41c084801b0976 0x1c005853101da 0x1e2aa84e909fe) (w 0x28408980b906fd 0x14c42dc820b039a 0x183c09a84a7081e 0xd3c1bd85d30bb6)) (q (w 0x11f42b485810936 0x10e413e82910776 0xa2407c8263033e 0x14f200bc3350aaa) (w 0x1c2bf80170bee 0x13a400980150af2 0xc040800d0022 0x4007851709fe)))))) (q (q (q (w 0xdba003c0c10003 0x2404f80050092 0x25c10880510102 0x136c15785790872) (w 0x2c2bf825f0112 0xc24b80a70156 0x16a40aa84b30aaa 0x1600384cf0002)) (q (w 0xc3c122805f01b1 0xeec16682cf028a 0xcd418d842b0572 0xd3c04f812b09d2) (w 0x15a41c480050262 0x11e423d8443096e 0x15fc21c81f504be 0xcbc157800b0af2))) (q (q (w 0x29c26d80970156 0x16a424b84b30112 0x1440aa80030102 0x400384cf0aaa) (w 0x2240218522800b 0x142eb810509b6 0x400384cf0aaa 0x15aa000c0030102)) (w 0x42be85570b4e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1652298 : (runProg 5 (evenMask 217) (s1652298,get4 s1652298 0) p1652298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h42 h43 h44 h51 h58 h59 h62 h112 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u44 (R u43 (R u42 Z2224 42) 43) 44)
  have u36 := (R u44 (R u43 (R u42 Z2225 42) 43) 44)
  have u60 := (R u44 (R u43 (R u42 Z2226 42) 43) 44)
  have u12 := (R u44 (R u43 (R u42 Z2227 42) 43) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1390,(R u121 Z3040 121),(R (R u1 Z18 1) u5 5)⟩,⟨Z459,Z1600,Z3616,Z459⟩,⟨(R u112 Z813 112),(R u112 Z2042 112),(R Z4013 u62 62),(R u112 Z813 112)⟩,⟨(R u85 Z1108 85),Z2679,(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z66 65),Z1436,(R (R Z3207 u122 122) u128 128),(R u65 Z66 65)⟩,⟨Z541,(R u37 (R u1 Z1672 1) 37),Z3763,Z541⟩,⟨Z896,(R u101 Z2317 101),Z4045,Z896⟩,⟨Z1201,(R u101 (R u85 Z2736 85) 101),Z1201,Z1201⟩⟩,⟨⟨Z174,Z1530,Z3327,Z174⟩,⟨Z657,Z1801,(R Z3923 u12 12),Z657⟩,⟨(R Z962 u51 51),(R Z2434 u107 107),(R Z4080 u36 36),(R Z962 u51 51)⟩,⟨Z1232,Z2837,Z1232,Z1232⟩⟩,⟨⟨(R Z298 u69 69),Z1561,Z3515,(R Z298 u69 69)⟩,⟨Z761,(R u101 Z1932 101),Z3963,Z761⟩,⟨Z1041,(R Z2588 u122 122),(R Z4145 u60 60),Z1041⟩,⟨(R Z1313 u58 58),(R u57 Z2925 57),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1422,(R (R (R Z3101 u108 108) u122 122) u128 128),(R u65 Z23 65)⟩,⟨(R u42 Z478 42),Z1606,Z3645,(R u42 Z478 42)⟩,⟨(R u112 Z822 112),(R u112 Z2048 112),Z4018,(R u112 Z822 112)⟩,⟨Z1129,Z2683,Z1129,Z1129⟩⟩,⟨⟨(R u65 Z70 65),Z1440,(R Z3234 u59 59),(R u65 Z70 65)⟩,⟨(R Z564 u107 107),(R u101 (R u65 Z1704 65) 101),Z3854,(R Z564 u107 107)⟩,⟨Z920,(R u112 Z2358 112),(R Z4053 u36 36),Z920⟩,⟨Z1215,Z2753,Z1215,Z1215⟩⟩,⟨⟨Z180,Z1541,Z3339,Z180⟩,⟨Z681,(R Z1865 u108 108),(R Z3932 u12 12),Z681⟩,⟨Z971,(R (R u112 (R Z2484 u108 108) 112) u128 128),(R Z4098 u60 60),Z971⟩,⟨(R u57 Z1248 57),Z2849,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z309,Z1573,Z3530,Z309⟩,⟨Z772,(R u101 Z1937 101),(R Z3978 u60 60),Z772⟩,⟨(R u85 Z1064 85),Z2626,(R (R Z4151 u51 51) u60 60),(R u85 Z1064 85)⟩,⟨(R Z1337 u122 122),(R u121 Z2936 121),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1428,(R u57 Z3117 57),(R u65 Z31 65)⟩,⟨Z497,(R Z1631 u28 28),Z3670,Z497⟩,⟨(R u21 (R u1 Z847 1) 21),(R u112 Z2057 112),Z4026,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1166 85),Z2687,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1475 85),(R Z3259 u128 128),(R u65 Z125 65)⟩,⟨(R Z615 u108 108),(R Z1735 u36 36),Z3881,(R Z615 u108 108)⟩,⟨Z925,Z2375,(R Z4062 u60 60),Z925⟩,⟨Z1220,Z2793,Z1220,Z1220⟩⟩,⟨⟨Z187,Z1546,Z3460,Z187⟩,⟨Z715,(R Z1870 u108 108),(R Z3939 u12 12),Z715⟩,⟨Z983,Z2537,(R Z4108 u36 36),Z983⟩,⟨(R u121 Z1271 121),Z2858,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R Z352 u69 69),Z1586,Z3568,(R Z352 u69 69)⟩,⟨Z780,(R u101 Z1941 101),Z3985,Z780⟩,⟨(R u85 Z1073 85),Z2644,(R Z4156 u60 60),(R u85 Z1073 85)⟩,⟨Z1341,(R u121 Z2941 121),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1432,(R u121 Z3138 121),(R u65 Z62 65)⟩,⟨(R u43 Z528 43),(R Z1655 u128 128),Z3716,(R u43 Z528 43)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u44 (R u43 Z2177 43) 44),Z4033,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1180,Z2692,Z1180,Z1180⟩⟩,⟨⟨Z139,Z1512,Z3273,Z139⟩,⟨Z621,Z1765,(R Z3911 u51 51),Z621⟩,⟨Z932,(R u112 Z2412 112),Z4074,Z932⟩,⟨Z1226,Z2802,Z1226,Z1226⟩⟩,⟨⟨Z287,Z1556,Z3501,Z287⟩,⟨Z723,(R u101 Z1895 101),(R Z3954 u51 51),Z723⟩,⟨(R Z1015 u28 28),(R Z2565 u58 58),(R Z4113 u36 36),(R Z1015 u28 28)⟩,⟨Z1288,(R Z2909 u128 128),Z1288,Z1288⟩⟩,⟨⟨Z405,Z1592,Z3578,Z405⟩,⟨(R u112 Z807 112),(R u101 Z1987 101),(R Z4003 u51 51),(R u112 Z807 112)⟩,⟨(R u85 Z1104 85),Z2675,(R Z4162 u60 60),(R u85 Z1104 85)⟩,⟨Z1381,(R u121 Z3027 121),Z1381,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1391,Z3087,(R u65 Z19 65)⟩,⟨Z465,Z1602,Z3619,Z465⟩,⟨Z815,Z2043,Z4015,Z815⟩,⟨(R u85 Z1109 85),Z2680,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1437,(R Z3209 u122 122),(R u65 Z67 65)⟩,⟨Z543,(R u101 (R u65 Z1692 65) 101),Z3776,Z543⟩,⟨Z897,Z2325,(R Z4047 u60 60),Z897⟩,⟨Z1202,(R u101 (R u85 Z2742 85) 101),Z1202,Z1202⟩⟩,⟨⟨Z175,Z1533,Z3328,Z175⟩,⟨(R Z669 u69 69),(R Z1817 u107 107),(R Z3924 u12 12),(R Z669 u69 69)⟩,⟨Z967,(R u112 Z2465 112),(R Z4089 u51 51),Z967⟩,⟨Z1235,Z2838,Z1235,Z1235⟩⟩,⟨⟨Z300,Z1563,Z3521,Z300⟩,⟨Z763,(R u101 Z1933 101),(R Z3969 u36 36),Z763⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2589 u122 122),Z4147,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u57 Z2927 57),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1423,(R (R Z3102 u108 108) u122 122),(R u65 Z25 65)⟩,⟨Z486,(R Z1627 u28 28),Z3651,Z486⟩,⟨(R u112 Z823 112),Z2050,Z4019,(R u112 Z823 112)⟩,⟨(R u85 Z1156 85),Z2684,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1441,(R Z3236 u59 59),(R u65 Z71 65)⟩,⟨Z597,Z1712,Z3861,Z597⟩,⟨Z922,Z2365,Z4057,Z922⟩,⟨Z1216,Z2765,Z1216,Z1216⟩⟩,⟨⟨Z181,Z1542,Z3401,Z181⟩,⟨Z687,(R Z1866 u108 108),(R (R Z3933 u12 12) u51 51),Z687⟩,⟨Z972,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z4102,Z972⟩,⟨(R u57 Z1251 57),Z2850,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z331,Z1580,Z3563,Z331⟩,⟨Z773,(R u101 Z1938 101),Z3980,Z773⟩,⟨(R u85 Z1066 85),Z2641,(R (R Z4152 u51 51) u62 62),(R u85 Z1066 85)⟩,⟨(R Z1338 u122 122),(R u121 Z2937 121),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1429,(R u57 Z3118 57),(R u65 Z32 65)⟩,⟨Z499,(R Z1632 u28 28),Z3707,Z499⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2112 u106 106) u107 107),(R Z4027 u51 51),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1168 85),Z2689,(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1500,(R Z3260 u128 128),(R u65 Z128 65)⟩,⟨(R Z616 u108 108),Z1750,Z3883,(R Z616 u108 108)⟩,⟨Z927,Z2382,Z4064,Z927⟩,⟨Z1221,Z2794,Z1221,Z1221⟩⟩,⟨⟨Z261,Z1547,Z3462,Z261⟩,⟨Z719,(R u37 (R Z1888 u5 5) 37),Z3941,Z719⟩,⟨Z985,Z2541,(R Z4110 u36 36),Z985⟩,⟨(R u121 Z1274 121),Z2861,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z400,Z1587,Z3570,Z400⟩,⟨Z785,Z1958,Z3986,Z785⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2645,(R Z4157 u60 60),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u121 Z2943 121),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1433,(R u121 Z3144 121),(R u65 Z63 65)⟩,⟨(R u43 Z531 43),(R Z1657 u128 128),Z3719,(R u43 Z531 43)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u43 (R Z2196 u41 41) 43) u59 59),(R Z4038 u36 36),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1182,Z2693,Z1182,Z1182⟩⟩,⟨⟨Z141,Z1514,Z3321,Z141⟩,⟨Z622,(R u43 Z1783 43),(R Z3915 u60 60),Z622⟩,⟨Z936,(R u112 Z2416 112),Z4075,Z936⟩,⟨Z1229,Z2806,Z1229,Z1229⟩⟩,⟨⟨Z288,Z1558,Z3508,Z288⟩,⟨Z746,(R u101 (R Z1904 u69 69) 101),(R Z3958 u60 60),Z746⟩,⟨Z1028,Z2568,(R Z4141 u51 51),Z1028⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2910 u128 128),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R Z429 u41 41),Z1595,Z3579,(R Z429 u41 41)⟩,⟨Z808,(R u101 Z1995 101),(R Z4004 u51 51),Z808⟩,⟨(R u85 Z1105 85),Z2676,Z4164,(R u85 Z1105 85)⟩,⟨Z1387,(R u121 Z3029 121),Z1387,Z1387⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1392,(R (R (R Z3099 u108 108) u122 122) u128 128),(R u65 Z21 65)⟩,⟨(R u42 Z466 42),Z1603,Z3620,(R u42 Z466 42)⟩,⟨(R u112 Z816 112),Z2044,Z4016,(R u112 Z816 112)⟩,⟨(R u85 Z1111 85),Z2681,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1438,(R (R Z3210 u122 122) u128 128),(R u65 Z68 65)⟩,⟨Z544,(R u101 (R u65 Z1698 65) 101),Z3830,Z544⟩,⟨Z898,Z2329,Z4049,Z898⟩,⟨Z1213,(R u101 (R u85 Z2745 85) 101),Z1213,Z1213⟩⟩,⟨⟨Z176,Z1536,Z3333,Z176⟩,⟨(R Z670 u69 69),Z1848,(R Z3925 u12 12),(R Z670 u69 69)⟩,⟨Z969,(R (R u112 (R Z2482 u108 108) 112) u128 128),(R Z4090 u51 51),Z969⟩,⟨(R u57 Z1239 57),Z2840,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z305,Z1569,Z3524,Z305⟩,⟨Z768,(R u101 Z1934 101),Z3973,Z768⟩,⟨(R u85 Z1060 85),(R Z2591 u122 122),(R Z4149 u51 51),(R u85 Z1060 85)⟩,⟨Z1331,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z1331,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1424,(R (R (R Z3104 u108 108) u122 122) u128 128),(R u65 Z26 65)⟩,⟨Z488,(R Z1628 u28 28),Z3665,Z488⟩,⟨(R u21 (R u1 Z836 1) 21),(R u112 Z2054 112),Z4021,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1157 85),Z2685,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1442,(R Z3237 u59 59),(R u1 Z91 1)⟩,⟨(R Z613 u108 108),(R u42 Z1729 42),Z3875,(R Z613 u108 108)⟩,⟨Z923,(R u112 Z2369 112),(R Z4058 u51 51),Z923⟩,⟨Z1217,Z2766,Z1217,Z1217⟩⟩,⟨⟨Z182,Z1544,Z3452,Z182⟩,⟨Z694,(R Z1868 u108 108),(R Z3935 u12 12),Z694⟩,⟨Z980,(R (R u112 (R Z2487 u108 108) 112) u128 128),(R Z4106 u36 36),Z980⟩,⟨(R u121 Z1265 121),Z2853,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z333,Z1582,Z3564,Z333⟩,⟨Z777,(R u101 Z1939 101),Z3982,Z777⟩,⟨(R u85 Z1068 85),Z2642,(R Z4153 u51 51),(R u85 Z1068 85)⟩,⟨(R Z1339 u122 122),(R u121 Z2938 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1430,(R u121 Z3132 121),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z510 u106 106),Z1633,Z3708,(R Z510 u106 106)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u44 (R u42 Z2132 42) 44),Z4029,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1169 85),Z2690,(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1501,(R Z3261 u128 128),(R u65 Z129 65)⟩,⟨(R Z617 u108 108),Z1754,Z3885,(R Z617 u108 108)⟩,⟨Z929,(R u43 Z2401 43),(R Z4067 u36 36),Z929⟩,⟨Z1222,Z2796,Z1222,Z1222⟩⟩,⟨⟨Z262,Z1550,Z3465,Z262⟩,⟨Z720,(R u101 Z1889 101),(R Z3949 u36 36),Z720⟩,⟨Z989,(R Z2562 u58 58),(R (R Z4111 u36 36) u60 60),Z989⟩,⟨(R u121 Z1277 121),Z2897,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z401,Z1588,Z3572,Z401⟩,⟨Z791,(R u101 Z1985 101),Z3987,Z791⟩,⟨Z1102,Z2647,(R Z4159 u62 62),Z1102⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R u121 Z2945 121) u122 122),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1434,(R (R Z3205 u122 122) u128 128),(R u65 Z64 65)⟩,⟨(R u43 Z532 43),(R Z1658 u128 128),Z3722,(R u43 Z532 43)⟩,⟨Z883,(R u101 Z2304 101),Z4042,Z883⟩,⟨Z1199,(R u37 (R u21 Z2710 21) 37),Z1199,Z1199⟩⟩,⟨⟨Z147,Z1517,Z3322,Z147⟩,⟨Z645,(R (R Z1788 u36 36) u51 51),(R Z3920 u12 12),Z645⟩,⟨Z941,(R u112 Z2417 112),(R Z4076 u60 60),Z941⟩,⟨Z1230,Z2814,Z1230,Z1230⟩⟩,⟨⟨Z291,Z1559,Z3509,Z291⟩,⟨Z747,(R u37 Z1911 37),Z3960,Z747⟩,⟨Z1039,Z2579,Z4143,Z1039⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2911 u128 128),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z1597,Z3614,(R u65 Z434 65)⟩,⟨Z809,(R u101 Z1998 101),(R Z4011 u60 60),Z809⟩,⟨(R u85 Z1106 85),Z2677,(R (R Z4165 u60 60) u62 62),(R u85 Z1106 85)⟩,⟨Z1388,(R u121 Z3036 121),Z1388,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1421,(R (R Z3100 u122 122) u128 128),(R u65 Z22 65)⟩,⟨(R u42 Z477 42),Z1604,Z3635,(R u42 Z477 42)⟩,⟨(R u112 Z821 112),(R u112 Z2045 112),Z4017,(R u112 Z821 112)⟩,⟨(R u85 Z1112 85),Z2682,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1439,Z3211,(R u65 Z69 65)⟩,⟨Z546,(R u101 (R u65 Z1703 65) 101),Z3835,Z546⟩,⟨Z899,(R u42 Z2347 42),Z4052,Z899⟩,⟨Z1214,(R u101 (R u85 Z2746 85) 101),Z1214,Z1214⟩⟩,⟨⟨Z177,Z1539,Z3337,Z177⟩,⟨Z677,Z1860,(R (R Z3928 u12 12) u36 36),Z677⟩,⟨Z970,(R u112 (R Z2483 u108 108) 112),(R Z4097 u60 60),Z970⟩,⟨(R u57 Z1245 57),Z2841,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z308,Z1572,Z3525,Z308⟩,⟨Z771,(R u101 Z1936 101),(R Z3974 u51 51),Z771⟩,⟨(R u85 Z1062 85),(R Z2592 u122 122),(R Z4150 u51 51),(R u85 Z1062 85)⟩,⟨(R Z1336 u122 122),(R u121 Z2935 121),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1426,Z3105,(R u65 Z27 65)⟩,⟨Z496,Z1630,Z3668,Z496⟩,⟨(R u21 (R u1 Z842 1) 21),(R u112 Z2055 112),(R Z4022 u36 36),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1159 85),Z2686,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z101 1),Z1446,(R Z3258 u128 128),(R u1 Z101 1)⟩,⟨(R Z614 u108 108),(R u42 Z1732 42),Z3880,(R Z614 u108 108)⟩,⟨Z924,(R u112 Z2371 112),Z4060,Z924⟩,⟨Z1219,Z2790,Z1219,Z1219⟩⟩,⟨⟨Z185,Z1545,Z3454,Z185⟩,⟨Z697,(R Z1869 u108 108),(R (R Z3937 u12 12) u60 60),Z697⟩,⟨Z982,(R u121 Z2516 121),(R (R Z4107 u36 36) u51 51),Z982⟩,⟨(R u121 Z1268 121),Z2855,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R Z349 u69 69),Z1584,Z3566,(R Z349 u69 69)⟩,⟨Z779,(R u101 Z1940 101),Z3983,Z779⟩,⟨(R u85 Z1069 85),Z2643,Z4155,(R u85 Z1069 85)⟩,⟨(R Z1340 u122 122),(R u121 Z2939 121),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1431,(R u121 Z3137 121),Z35⟩,⟨Z512,Z1634,Z3710,Z512⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R Z4031 u60 60),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1170 85),Z2691,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1511,(R Z3262 u128 128),(R u65 Z130 65)⟩,⟨Z619,(R Z1763 u106 106),Z3886,Z619⟩,⟨Z930,(R u112 Z2411 112),(R Z4072 u51 51),Z930⟩,⟨Z1223,Z2797,Z1223,Z1223⟩⟩,⟨⟨Z284,Z1553,Z3473,Z284⟩,⟨Z722,(R u101 Z1891 101),Z3953,Z722⟩,⟨(R Z1011 u28 28),(R Z2563 u58 58),(R (R Z4112 u36 36) u62 62),(R Z1011 u28 28)⟩,⟨Z1282,(R Z2906 u128 128),Z1282,Z1282⟩⟩,⟨⟨Z404,Z1591,Z3574,Z404⟩,⟨(R (R Z799 u12 12) u48 48),(R u101 Z1986 101),(R Z3994 u36 36),(R (R Z799 u12 12) u48 48)⟩,⟨(R u85 Z1103 85),Z2660,Z4161,(R u85 Z1103 85)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u121 Z3026 121),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1435,(R (R Z3206 u122 122) u128 128),(R u65 Z65 65)⟩,⟨Z539,(R u37 (R u1 Z1666 1) 37),Z3756,Z539⟩,⟨Z894,(R u101 Z2311 101),(R Z4043 u51 51),Z894⟩,⟨Z1200,(R u37 (R u21 Z2719 21) 37),Z1200,Z1200⟩⟩,⟨⟨Z153,Z1527,Z3325,Z153⟩,⟨Z648,Z1797,(R Z3922 u12 12),Z648⟩,⟨Z944,(R u112 Z2418 112),(R Z4079 u36 36),Z944⟩,⟨Z1231,Z2815,Z1231,Z1231⟩⟩,⟨⟨(R Z296 u69 69),Z1560,Z3512,(R Z296 u69 69)⟩,⟨Z749,(R u37 Z1912 37),Z3961,Z749⟩,⟨Z1040,Z2580,Z4144,Z1040⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z2923 57),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z443 65),Z1599,Z3615,(R u65 Z443 65)⟩,⟨(R u112 Z810 112),(R u101 Z1999 101),(R Z4012 u60 60),(R u112 Z810 112)⟩,⟨(R u85 Z1107 85),Z2678,(R Z4166 u60 60),(R u85 Z1107 85)⟩,⟨Z1389,(R u121 Z3038 121),Z1389,Z1389⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1652298 ok1652298)
