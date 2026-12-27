import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 4362510377) (lf 8265145767599913156766) (lf 3252619)) (node (lf 14429659287) (lf 17114325179) (lf 15638257833) (lf 3309935)) (node (lf 53328528777233) (lf 5436448781) (lf 1007733) (lf 117658213859356)) (node (lf 1925295) (lf 1108007568553853078) (lf 9372081034554964132026) (lf 125357211287616))) (node (node (lf 1384585) (lf 1548349) (lf 123709890896033) (lf 3309867)) (node (lf 87971199090824) (lf 141300197728417) (lf 1925347) (lf 3391869)) (node (lf 123705863938201) (lf 14027448519) (lf 2056371) (lf 125354929586206)) (node (lf 8707709976289488437388) (lf 68725987057755) (lf 1153060608667254972) (lf 14363033686))) (node (node (lf 113810124972175) (lf 139100906021045) (lf 1062977070778040516) (lf 3195211)) (node (lf 85837127663781805736230924) (lf 15369674949) (lf 9298226494919463764140) (lf 9663963152)) (node (lf 99517413531813) (lf 1712333) (lf 8523800663) (lf 16643981347)) (node (lf 106114751783081) (lf 139103053717661) (lf 70927023841401) (lf 139652339056726))) (node (node (lf 99516339658901) (lf 69823350956091) (lf 9076843046387410583718) (lf 3408225)) (node (lf 122606218076311) (lf 1044949476048404616) (lf 16040960209) (lf 14228324376)) (node (lf 89464347790445215167578120) (lf 117112082825364) (lf 140754200477928) (lf 105565196386356)) (node (lf 1482805) (lf 123710025195735) (lf 141304358969537) (lf 138553901154406)))) (node (node (node (lf 1613961) (lf 8120606761) (lf 9371950412022486253726) (lf 3416479)) (node (lf 2214797335) (lf 17114325151) (lf 16712016101) (lf 3391859)) (node (lf 53330676293657) (lf 15906513101) (lf 974899) (lf 10469859356)) (node (lf 3288703013) (lf 66526426882073) (lf 114852675792889672658419772) (lf 136352327729216))) (node (node (lf 11342651529) (lf 35738221977629) (lf 1153045214564941984) (lf 3227961)) (node (lf 102815008792731) (lf 9445602264933595480224) (lf 68726792429613) (lf 3506557)) (node (lf 123705863905425) (lf 16040714439) (lf 1126035161941164210) (lf 136350046027806)) (node (lf 7449600047) (lf 123709890978005) (lf 115457138711704186634747966) (lf 1736811))) (node (node (lf 113261375783055) (lf 139101174472885) (lf 1062977070777794724) (lf 3178833)) (node (lf 8117288054694580748428) (lf 56630687883271) (lf 13503516619794991923246) (lf 14228258832)) (node (lf 125906229469349) (lf 1843409) (lf 16712130775) (lf 105564391079976)) (node (lf 11879702673) (lf 1826911) (lf 70927023808577) (lf 15772418144))) (node (node (lf 117110136316053) (lf 69823216607263) (lf 66527500755045) (lf 3539297)) (node (lf 1318945) (lf 12175328519692063703106) (lf 17248919761) (lf 126454038577176)) (node (lf 128104984289445) (lf 103367511432038939215151174) (lf 17181909224) (lf 123157382692916)) (node (lf 103366241173668) (lf 140202833862871) (lf 17249050873) (lf 16912449643)))) (node (node (node (lf 1613989) (lf 8120705049) (lf 106390194929471084095537184) (lf 3408153)) (node (lf 84122774184073) (lf 96718788228421268288176160) (lf 1908905) (lf 3408249)) (node (lf 123705863954589) (lf 15906480269) (lf 811091) (lf 10603487262)) (node (lf 7315365933) (lf 104576584825608357357961242) (lf 114852675792886373586534460) (lf 14362001475))) (node (node (lf 10537279629) (lf 68723570810925) (lf 6913040483) (lf 3375425)) (node (lf 119857371906203) (lf 680003) (lf 16980484325) (lf 3408255)) (node (lf 8265006124671624773776) (lf 1712209) (lf 8389566565) (lf 12885426211)) (node (lf 12819226791) (lf 121510733455517) (lf 115457101795695841518534718) (lf 17047388286))) (node (node (lf 6493974569610265067656) (lf 103915996946589) (lf 108203214782563847118798886) (lf 3424599)) (node (lf 1302559) (lf 15503909063) (lf 16040911023) (lf 136349106503696)) (node (lf 15369412773) (lf 1728595) (lf 2089207) (lf 123156577386536)) (node (lf 11879686289) (lf 69825498701911) (lf 70926889394241) (lf 15301697636))) (node (node (lf 14295670933) (lf 140200686117051) (lf 15638257893) (lf 3457381)) (node (lf 35736342749209) (lf 1794255) (lf 17248690353) (lf 138548666662936)) (node (lf 1044931881915957384) (lf 103367511432038939215052822) (lf 8389615675) (lf 15772057652)) (node (lf 12819161239) (lf 140202833862815) (lf 17249050817) (lf 138555109113976)))) (node (node (node (lf 11342585993) (lf 12819341499) (lf 141302345490653) (lf 3375401)) (node (lf 720660063086346376) (lf 141300197744817) (lf 876643) (lf 3539321)) (node (lf 106113677910161) (lf 7449747535) (lf 2023635) (lf 10603749406)) (node (lf 12684992677) (lf 14832853147) (lf 1153060609606910172) (lf 1925187))) (node (node (lf 1171471) (lf 106115557187765) (lf 107598678076773038304280644) (lf 3522881)) (node (lf 33537319477275) (lf 1679557) (lf 16980484269) (lf 3539327)) (node (lf 1351717) (lf 15101206735) (lf 8523817079) (lf 15033172003)) (node (lf 16040452239) (lf 139103322218701) (lf 9445881521099197104318) (lf 14362173526))) (node (node (lf 7674638256168252850312) (lf 7084401006900703232156) (lf 131407143297191) (lf 3440987)) (node (lf 122606352326811) (lf 14027382921) (lf 140203773452495) (lf 92369177608216)) (node (lf 15503532199) (lf 14698586323) (lf 2039929) (lf 15771959336)) (node (lf 12953460881) (lf 69825364451415) (lf 141304359002337) (lf 139653278580836))) (node (node (lf 47830433718279) (lf 106115691307167) (lf 1908967) (lf 3457383)) (node (lf 53330676293663) (lf 1679437) (lf 1153052362329948336) (lf 92369446043676)) (node (lf 1433773) (lf 1108007568553951430) (lf 16980599003) (lf 12885450816)) (node (lf 135252682358934) (lf 140202699579599) (lf 141303956119745) (lf 135252682358934))))) (node (node (node (node (lf 1155209) (lf 4362510361) (lf 9371954918371161194654) (lf 3293443)) (node (lf 14429708439) (lf 140200551866527) (lf 16712016101) (lf 3342703)) (node (lf 53330676293661) (lf 7315497029) (lf 958547) (lf 123155772080156)) (node (lf 1925307) (lf 9076798001593970114710) (lf 2072701) (lf 126456722931776))) (node (node (lf 92919001391241) (lf 68723839311931) (lf 141302345474209) (lf 3326251)) (node (lf 17044376608787) (lf 869299194305052832) (lf 2056427) (lf 3416479)) (node (lf 123705863938193) (lf 14966989007) (lf 1859795) (lf 126454441230366)) (node (lf 1433647) (lf 53332555816989) (lf 2089087) (lf 15034122336))) (node (node (lf 113811198713999) (lf 139100906021021) (lf 1062977070778040484) (lf 3244363)) (node (lf 121506840682637) (lf 1630279) (lf 1957999) (lf 92368640737296)) (node (lf 11611218085) (lf 15101206733) (lf 7986798679) (lf 16912449571)) (node (lf 97318524493969) (lf 9298167940976811344076) (lf 70927023841377) (lf 125359358771296))) (node (node (lf 117108525703317) (lf 69823350956079) (lf 9076870068535266164902) (lf 3440993)) (node (lf 8191210140627843104918) (lf 127556637982856) (lf 16040960177) (lf 117657945423896)) (node (lf 97318121824421) (lf 990909030104334484) (lf 140754200477928) (lf 12080144436)) (node (lf 4094074931) (lf 140202833862875) (lf 17249067233) (lf 139653412798566)))) (node (node (node (lf 1351821) (lf 8120606745) (lf 1843297) (lf 3547567)) (node (lf 5972893705) (lf 140200551768223) (lf 136904835899561) (lf 3506547)) (node (lf 53330676293649) (lf 14832738501) (lf 1007715) (lf 15771861020)) (node (lf 4094042157) (lf 66526963769369) (lf 114852675792889672658288700) (lf 138551351017536))) (node (node (lf 1155085) (lf 68723839311925) (lf 9445746397716005126304) (lf 3178813)) (node (lf 120407194837147) (lf 1153027620231053472) (lf 68726792233005) (lf 3539325)) (node (lf 123708011454617) (lf 13893165199) (lf 8389599349) (lf 139648580960286)) (node (lf 11879702695) (lf 139103322218715) (lf 115457138711704186634616894) (lf 1925332))) (node (node (lf 113261375897743) (lf 106115557073053) (lf 1892455) (lf 3293521)) (node (lf 8117414157133615939732) (lf 12027664488512300269574) (lf 13503584176538449985582) (lf 117657408552976)) (node (lf 15369314469) (lf 15101206673) (lf 2040055) (lf 11274838056)) (node (lf 106114751766697) (lf 53332690034775) (lf 70927023611969) (lf 136354475212896))) (node (node (lf 12147990677) (lf 11732417495893935505438) (lf 57731273498665) (lf 3375461)) (node (lf 18144022470673) (lf 1695949) (lf 15906513073) (lf 10201423896)) (node (lf 792726454291169416) (lf 103366625961301253300994070) (lf 2056315) (lf 125356405981236)) (node (lf 103366241173652) (lf 123710025162911) (lf 141304224751841) (lf 16913358972)))) (node (node (node (lf 4765048839) (lf 8120508441) (lf 106390194929471084095471648) (lf 3522841)) (node (lf 88520954929289) (lf 106115691421873) (lf 16712016041) (lf 3424633)) (node (lf 88521357598865) (lf 1695823) (lf 111830139851395718072385586) (lf 92369580261406)) (node (lf 11879686309) (lf 14967087323) (lf 141304224653501) (lf 15033172035))) (node (node (lf 95118293082253) (lf 68723570810909) (lf 15504023779) (lf 3408193)) (node (lf 119859250954395) (lf 1613893) (lf 15906676941) (lf 3441023)) (node (lf 303139) (lf 1513254010252525584) (lf 8389566517) (lf 548899)) (node (lf 11745419407) (lf 123709890928845) (lf 9445881521099734106334) (lf 123159664394326))) (node (node (lf 7674566190327676371080) (lf 139100905971885) (lf 108203214755541699262988326) (lf 3473751)) (node (lf 86441664369572614550798358) (lf 127008023109831) (lf 17114718415) (lf 85772107743256)) (node (lf 1368103) (lf 6107619411) (lf 16577781975) (lf 125355600674856)) (node (lf 106114751733905) (lf 53332690001951) (lf 70926620958785) (lf 15772450916))) (node (node (lf 1237015) (lf 12953575599) (lf 15638257893) (lf 3359079)) (node (lf 53328528793625) (lf 1925327) (lf 1153052362330144976) (lf 139648178307096)) (node (lf 1044931881915941000) (lf 103367511432038389123694614) (lf 8523833435) (lf 136351522422836)) (node (lf 16577257623) (lf 140202699612375) (lf 141304224555201) (lf 139654620758136)))) (node (node (node (lf 1187977) (lf 12685107355) (lf 123710025212065) (lf 3162411)) (node (lf 87971199107220) (lf 141300197744801) (lf 1007723) (lf 3187075)) (node (lf 123705863954577) (lf 6375989319) (lf 2023603) (lf 14228373534)) (node (lf 15906218149) (lf 16846151899) (lf 1153060609606910140) (lf 16643981379))) (node (node (lf 17043571204103) (lf 106115557187741) (lf 107598678076773038304280612) (lf 3547567)) (node (lf 51131384569883) (lf 15369674949) (lf 15906480301) (lf 83572547584016)) (node (lf 55528357437477) (lf 123709085573265) (lf 8121147495) (lf 15301640227)) (node (lf 8781505959783715618958) (lf 123709890863261) (lf 9445881518900173848766) (lf 15772336214))) (node (node (lf 1220629) (lf 9298023808194401632412) (lf 9076870068535266394310) (lf 3490139)) (node (lf 88521357582479) (lf 15637995657) (lf 140203773452463) (lf 98966247473176)) (node (lf 15503581351) (lf 14698602707) (lf 8658034793) (lf 136350717116456)) (node (lf 1482931) (lf 52232909938719) (lf 141304359002305) (lf 15435915366))) (node (node (lf 47830836371475) (lf 140200686117039) (lf 15638257833) (lf 3178861)) (node (lf 35736342732825) (lf 5436448837) (lf 1153052362061512880) (lf 98966515908636)) (node (lf 1532077) (lf 999917328870719638) (lf 16980598971) (lf 14228652096)) (node (lf 135251876954262) (lf 122609976598687) (lf 17248821441) (lf 135251876954262))))) (node (node (node (node (lf 1220745) (lf 8120705077) (lf 9371954918371161129118) (lf 3326211)) (node (lf 117658348617879) (lf 12819226783) (lf 1908965) (lf 3482023)) (node (lf 35736342700049) (lf 7315628109) (lf 1007735) (lf 125354795368476)) (node (lf 128655344124076) (lf 66526963769431) (lf 68726792364093) (lf 12885778496))) (node (node (lf 10268844169) (lf 68723570860085) (lf 141302345375905) (lf 3391797)) (node (lf 32437673631771) (lf 1153027620231151792) (lf 1941613) (lf 3441021)) (node (lf 123708011454621) (lf 16040730831) (lf 1859763) (lf 10604077086)) (node (lf 4228243495) (lf 68725987057741) (lf 69826438225983) (lf 15302557796))) (node (node (lf 113811198828687) (lf 106115557138605) (lf 1044961022799544484) (lf 3293515)) (node (lf 121508719763613) (lf 56630687948871) (lf 69826438291535) (lf 98965710602256)) (node (lf 125905692598437) (lf 123709085556881) (lf 17114800375) (lf 17046683683)) (node (lf 11879702697) (lf 8265136760400524181660) (lf 70927023841345) (lf 126458870415456))) (node (node (lf 12147957909) (lf 69823350956063) (lf 9076870067985174806694) (lf 3490145)) (node (lf 8191210140627843104910) (lf 127557309087880) (lf 17248936145) (lf 123155503644696)) (node (lf 97318121824393) (lf 120960574849172) (lf 17181909238) (lf 14228553780)) (node (lf 3557072917) (lf 123710025195679) (lf 17249067201) (lf 16643981419)))) (node (node (node (lf 1351829) (lf 4362412057) (lf 106390194929471084095537232) (lf 3383707)) (node (lf 84628054144109948558278664) (lf 9371810785588751483038) (lf 15638241449) (lf 3252619)) (node (lf 88521357631641) (lf 15906480325) (lf 1007699) (lf 136349911810076)) (node (lf 4094009381) (lf 1794139) (lf 114852675792889672121417788) (lf 139650862661696))) (node (node (lf 24740957921293) (lf 68723839311917) (lf 1153045214564843680) (lf 3211583)) (node (lf 120409073901723) (lf 1153027620096835744) (lf 13429720636300764741676) (lf 3359103)) (node (lf 7084274890716363292816) (lf 16040845519) (lf 8121131109) (lf 11274616867)) (node (lf 12819243183) (lf 123709890977949) (lf 115457138711704186097745982) (lf 16644735096))) (node (node (lf 1187857) (lf 139101174472877) (lf 61029942616135) (lf 3359063)) (node (lf 8117414155484147122316) (lf 14430101703) (lf 17114718439) (lf 123154966773776)) (node (lf 12148121765) (lf 1712273) (lf 17114783975) (lf 14228455464)) (node (lf 11879686313) (lf 69825498701915) (lf 70926889590881) (lf 138553498501216))) (node (node (lf 14295474325) (lf 12953575611) (lf 66527500754985) (lf 3391845)) (node (lf 35736342749213) (lf 1794253) (lf 17248886993) (lf 15771828248)) (node (lf 1044931881915957412) (lf 103367511432038939215151126) (lf 8523849851) (lf 126455917625396)) (node (lf 99517749035156) (lf 140202833862863) (lf 141304224751809) (lf 17046683755)))) (node (node (node (lf 1122313) (lf 1405158271601672216) (lf 106390194929471083827036192) (lf 3522845)) (node (lf 88520954912905) (lf 106115691421857) (lf 893035) (lf 3449251)) (node (lf 106113677910169) (lf 5436465223) (lf 2056439) (lf 98966650126366)) (node (lf 12685025453) (lf 14832853203) (lf 141304224522429) (lf 15301640259))) (node (node (lf 112710479126669) (lf 68723570745373) (lf 128658297356515) (lf 3440961)) (node (lf 119859250970779) (lf 14295867589) (lf 15906676909) (lf 3473791)) (node (lf 417827) (lf 15101206735) (lf 7852564533) (lf 1736739)) (node (lf 16040452263) (lf 139103322218709) (lf 9445881521099734106302) (lf 125358687682646))) (node (node (lf 7674638247921714299016) (lf 139100905971869) (lf 131407277777063) (lf 3490135)) (node (lf 86441664369572614550765582) (lf 126458200178887) (lf 17114718383) (lf 86871619387416)) (node (lf 11745435815) (lf 5839151123) (lf 2023655) (lf 126455112319016)) (node (lf 12953460905) (lf 69825498701903) (lf 141304359002361) (lf 136354743648356))) (node (node (lf 47830433718291) (lf 12953575583) (lf 128108608659625) (lf 3408231)) (node (lf 35736342749201) (lf 1925339) (lf 1153052362330144944) (lf 86871887822876)) (node (lf 368675) (lf 135804653068487) (lf 8523833403) (lf 138550545711156)) (node (lf 104465551376534) (lf 122610245099679) (lf 17249018081) (lf 139654889193596)))) (node (node (node (lf 11342651529) (lf 16845873339) (lf 123710025113761) (lf 3195179)) (node (lf 84122707067016) (lf 106115557105825) (lf 1941739) (lf 3219847)) (node (lf 123708011454623) (lf 7449731143) (lf 2056419) (lf 117658348077086)) (node (lf 15906349229) (lf 9224371956933029675162) (lf 1153060609606779068) (lf 16912449603))) (node (node (lf 25840603766799) (lf 139101174472891) (lf 107598678058756990325784612) (lf 3227975)) (node (lf 51131384602653) (lf 1745093) (lf 139104127590605) (lf 85771570872336)) (node (lf 55528894308389) (lf 14027448465) (lf 8121147479) (lf 15435874339)) (node (lf 1450033) (lf 139103053717709) (lf 9408965512754617893054) (lf 136353804124246))) (node (node (lf 29139004497941) (lf 9298010295745849426076) (lf 9076870068535266394278) (lf 3318163)) (node (lf 122606352326807) (lf 127557309087940) (lf 9372022478413690945710) (lf 105563317338136)) (node (lf 126455515512999) (lf 120960574963908) (lf 8121032793) (lf 138549740404776)) (node (lf 12550840499) (lf 69825364418639) (lf 17249067257) (lf 15772467302))) (node (node (lf 10671562903) (lf 140200686117023) (lf 16712016103) (lf 3309933)) (node (lf 53328528777241) (lf 6241787981) (lf 1153051262549885104) (lf 105563585773596)) (node (lf 1925293) (lf 1108007568553951382) (lf 17114816731) (lf 117660629778496)) (node (lf 135252682260630) (lf 140202699579551) (lf 9482770506747171569856) (lf 135252682260630))))) (node (node (node (node (lf 1351817) (lf 3557105689) (lf 9371954918370892693662) (lf 3350935)) (node (lf 1253401) (lf 17114325167) (lf 15638241449) (lf 3359091)) (node (lf 53328528744465) (lf 14832771277) (lf 974931) (lf 126454307012636)) (node (lf 1417261) (lf 53332287348761) (lf 114852675792889672658419804) (lf 15772155968))) (node (node (lf 11342585993) (lf 68723570860061) (lf 1153045214564942032) (lf 3522869)) (node (lf 50029859676187) (lf 1153027620231151776) (lf 68726792429645) (lf 3473789)) (node (lf 106113677861009) (lf 14966972615) (lf 1728691) (lf 15771877406)) (node (lf 7449468967) (lf 68725987057693) (lf 115457138711704186634747998) (lf 15436775526))) (node (node (lf 113260302041231) (lf 106115557138589) (lf 1062975421309026468) (lf 3342667)) (node (lf 6936696433977169445004) (lf 47834057990151) (lf 69826438291503) (lf 105562780467216)) (node (lf 12148088997) (lf 14027432081) (lf 16712130791) (lf 98967321215016)) (node (lf 12953460911) (lf 9298167940976811278492) (lf 70927023808609) (lf 15033262176))) (node (node (lf 14295441557) (lf 69823216705567) (lf 1908841) (lf 3514795)) (node (lf 8191210140627843072142) (lf 127557309071496) (lf 16040730801) (lf 125354526933016)) (node (lf 128104984289447) (lf 1761367) (lf 16712122600) (lf 117659824472116)) (node (lf 93091568025196665124454420) (lf 123710025162959) (lf 141304358772929) (lf 16644923512)))) (node (node (node (lf 1613973) (lf 8120705065) (lf 106389051217826615441096736) (lf 3375385)) (node (lf 88520954929301) (lf 1581121) (lf 2040041) (lf 3375481)) (node (lf 106113677910173) (lf 15906611405) (lf 1007667) (lf 139648446742556)) (node (lf 7315234853) (lf 6376104027) (lf 114852565098911132447113276) (lf 1736771))) (node (node (lf 42333143965709) (lf 68723839311901) (lf 1153045214430625952) (lf 3309887)) (node (lf 102265185861787) (lf 581699) (lf 13429788191944845393964) (lf 3383707)) (node (lf 8264866511433774596240) (lf 16040714383) (lf 8121131061) (lf 12080021539)) (node (lf 16040468655) (lf 139103053766869) (lf 115457138711701987074490430) (lf 16913170556))) (node (node (lf 114909770817673) (lf 139101174472861) (lf 108203214782563847118798918) (lf 3408215)) (node (lf 8117414157133615890572) (lf 15503843527) (lf 16040911055) (lf 15771762704)) (node (lf 125906229502117) (lf 15101206673) (lf 17114783959) (lf 117659019165736)) (node (lf 12953460909) (lf 53332690034719) (lf 70926889590849) (lf 139653010145376))) (node (node (lf 117110136348821) (lf 106115691405471) (lf 66527500738601) (lf 3424613)) (node (lf 53328528793629) (lf 1925325) (lf 17248886961) (lf 136349643374616)) (node (lf 1044928033423917192) (lf 103367511405016791359471638) (lf 8389615707) (lf 12080472116)) (node (lf 103366241058964) (lf 123710025097375) (lf 17249050849) (lf 17047576702)))) (node (node (node (lf 10268844169) (lf 4228358203) (lf 106390194929469984315408416) (lf 3522847)) (node (lf 720660063086346376) (lf 106115691323553) (lf 909419) (lf 3506553)) (node (lf 123705863954585) (lf 6376005711) (lf 2023651) (lf 105563719991326)) (node (lf 15906250925) (lf 16846135515) (lf 139104127525053) (lf 15435874371))) (node (node (lf 13758603405) (lf 95507501207548606221221916) (lf 1876069) (lf 3506497)) (node (lf 1286173) (lf 15369609413) (lf 16980484301) (lf 3506559)) (node (lf 811043) (lf 1712335) (lf 2023543) (lf 14362001443)) (node (lf 16040583343) (lf 123709890928797) (lf 9445881521099733975230) (lf 126458199326806))) (node (node (lf 7674638256168252850316) (lf 139100905906333) (lf 128108608413863) (lf 3539287)) (node (lf 88521357615255) (lf 13356277897) (lf 16040714415) (lf 10200834072)) (node (lf 127005338443943) (lf 14430150867) (lf 2023639) (lf 11275165736)) (node (lf 11879653521) (lf 69825498701855) (lf 17249067261) (lf 138553766936676))) (node (node (lf 47830836387863) (lf 17114341567) (lf 16712016103) (lf 3424615)) (node (lf 53328528793617) (lf 128657491869900) (lf 1071986469257216176) (lf 10469269532)) (node (lf 10994736881380318609442) (lf 122609976533143) (lf 17114833147) (lf 139650057355316)) (node (lf 135252682358950) (lf 140202699612319) (lf 17249018049) (lf 135252682358950)))) (node (node (node (lf 1253513) (lf 9224227824150620029082) (lf 141302345490593) (lf 3244331)) (node (lf 87971199107208) (lf 141300197728433) (lf 1958123) (lf 3375485)) (node (lf 106113677893785) (lf 7449862223) (lf 2056403) (lf 123155906297886)) (node (lf 15906218125) (lf 1810525) (lf 1139548160517701820) (lf 17046683715))) (node (node (lf 96217938927759) (lf 103916399665309) (lf 125909316706469) (lf 3162443)) (node (lf 85837127663781805736280084) (lf 1876165) (lf 139104127590573) (lf 86871082516496)) (node (lf 55528894341157) (lf 15101206733) (lf 8523800679) (lf 1925155)) (node (lf 35737416572945) (lf 121510330736797) (lf 2105473) (lf 138552827412566))) (node (node (lf 10537345173) (lf 1564735) (lf 8781695141208057757862) (lf 3375457)) (node (lf 87421577519247) (lf 114362498449544) (lf 16040960233) (lf 10201096216)) (node (lf 1384489) (lf 120960574963860) (lf 113643749955258445950943320) (lf 139649252048936)) (node (lf 1532083) (lf 69825364418591) (lf 141304358969569) (lf 136354877866086))) (node (node (lf 118208171548823) (lf 12819325087) (lf 136904835915945) (lf 3211631)) (node (lf 35736342732817) (lf 7315529805) (lf 974965) (lf 14228357148)) (node (lf 1532079) (lf 1108003719927611542) (lf 17114816699) (lf 123158187999296)) (node (lf 1107989973884518550) (lf 140202699514015) (lf 3227907) (lf 1107989973884518550))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fde3be83850efd 0x1fe63d083850f45 0x7d60fa851b03f9 0x1ac0a6825103dd) (w 0x1fee0ed81f883fb 0x1ff6035814703dd 0x6123ffc56d0b55 0x16aa138c27104f6)) (q (w 0x10ba400c5070a1a 0x1a8c33648038bce 0xdc4283836a8cdb 0xdc61e9838706d7) (w 0xde2402c24703d5 0x1932403c54f07f2 0x1a8c35048098d5e 0x161c406c6611017))) (q (q (w 0x129c1d2880f8822 0x146c292845c9023 0x33c10d80b49027 0x147c1af421b8192) (w 0x15dc2cc48158b32 0x206635786ac902f 0x162c2d5881b8d3e 0x20762b6854107be)) (q (w 0xdee1bd85190701 0x1c41c0c2bd06c1 0xdc2410c51f103f 0x12c43b5437180ee) (w 0x45c04f48238eea 0x9bc13c8184904b 0x9e608a809e84df 0x1a3a413c431089d)))) (q (q (q (w 0x1672414c6ad0d5e 0xd7a415c5770bb6 0x4743c4482d80d2 0x15a2417c7cb0e52) (w 0x1a743204831891e 0x20d62bb859c9067 0x197a41bc2491055 0x20ee35688398d5e)) (q (w 0x183630686870a25 0x11f4343c5470acd 0x9dc26685b4907b 0xa240fa483f8aee) (w 0x210e24985689083 0x21162a8828903f1 0x1932423c48d0881 0x20e61b4864d9072))) (q (q (w 0x7e2332c6670cc9 0xb441bf48498aae 0x213628685a69097 0x166a427c2b506b9) (w 0x1f4c0c248518aee 0x1f0a429c1410292 0x1a437f485588d2 0x72c0c248578df6)) (q (w 0x216e0ea82ac90b3 0x1d1a42ec349085d 0x159a42fc74d00d2 0x218e24988618a96) (w 0x21963b980690f59 0x219e3bb80690f61 0xba4310865d0c89 0x15242b2486982ee))))) (q (q (q (q (w 0x21b6249856690d7 0x7ba437c1d50549 0x9242ce48718282 0x5dc303862290e7) (w 0x21d61ab835e8c47 0x9dc43bc55103f1 0x21ee12a859c90f3 0x61243ec5410fe5)) (q (w 0x18c3b2487f8af6 0x215e42b888180c2 0x612441c1db03d5 0x1a8c31248858326) (w 0x221e12a81ea8c4b 0x612444c15503e9 0x4ac3b0488b8502 0x1a54349488d8ed2))) (q (q (w 0x22463578672911f 0x224e28c852703f5 0x5da44ac55103f5 0x15142b246218c42) (w 0x45c1f8842c912f 0xe4c18582f69133 0x226e216842f064e 0x13f244ec1d50555)) (q (w 0x221a44fc4b9039a 0xe141b5488783b6 0x228e0ea81709143 0x93c15648a58922) (w 0x1a5435248a7823e 0x22ae22b86869153 0x1b2a456c3a70b15 0x9404f46cb837e)))) (q (q (q (w 0x22c602f80a0915f 0x1b52459c2bb0889 0x20cc33f48b581f2 0x1942419c4c905d2) (w 0x15dc2d946518d2a 0x187c34685fe916f 0x94c0c248b98002 0x14842de48bb8482)) (q (w 0x1824350858a917b 0x1a86406858a8c13 0x10ea45fc14d03d9 0x76c0f648c18a16) (w 0x15041e883689187 0x6600c8172918b 0x61225ec4bd0881 0x16aa121c24304ae))) (q (q (w 0x181c30242579076 0x9fc0cc81848c0b 0x76c3fd81ed03d6 0x231e0ef85288c0f) (w 0x61232ac6670ca9 0x9b415348c983be 0x20e641c84109197 0x13d419084bb05ed)) (q (w 0x1a8420848cd89f6 0x13ec0cb84f28d43 0x23463268410919f 0x234e27988cf0981) (w 0x184a46ac57f0309 0x17fc00046138c16 0x6ac15245ff8c02 0xc2426046018362)))))) (q (q (q (q (q (w 0x162a46bc4f509f6 0x23240fc48d98442 0x76c0f448db82b6 0x237e0ab818491bb) (w 0x5da305c60b0c4d 0x187c0bb46279172 0x190e32182e88c3f 0x61245cc2390309)) (q (w 0xe7211fc251047e 0x15f41fb88e18156 0x239600681ea91c7 0x16aa25fc4bf0885) (w 0x9d4151450f8a1e 0x23a607e841091cf 0xdaa475c2770b69 0x128c46a48ed80e6))) (q (q (w 0x23be2bb85b491ab 0x23c61b5864d0829 0x1d7a479c2c106c9 0x1d2247ac74f07a2) (w 0x3bc35048f782b2 0x23ee299823311f3 0x161a47ec35706f9 0xa042de48ff873e)) (q (w 0x6cc02449018afe 0x240e01480a08093 0x1f414488bd1089 0x22e612288b8917b) (w 0xd82482c19904b5 0x9942d5490786ae 0xc2427a490987be 0x6cc025490b89f6)))) (q (q (q (w 0x239647288dc921b 0x243e0ad81db1172 0x159a2fcc5f91061 0x244e2a58911891e) (w 0x7b448ac01106c1 0x239248cc071122f 0xfc02c491b83b6 0x146448c87ac923b)) (q (w 0x247e0ed827503ee 0x248605280a710d1 0x76c491c07103d5 0x84c1038773124b) (w 0x24a61a482de924f 0x84c10380710ee5 0x9cc0fb85190702 0x1f9c3d689271172))) (q (q (w 0x81c3b981db0f12 0x2372493c2131226 0x9cc45c8185029a 0x24ae0fb826d0fce) (w 0x24b60bc817b0519 0x19ba497c033019d 0x24ce2c489319152 0x1df449ac5f510d5)) (q (w 0x1c49449378bf2 0x24a60ed81ed0022 0x1dcc49480710f59 0x24a61098207126e) (w 0x1dcc0d888b91249 0x1eb410987e7040e 0x47404249258426 0x1e241b38087126f))))) (q (q (q (q (w 0x24ee00883649273 0xd6405944198832 0x1064042891901ca 0x6ac0d989390556) (w 0x7ac12388b90472 0x7e43d6807103da 0x1e243f38367010e 0x207c3d6441983b6)) (q (w 0x106449cc5191233 0x81c3c48773124a 0x249649489270426 0x249e12487eb1171) (w 0x8ee11d824b0309 0x2492494c5f51061 0x12242b349259226 0xc9c1f482d48913))) (q (q (w 0x7dc0da815b0b76 0x6142a885e704ee 0x8e42fc87e70fe6 0x24f610981db048a) (w 0x24f449fc5f90ee5 0x24f64928213040e 0x25061098207127d 0x7dc0d5890f02b9)) (q (w 0x15442f38277054a 0x76c2fc87e70fe6 0x24f4109815f1282 0x13142638868921f) (w 0x17e40ed892a898f 0xdbc3de492b8426 0xd84045835106ae 0x7b409c801102c2)))) (q (q (q (w 0x194c3d6821300e2 0x1cc35786850c32 0x114c3fd86730cf2 0x14fc218846b04e6) (w 0x76c0af87df02ba 0x22e0a982130bf2 0x22e40b0c9230f59 0x18660ed87e702b6)) (q (w 0x1c4329c15103d9 0x22c3ea87ad0ce7 0x17e40ed82c30c32 0x2494487892b0426) (w 0x14642fc89188117 0x81c49f82130116 0x24a43c4408b8426 0x22e109808b0c33))) (q (q (w 0x7b2487c3990165 0x1940508919800e 0x2496034877a9247 0xaaa495c5f50ad1) (w 0x9cc11d493d838e 0x232a49fc2ab055a 0x73c0e381850476 0xcfc217493f927e)) (q (w 0x19ba4a1c3b91283 0x1a1433c466f8d2a 0x251619c842c8cf3 0x251e19c83e70859) (w 0x7dc4a4c1ab02b9 0x22c600f88b09297 0x28c01d803d0c4d 0x3ac06980d5014a))))))) (q (q (q (q (q (q (w 0x130c16184648077 0x28e3428670807b 0x29604f80050135 0x7b40f582191209) (w 0x19c60d582aa8c4f 0x612342c52103d5 0xab41368273039e 0x56c0fb4905854e)) (q (w 0x162c4548692929b 0x15b42e086938abe 0x202434748a98a56 0x82440f86da929f) (w 0xaaa4a8c6e10a32 0x24de1b385fb126e 0x14a41b0843f0869 0x24dc2c086e306ae))) (q (q (w 0x1c40f6893b0752 0x114a21fc5a30dda 0x1b822c0c4310586 0x56c0d5843f887e) (w 0x76c4a887fb03ee 0x1bb445c82730472 0x1bbc10486db0492 0x25461f48084926f)) (q (w 0x7dc0da85bb07e2 0x1bcc2a885e70ff6 0x1bb445c8273126e 0x1bbc10486db03b6) (w 0x20a6414855e926f 0x253e2af894f06d9 0x254e104891b0db5 0x7da4aac0a9043d)))) (q (q (q (w 0x1ffa4abc55104ee 0x256629c85c11052 0x10f24adc0710dc1 0x24dc4a9495d8566) (w 0x1c0f749378dde 0x24dc36e4953800a 0x248a045c9290116 0xaaa49bc1db0256)) (q (w 0x12c42cd495f8bf6 0x258e032888292c3 0x22124b2c0650135 0x1a41b04885835a) (w 0x25a60ed892292cf 0x7b24b5c52503d1 0xd5c4b3496d8a4a 0x12141a484fa92df))) (q (q (w 0x1816302800092e3 0x2fc060802d1241 0xfa41bd402d81d6 0x25d60e388b892e7) (w 0x19c6139867103ed 0x2824bbc8310fcd 0x25ee0328979802e 0xab415582731171)) (q (w 0x25fe03487aa92fb 0xa324c0c5411211 0x1fec0d889838432 0x1ef42ab808103f6) (w 0x18c435786ad1302 0x15b42e282650522 0x1ca40ed87890b46 0x1354266815c8d5b))))) (q (q (q (q (w 0x1abe2a885b503ee 0x96a4c0c281043a 0x23c4c08985917e 0x1fcc2c181db02be) (w 0x484386822f0d5a 0x24dc3c480e9022e 0x2604432809c9303 0x8644c2498183c2)) (q (w 0x260404980950ff6 0x76c35687f30aa2 0x8bc08b80e90b06 0x24dc3c481210e1a) (w 0x1714132881c812b 0x2076143888a8d5b 0x76c0f0886503d5 0x5fc12d4095812a))) (q (q (w 0x25604a89689117 0x7da4c0c3b51275 0xa1c2da8985836a 0x1eb24c3c5510aee) (w 0x76c04781ed1302 0x1fec0d881fa9313 0x246404e498b83b6 0x7844c48865131b)) (q (w 0x248c04a87f103b6 0x4a44bd409583b6 0x1e2404a81bf0da2 0xb3c16f4095926e) (w 0x108417b81f702ba 0x24ec1d983a90a32 0x1dec0bf821906c2 0x6fe3c3858304b6)))) (q (q (q (w 0x6fc3c589810ef5 0x57c0f688bf0022 0x6fe0ed81eb03b6 0x25324c0c43108a1) (w 0x24c0df49898aaa 0x83c49b80650242 0x6fe0ed8923012a 0x260a4c7c5550ff5)) (q (w 0x2724c8c7fb1316 0x6fc4928993803e 0x20c404a8937041e 0x7b4211893a812b) (w 0x1943bd81bf9246 0x1940df492583b6 0x249410781db0f5a 0x2520dfc095126e))) (q (q (w 0x18e204ac1bf0bea 0x1ae414881bf8c76 0x249640e87fa8c73 0x13e249bc43108a5) (w 0x181c4c849958b2e 0x181e0ed81eb1316 0x7a2492c5511249 0x9244724997801a)) (q (w 0x10fa4cdc1db1333 0x266c0ed81f702b6 0x2454370443f84e6 0x22e421f899d8a32) (w 0x76c0f681eb0472 0x25442dd443f8dda 0xa9408e88b9036a 0x9dc2a8895712fa)))))) (q (q (q (q (q (w 0x6f421f86f30bce 0x10fe4ad81db0dda 0x7ac45c899d1315 0x256c0ed86ed03da) (w 0x15443fd443f887e 0x10fc36e495b84ee 0x22e04a808b0426 0x23542da443f8c32)) (q (w 0x26762fc86ee8c33 0x106613981f30831 0x22e420c891f0109 0x10661b3899d0fce) (w 0x1eb40388357122d 0x10643de85f903b6 0x254045843f0bf2 0x24e44c544199236))) (q (q (w 0x58248bc7e71172 0x10fc2fc891703b6 0xaaa045c08b0832 0x1bba0b0c11d04de) (w 0x25410784199252 0x19da045c08b041a 0x7c05040958d2a 0x1d9433bc067087f)) (q (w 0x22c107840b111a 0x8f40c246958412 0x14ac4ac488d849a 0x5e40bf825c922f) (w 0x22340d788ee923f 0x24e629085b4835f 0x1e2409586770f59 0x1a5404587730402)))) (q (q (q (w 0x256600483608d2b 0x267628c80670142 0x9942b686391211 0x18ec30b499f8a82) (w 0x17d441886948c2f 0x84c3b946958d2a 0x81c37749a18db6 0x26864d089a38412)) (q (w 0x1d824d2c2c306fd 0x268436d820d0bf2 0x1b724d3c08b0d2a 0x269c10082070bf2) (w 0x22e04586951342 0x242234ac53d10f9 0x135446a487d8ada 0x2112484c5bb0b6e))) (q (q (w 0x24124d3c1db00fa 0xab24bac97d12ea 0x16da4bec245039e 0x26a646a81850506) (w 0x16e62dc85150b75 0x13722ddc3df0ffd 0x127426044dd893e 0x15862a485608983)) (q (w 0x159a4d5c54b0ac5 0x18440249ad8a92 0x12be24a84ae900b 0xb2a256c4950959) (w 0x125c26542cb855e 0x132624b84c88997 0x22a243ec54110f9 0x15042dd48a98a72))))) (q (q (q (q (w 0x236e2aa88da8b77 0x2042466c17d1199 0xe9c47d48118a62 0x6be14f81ae91f7) (w 0x214fc497098d 0x186c0bb40018c06 0x5de30e8176898f 0xba2301c63f05d1)) (q (w 0x1914174461b8c82 0xba632382e88c3b 0xe4231fc65b0721 0x1a2428943918cb2) (w 0x144e34585128c83 0x18fa320c6a30c81 0x18ec30a463f8cce 0x131e34d84c68c2b))) (q (q (w 0x5da301c69b0c05 0x1a7430d41778d3a 0x18a634686288c37 0x192a31dc68d0c79) (w 0x1974000463d8cba 0x187632e861c8003 0x7d2322c5c510f9 0xa4c0d7464791b6)) (q (w 0x192e15e8364835f 0xaec1734659876a 0x19761a4865b890a 0x10ea333c7e705ed) (w 0xafc17346898cda 0x1182345c4850692 0x6742ce468d8aaa 0x1a7612d81ea8d37)))) (q (q (q (w 0xb92351c81d10ed 0x13d243ec3490922 0x1dd246dc47b099a 0x26be2af85cf040a) (w 0x76c4d8c14703d9 0x173c2e487f49367 0x8ac11786fa936b 0x14b4297876a936f)) (q (w 0x7dc14088849373 0x11ec409817102de 0x26ee0ac8551099a 0x13344dec15908b9) (w 0x270613d82aa937f 0xaaa0d7c88d035e 0x6bc15349c384e6 0x265e0ee8996835f))) (q (q (w 0x27160f7800b019d 0x16842ce819710fd 0x271e2bb85b690ff 0x27262ce852111c9) (w 0x265e0ee899703d5 0x7e24e5c1dd12a9 0x155c0ed808304ea 0x271a4e7c729139b)) (q (w 0x9dc39549d18a9e 0x15ec2ce49d384ea 0x275e037835e93ab 0x213a403c2cd100d) (w 0x1fbc17b49d9877a 0x27762ed89c693b7 0x16aa4efc27d0551 0x10ec39d49e184ce)))))))) (q (q (q (q (q (q (q (w 0x1fa24f1c133026e 0x279624a849b0b12 0x162a11bc62b046d 0xb9a2b8c2270ae2) (w 0xe4c1e3462b857a 0x27a62ed885093cf 0x1254301867b095d 0x19ee2f289de895f)) (q (w 0x180e19986030c91 0x19262a982d106f1 0x271a4efc5d7116d 0x126421d49eb8512) (w 0xa9412289088933 0x113a4f6c5e504ee 0x220a18fc31b063e 0x133427d49ef8492))) (q (q (w 0x27ce218843893e3 0x1e5a4fac24911b9 0x1e743bc879f107e 0x27de13b82a4907f) (w 0x27e624d84970b4d 0x27ee2eb85f10f19 0x27ec3c585e50fe9 0x27f6168845a93f7)) (q (w 0xb824ffc35706c5 0x14ec49b42e1869a 0x105418c85a6926f 0x125424c4a0187aa) (w 0x12a40c585888933 0x275e1ab89d68317 0x62e25488c10315 0x2602460c4cd0b79)))) (q (q (q (w 0x155c3fd4a038a76 0x281e3c382f6940b 0x28262e985cd0f15 0xc2e1b0830b078d) (w 0x2142505c4d3116d 0x15a506c2530972 0x20d2507c041067a 0x73c15448358bae)) (q (w 0x179413e810f1212 0x187433e84ac8553 0x19f634184c8895b 0x1a0e268815b08b9) (w 0x2422508c5d71419 0x154413b89ed039e 0x1eec17b49ed8bca 0x285613982a49427))) (q (q (w 0x175c506881d0b6d 0x14142d64a178aee 0x20c39445ad8b5e 0x179413889088b5f) (w 0x71c13886189433 0x220a30cc5e5039e 0x10e250dc24700de 0x129c17d85871262)) (q (w 0xd5c32442fb8a62 0x24c612f82a48c93 0x199a50ec2d105c9 0x265a50fc3370682) (w 0x15ec2cd4a21843a 0x289625c859a9447 0x1a82513c1851176 0xf5c2e18a298ada))))) (q (q (q (q (w 0x26464c8891a9457 0x190a516c28b1211 0x1042321c3d5079a 0x71c0c24a2f873e) (w 0x16cc3f74a31839e 0x9c2519c49f0946 0x28c41524a0d941a 0x1a842b585b4946b)) (q (w 0x28e61ab881e946f 0xde215cc2b905cd 0x10d251dc2cd07f6 0x2416e44358942) (w 0x20642d44a3d85ca 0x104441d85a6947f 0xe7c19884129077 0x15b42d34a4185be))) (q (q (w 0x234e26988d29487 0x16d2522c035019d 0xef440b4a4789aa 0xfc02b4a49896e) (w 0xa144a64a4b8392 0x1bc11f81ea929b 0x13541e48a36949b 0x88412288b91432)) (q (w 0x265c51a4a37854a 0x28d628d88e4932f 0xb2a18fc31f0829 0xc5422740138026) (w 0xc5618f82cb8632 0xe02c800300ad 0x26fa02cc15503ed 0x1434349431f88f6)))) (q (q (q (w 0x223c2af45078a0e 0x116c455845c8d27 0x26fe11585889157 0xd741d983a905ed) (w 0x29463328696949f 0x294e24785f70ad1 0x15924a2c3ef1289 0x177c44b4a558bd6)) (q (w 0x295e19382d48bbf 0x7c05080670e99 0x296e2a888ee94b3 0x1d3252ec9290eb5) (w 0x130427c842306ca 0x265421344238b06 0xca4211875d0bde 0x11e416a82eb064e))) (q (q (w 0x6f41a482e705be 0x23c32c874c8847 0x240422c82de932b 0x5fc0ae8425083e) (w 0x116420e8a3c883f 0x107c2da85b708aa 0x1d7c2a881f702ba 0x173c0bf821d133e)) (q (w 0x26543ae862704b6 0x1d3c00882210846 0x7b445f81eb0ca6 0x1d6c04780810126) (w 0x48409587491252 0x76c07481170e26 0x10762f78598843b 0x1d1c10e885f1325)))))) (q (q (q (q (q (w 0x1d24494875b040a 0x295210eca590256 0x12c42cc441f8a96 0x9dc2a881ae8847) (w 0x223451889c2835f 0x26a212c905047a 0x133430c44558102 0x12cc27e44598a9a)) (q (w 0x217e00388b28c33 0x104a480c5e1112d 0x19341b64413901a 0x2041be480d8822) (w 0x1d7414a859c920b 0x1cc1cf83a703f2 0x1954332836d0822 0x28943ae499581d2))) (q (q (w 0x9dc0c2875f0b76 0x97c14a81b104da 0x14643ac81f91126 0x192a0d8c5270a3e) (w 0x23c4068a25873e 0x6c252cc0e900e6 0x7e414d89950d6e 0x146408f86f914b2)) (q (w 0x14f41a885270a3e 0xd5c3a783d3070a 0x1aba0d8c1150e26 0x16fc2e3875f04ee) (w 0x6c628f85270362 0x223415284e313d1 0x9dc4cac8ef09aa 0xe06033838094b3)))) (q (q (q (w 0x297e1eb856d11f5 0xe02530c06706c1 0x182435841b18362 0xe9c11987ff0ada) (w 0x8140d887488c13 0x1d4433b89130eb6 0x143435041b1843a 0x6be2ed81ae8cef)) (q (w 0x1092531c5db11dd 0x17c4bc4a658be2 0x3bc07b86f90d86 0x1b0e074807d0e26) (w 0x15924bcc5ed0ac9 0x224c1bf4a678bd2 0x6c43a64a698102 0x1d741248a348363))) (q (q (w 0x1594480875f0b86 0x28344cb4a6b8b7e 0x17343af875d0492 0x16fc535875b0b8e) (w 0x9c41534a6b8eb2 0x14142af4a6d92fa 0x198c405888f0b0e 0x440f64a6f8cc2)) (q (w 0x146428d896714e3 0x1d1c3a6806914e7 0xe7c4064a758362 0xd9453bc38506a2) (w 0x443a788f512ce 0x1d7c03980810a72 0x76c4c3898b03da 0x1d2437c81030ba6))))) (q (q (q (q (w 0x1d6412482551176 0x1d6c034821d0ea2 0x1d1c3a68a750aca 0x444b349878362) (w 0x29e60f581ef0a4e 0x1d1c3a68069130e 0x1a453c49878362 0x6c43a3874d14f3)) (q (w 0xd942938a7094f7 0x29ec2ca8a71905a 0x1d1c3a68069130e 0x11dc0ae49878362) (w 0x96c313817f03ee 0x10fc0088365018a 0x22fc0f681eb0ace 0x29da12dc06903b6))) (q (q (w 0xf4c4b383650a7a 0x20438980110e9e 0x24944d380730d86 0x22fc12d875b0bfa) (w 0x1d443ac81db03da 0x1d1c3a68069043a 0x96e2df89870362 0x149c0f582a11245)) (q (w 0xa840f7443f80d2 0x259c00480110142 0x1d34034825b087e 0x203212dc1b10e8e) (w 0x96a21fc6a10a1a 0x1d1c3a6806914e6 0x269c389425b8362 0x1d1c10e875107a6)))) (q (q (q (w 0xe7c53846c38362 0x6c43a3874d00d2 0x1d1c40f874c94e3 0x1b0c47a4a738362) (w 0x2740748073101a 0x14f41c280071246 0xd441ab81ed0e9e 0x17345388a730a4e)) (q (w 0x96c53a85650eb6 0x1d3403489870eba 0x8743a881b10e8e 0x157c528840c8363) (w 0x158a12dc53d07a6 0x1a3c2af46c388ee 0x17742418562930f 0x29c621984408907))) (q (q (w 0x29ce01f81ab00a1 0x1d6a53ac5410ffd 0x1b641088a779226 0x6dc4c24a7b8362) (w 0x29f61ab837e930b 0x158a53fc0710e99 0x225c3ad4a81891e 0x6c436c87470416)) (q (w 0x1d2453585bf112f 0x1540974a6b94f6 0x82c50d87469507 0x1592542c1b10db2) (w 0x24043ad45e18bc2 0xe9c3a686f9150a 0x2442543ca7b0e92 0x2a143a64a898a8a))))))) (q (q (q (q (q (q (w 0x29ec3a48a890eb6 0x9dc3ac89969517 0x1d6a4cbca7b0e92 0x235c2a284670abe) (w 0x14140e384d5146e 0x22e4122858b04f6 0x160c3ac89970442 0x19844058531086e)) (q (w 0x10442f28663111e 0x1b6454586f901fa 0x1d245358a870362 0x1d242f2889714f6) (w 0x1514241489794f6 0x1be2241c8970ea6 0x265e1d3874d150a 0x82c3a381db0ce5))) (q (q (w 0x1d6c3a681b10db2 0x120e44b87530906 0x1d3c3ad854f0bc1 0x6c436c83870716) (w 0x9dc2a889948bc3 0x120c3ae85db0ce7 0x29ec3a487590bc2 0x178612b84108907)) (q (w 0x1b64105891b0e8d 0x4ba44bc75b0362 0x28de15184f7069a 0x14ac4cb80fd0d41) (w 0x91c3ae86f90ada 0x1d1c44b82210492 0x1d6c105838b0b8e 0x29ec3a481b10db2)))) (q (q (q (w 0x1d22241c4830ebe 0x120e2418a7b14a6 0x1d6a44bc35706b9 0x1b643a482111512) (w 0x261446a49978362 0x29ae40e85b90b6e 0x1c4c0418a7f0c0d 0x265c3af88f507ae)) (q (w 0x8443a3875b0a96 0x1b643ac87490406 0x17dc4cbc4830362 0x29ee24188f510d6) (w 0x29ee53d8901132d 0x20c0fc852706f9 0xf5c4e6871294ff 0x27b447ac75f11ea))) (q (q (w 0x29ec3ad820b0e8e 0x1b6424183c9132e 0x4744a844838362 0x256c2a8867114d6) (w 0x91424187510bce 0x1d6445c81b103b6 0x11a44b887528ce3 0x7dc0ad81ab0eaa)) (q (w 0x1d562418751130a 0x1d544a8c519103d 0x1d7411088a90e9a 0x22e413981db0492) (w 0x19c6338875f0eb2 0x7b23aac2bb06b9 0x1d3449dc0711276 0x17ec0ed8671073e))))) (q (q (q (q (w 0x1d32338c4830ea2 0x19c41c4874f1472 0x246c53b81b10db2 0x25c61a484fc8ce3) (w 0x1d6a05dc0bb01a5 0x19c43a3820b0bf2 0x120c3a881b10db2 0x1d241088a5c81a7)) (q (w 0x1b64241875101a6 0x38406440d38362 0xd4c40640c981ba 0x6c61d083cb01c3) (w 0xd7a241c3490859 0x16e2338c35d001e 0x3bc406474989aa 0xd24213499787a6))) (q (q (w 0x192e036864a94bb 0x116a53bc34f0855 0x13342d94a7b859e 0xdc10d4a858a9a) (w 0x86e033878e806f 0x2a1e26983ed0b71 0x2c608f81150161 0x212a545c0290139)) (q (w 0xaec1b0484b8aa6 0x134c1ff85b8951b 0xdf4193837e951f 0x44c01180969523) (w 0xc2e185835e8227 0x144a549c4c3089d 0x46c21645138caa 0x2a5e045874a952b)))) (q (q (q (w 0x7aa54cc2bb0881 0x259c1b285270b2a 0xd5c4ec496780d2 0xe7c07484109537) (w 0x2a7e0798410953b 0x13f2550c0690f1d 0x1a44794aa383aa 0x288e2588a22954b)) (q (w 0x16e2553c5f310e5 0x118a554c323064a 0x2a52555c55305a2 0x123c4d64a9587e2) (w 0x2abe2f48830955b 0x13d2558c33709f5 0xaec5384ab3864a 0x121415d82dc94e3))) (q (q (w 0xb9255ac2cd066e 0xf4c2084ab7859e 0x2aee55484f89573 0x21d2403c357100d) (w 0xaec44b4abd80d2 0x2afe1a082e6912f 0x272560c35b06f9 0x2b0e040801f0436)) (q (w 0x1e72562c5230881 0x17343bc879f14b2 0x1e642df85d30b8e 0x1494003844494b3) (w 0xd241734ac783f2 0x52455081ec9593 0x1d8c0ed820f0e96 0x2b1c13c4aa1840a)))))) (q (q (q (q (q (w 0x1c644e9855100fa 0x1e441e883d30f3e 0x148c42f42799586 0x246048836110bf) (w 0xe7c0748a591071 0xd841b2809b0a32 0xe1429e82b1055e 0x2440338ac30f22)) (q (w 0x1e4c550877904f2 0x15443cf40918f1e 0xb9a4e9c5c714b2 0x296607484150662) (w 0x2964563c0670141 0x197c3c7809113a6 0x1de413c83691012 0xabc3c983851542))) (q (q (w 0x2b0c3c8853d0562 0x87213cc68b0123 0x9e4048808b0052 0x8760ac816e8123) (w 0x121404888610f35 0x12c42eb85988123 0x69c26542798aee 0x17562ea8564834f)) (q (w 0x1e7c38c84cd1179 0x15541e483d107a6 0x174c2e3883e8d17 0x1e5c2aa85bf0b9a) (w 0x8140a38762907f 0xa4452816f0ef2 0x119c237874b02b2 0x2024347883f0abe)))) (q (q (q (w 0xabc3cb868b06d2 0xe14296853d0562 0x54c42087188d17 0x24dc3cf83d300e6) (w 0x2244462836906de 0x14f415882af1012 0x1e7a158c469070a 0x171c3ce87790ce6)) (q (w 0x157c2df85cd0ba6 0x1a2c23482b10d1e 0x1e6429e852d070a 0xdbe2f485628563) (w 0x1e5415889130f35 0xd5c53040918122 0x7d2048c0910f22 0x2443c742b184ee))) (q (q (w 0x24449487928123 0x1a2e01482e68ac7 0x2443c98029152d 0x86e10d80a08e97) (w 0x86c09582050ef1 0x1e6c04887930e96 0x5640fd421b8ac6 0x1d2e03481ec8ac7)) (q (w 0x1d8c0ed878f028e 0x2443c98a970436 0x24415e878e8123 0x86e033809c8123) (w 0x23f23bcc0671515 0x17dc2b2478f8aae 0x1e5603489ee8f27 0x12221b7c47706dd))))) (q (q (q (q (w 0xfb450547978a96 0x1204010816e8f3b 0x210600d82de907f 0x178c175833911a5) (w 0x234e3d582f6917b 0x8fc4e5c2831395 0x7440e4818511aa 0x5240ee81e893a7)) (q (w 0x21660e088589417 0x55e0ab81c502e1 0xb5252cc55503ed 0x116a54bc2dd0652) (w 0x15544634aa18a9a 0x42c07c86be9587 0x22d608488b49597 0x296a566c6ed05ed))) (q (q (w 0x8640c24a5b903a 0x2b3e2ce8599033a 0x2b462e983850821 0x1240fa807d008d) (w 0x34002816a808f 0x15b411988ac8093 0x2b4e03288be915b 0x2b5628e824f0b35)) (q (w 0x2b5e1d3822f0d41 0x194e0ed80650ca5 0x1cd202cc27300b1 0xe7c4544ad9903e) (w 0x1c44d84adb86c6 0x2b762f285b49363 0x1cb256fc20f0e61 0x1944d94ae18922)))) (q (q (q (w 0x76c4d8873495c7 0x2b9e0d6816c95cb 0x7b428c89150e69 0x84c396491583b6) (w 0x2ba6489874115ca 0xdb256fc27315bd 0xf244a74aeb8792 0x14f42da85bd0b7e)) (q (w 0x15b4289836c95db 0x1d0c576874507be 0xd44107873113de 0x4d456f8ad90a3e) (w 0x1cc0ed8985026e 0x11bc296807d0e22 0x2b9439686530e76 0x1b5c04087370a7a))) (q (q (w 0x244c3a089151316 0x4ac090869c8a27 0x1ce439a89690cb2 0x20439b8513070a) (w 0x244c3a081db0dae 0x24544c5817f02f2 0x19436b451395d2 0x1cb448987410426)) (q (w 0x258a289c51315ca 0x83c36b87311172 0x244c3a0873f0426 0x144e2898ae50e5a) (w 0x1d0232cc84d06d9 0x149c0f645698ad2 0x213608a82a68d3b 0x23ba48ac3571519))))))))) (q (q (q (q (q (q (q (q (w 0x27f24b1c4cd0a9a 0x5040b649fd8866 0x2b7e436872c95b3 0x2b962b683d10b4d) (w 0x2ba62f284cd11ad 0x25f445c82711279 0x8cc37b493d94da 0x4d402d806303ce)) (q (w 0x144c39785330266 0x1cf4343874094db 0x1a1e233846b08de 0x1bdc577c11f1161) (w 0x1cbc11582330e62 0x156c2b44af18a26 0x1ce22b4c4670b7e 0x12442e682e70842))) (q (q (w 0x210c21e87410566 0xe7c2c585bf0ad2 0x4dc014890306be 0x2a3439d880b0cda) (w 0x144c397853314da 0x2572210c6250266 0x108439683610d0e 0x4cc546873b15e2)) (q (w 0x144c3978533026e 0x1cd43128a6d0cda 0x15a613b889c8843 0x170439c87450256) (w 0x1082343c5bf0b9a 0x1cbc299864106a2 0x4d609a81370a26 0x1cbc489820b0e81)))) (q (q (q (w 0x4d609a86d70a26 0x1cba210c0f31571 0x2ac2320c513040a 0x804397495d89a6) (w 0x1d12558cadf0a26 0x2ac4398856d1202 0x2ac62b687450a8a 0x7456fc14302e5)) (q (w 0x77c0aa8859030a 0x9dc39f887703ea 0x257416a82e290ef 0x56400885e515e3) (w 0x741b3817102e6 0x82c39686d703aa 0x1d14289872f0412 0x1d0432087310ada))) (q (q (w 0x2b82320c1351562 0x1d04289872f0412 0x4d632081351562 0x9d43a285bb0e21) (w 0x1bda320c25f04ee 0x47c39c871114be 0x144c397812b022a 0x82c45886d69563)) (q (w 0x1b02570c5130e5e 0x40403e8a6d0226 0x1aac35087110c16 0x1bdc45683a714be) (w 0x88439c83d115c2 0x2ac415582a30bf6 0x15742ad85330ada 0x1cb40ea820b0dae))))) (q (q (q (q (w 0x1cbc10287310412 0x26ec57841138a26 0x21dc1558093057a 0x190408987450bca) (w 0x1cb439886d703aa 0x8242ad82050416 0x144c397873f08ce 0x4d4358873506ce)) (q (w 0x1ce4095895e8227 0x1a1c320855f070a 0x1cb439886d703aa 0x14cc10482050416) (w 0x1ac434885130e5e 0x1d02089c113026a 0x2162089c1131226 0x1cfc453811f1196))) (q (q (w 0x8143968731049e 0x4d6289872f0412 0x24722adc4d51119 0x19cc3a241c38386) (w 0x1cfc2e987310b8e 0x1cfc09584248abb 0x182e19082d4884b 0x1234320c2e305ce)) (q (w 0x112c339c0290576 0x824396873506ce 0x244c3a0820b0dae 0x22ca343c5130e5e) (w 0x11d4360c4330296 0x11d4343873c88eb 0x1d04104872d0e6a 0x1a1e289872f1226)))) (q (q (q (w 0x1962212c5f30849 0x1cc29288a1007a 0x15541c281f503ee 0x740b8485987a2) (w 0x21de0ea847b02b2 0x104418183a3095d 0x19944f1843d062a 0x1a3c34b866d1122)) (q (w 0x1cf4234855f0d22 0x1c4439d83d310ee 0x3a408a86f70d0e 0x17c453281350aba) (w 0x1b5c2128739070a 0x814105872d0e62 0x244c3a0852f0412 0x4cc39f81130e86))) (q (q (w 0x1cbc3998175026e 0x177436141138a26 0x1d142a1873d0a6e 0x44c29e87410a82) (w 0x13f419284dc8227 0xd0c27e413389ea 0x1de43964135896e 0x44c39b80810412)) (q (w 0x244c3a0820b0dae 0x44e39a85130e5e 0x1b7a09bc0811521 0x175c4b140918122) (w 0xc0e2a285d482eb 0x280a18ac469126d 0x151c455442588d2 0xc7e2a6831e8a27)))))) (q (q (q (q (q (w 0x55a2a2c5551299 0x155c534415788f6 0x17562e18a5e8abb 0x22b2343c2f31179) (w 0x170c57246c38a66 0x1b7e2a88a168daf 0x29ba17dc2fd05f5 0x140c28346f78a56)) (q (w 0x1c462e2899e8a0f 0x2832396c5e51279 0x6240c5472f8bca 0x62e2e186088313) (w 0x1962304c55114d5 0x153446046598a82 0x1cce2ed89948e63 0x101a39ac53d10b1))) (q (q (w 0x118a201c40305e2 0x34a203c45f0a2e 0x170c361445f841e 0x1b0e2a086d688c7) (w 0x62a0c4c5310311 0x152c4c8418b8a66 0x1cd62e387348daf 0x10f239bc14113e9)) (q (w 0x1ce6218813d0a6a 0x1bc12a868510f5 0x176445b473b8782 0x1cfe2f18a768e7b) (w 0x1d0625c81d109f9 0x27aa217c34b085d 0x150c3ef47438aa2 0x1e5437347458a7a)))) (q (q (q (w 0x94c2d048598426 0x1d41b648778972 0x21ee237875e80eb 0x22ae2af8a51082d) (w 0x207a456c12b0141 0x1f0245ec9b10a4e 0x1caa460c3d707a6 0x2306460871d07a2)) (q (w 0x253a326c64d06d5 0x40437a48cb870a 0x3dc35e491d8d7e 0x10aa48ec91d01de) (w 0x255a215c3430776 0xaf4420493782b2 0x15cc1ec85a69083 0x1dc1ef8658927b))) (q (q (w 0x1dc1ed836c929b 0xd1419d82f687b7 0x105417e8410929f 0xee089803a85fb) (w 0xb2490c1131241 0x44c14f402d8226 0x18160898604853f 0x22ffc1130bfd)) (q (w 0x44c31040018226 0x188e08986228c43 0x131a30fc1130c3d 0x44c0bb44c78226) (w 0x44e089886882ef 0x13f2434c3930801 0x1424287495f8662 0x143e00882e68a13))))) (q (q (q (q (w 0x19c24b1c49102e6 0x287c4c8c3af06b2 0x258e3d6802912c6 0x6f43ff86ef0fe2) (w 0x26562e583d704ca 0x1894319829110c6 0x189613285cb01f2 0x804319c86301a5)) (q (w 0x124e24980d2933f 0x34a4f1c5e91085 0x280e10089eb8922 0x1bbc0de802902e5) (w 0x27c02f8130941b 0x1ef40408a17813a 0x1eb415e82e294bf 0x285c03983730586))) (q (q (w 0x3440148a5f0816 0x13437783d70816 0x8c0eb8172809b 0x18c4404804d0da2) (w 0x1bbc5018a0d0522 0x18940f38139133e 0x814101820101a6 0x142440080f9051e)) (q (w 0x172c1eb85ab0a02 0x29041b2404d84ca 0xdcc3d682c3057a 0x27403980810f7a) (w 0x16c31b86650052 0xa440de896280b7 0x81437787f100b6 0x1ffc40080f90ca2)))) (q (q (q (w 0x9941eb8203009a 0x8144ca404d8b96 0x80c02686350522 0x13613285cb01f2) (w 0x101202dc20101a5 0xd7c19381398726 0x79e2ab835706fa 0x16a284c47313f9)) (q (w 0x79a026c99f009a 0x564040855d00ce 0x1ef43ef87ad0dde 0x168c101805b10da) (w 0x150429b840b01a2 0x13602685390a7e 0x79e01483210a1d 0x79c287c01105c5))) (q (q (w 0x3404e41e78052 0x79c28782d50102 0xa40b9817102b2 0x16c14881bd0dde) (w 0x6fc1018205133e 0x3e4132804d0d72 0x13602d84910b96 0x79e0cd819309ed)) (q (w 0xba2287c7c905ed 0xcb4566455d8c0a 0xc3c50c8a630726 0x1cbc12489e9106e) (w 0x92451a8a110dda 0x198c28186928c4b 0x33406c80ce8c63 0x3662ad8a62819b))))))) (q (q (q (q (q (q (w 0x5c22adc30705bd 0x14842cc46358042 0x19464d080d28c6f 0x1a4e29c853b0fc5) (w 0x7e2436c8df080d 0x258e29385190102 0x23223c7c0810f1d 0x23260fa86a302aa)) (q (w 0x158a4cac81d0b79 0x19c1b245638aaa 0xb7a4d0c2bd133f 0xaf41b289fd800a) (w 0x283603883629407 0x11bc50bc1d50eb1 0x127c1a484f29483 0x11cc54c44f3893a))) (q (q (w 0x29d252fc4a1093a 0x9dc13a87ef1182 0x1a3c40c836704be 0x14bc29e83850abe) (w 0x1274251859a94c7 0x29ae52f87d294d3 0x1d624dec5551379 0x29e43d54a6d8116)) (q (w 0x82450b42938526 0xa4e1498771142f 0x25da537c2090eb1 0x1eaa149c2990526) (w 0x29e60508a7780ce 0x2b34558c2130eb1 0xbbc17982f50526 0x127454c429383aa)))) (q (q (q (w 0xa4c4bb4a998942 0x152424442938532 0x2b861da881692ef 0x76c572c15d03ed) (w 0x146440f87aa95e3 0x112c149818115e2 0x29be537877095e7 0x19c4564af395e6)) (q (w 0x294c3f34af5803e 0x7453c4af395e6 0xd5c2ab852895ef 0x2be60ed84a10946) (w 0x144a579c1d515e5 0x128424f847d88fa 0x16d257dcaf30fba 0x5645584afd8a9a))) (q (q (w 0x2bec3f3855508ba 0x2bcc3ee849f0942 0xbbc17982f5159a 0x15b42e0858695ff) (w 0x2bcc23c87dc9603 0x23b257fcaff1607 0x1eaa476c1ff0586 0x29042af4a5f94be)) (q (w 0x7545364a418a5a 0x2bf43f785c70f92 0xa4c24f84a30b7e 0x1f4a536caf30fba) (w 0x2bcc3ee8a4114be 0x1f9a52fc53d14da 0x127c52f847d88fa 0x297e57987dd0942))))) (q (q (q (q (w 0x127c52085090fa5 0xbcc17a8a130aa6 0x1f9c57987dd05de 0x1fba284ca5f15f6) (w 0x1f9c284853915ba 0xa4c24f84a315f6 0xbd452f8a130aa6 0x2bcc3ee82ef05e6)) (q (w 0x128424f847d14da 0x29a223ecaf30fba 0x14263f58181124e 0x154e22180110881) (w 0x1f742898a170fcd 0x2c0c24f84a115e6 0xf7c2de87ee924f 0x116c161836b0792))) (q (q (w 0x1f43dd87271606 0x15543fd80730102 0xa4c250849f0946 0x202457f8af30fba) (w 0x249c3b8847d0d1e 0x11f604580d28527 0x13ca393c2db14f1 0x2bfc09587270bf6)) (q (w 0xe1441e87e689e7 0x2bcc3ee84f30f92 0x1f7416882930f76 0x15543ee429395e6) (w 0x11e422d44f395e6 0x1f74250849f09e6 0x167a149c29315e6 0x1fac28485f3078a)))) (q (q (q (w 0x127417a82ef0946 0x128424f851285df 0x13ce22f87e6878b 0x11e41498787078a) (w 0x1f4c4298442878b 0x128424e81830302 0x128424f89bc8a13 0xf161e284790a27)) (q (w 0x20922cfc3570ce1 0x14b4284472780fa 0x2096102855f0ee2 0x1bb2429c07d03e9) (w 0x76c0fb49278422 0x6340c8843a937b 0x1e1c0148926831b 0x51c0b74a178526))) (q (q (w 0x8143b84a17942e 0xa4c3c38a171483 0x297e54c87d2942f 0x6a40894a6988d2) (w 0x29e643087e694db 0x21843f3845f142e 0x1eaa50bc2930f0e 0x1e1a52fc52d14be)) (q (w 0x1d2c3d54a9988be 0x5a43b886ed03b6 0x285a0b4c2050422 0x5a422f4add891e) (w 0x1e1c56e87e7142e 0xa4c54c41698526 0x1e1c51c8a40942f 0xb5443e4a998526)))))) (q (q (q (q (q (w 0xbcc3dd83850f92 0x5a450b8165078a 0x2b7454c87aa95bb 0x5960b2815c9533) (w 0x1e1c22f81671049 0x1f7429d81690526 0x110a412ca99078a 0x128424e816702c6)) (q (w 0x2b843f5416382d2 0x128624e85bf0b9e 0x224418a82c310f9 0x1e1c25088250d1e) (w 0x6040b281530526 0x1f740b4816714d2 0x285c0b187d3078a 0x161412f82908943))) (q (q (w 0xc141e484af0b72 0x22ac20a818f071e 0xcc4278843d0872 0x127c17182e50566) (w 0x2a640b281bd0f32 0x1a640df843114be 0x1a5c33286910cda 0xb0c29d8981063a)) (q (w 0x20943478891062a 0x1f4c0b38a690ba6 0xf143ee8a1702c6 0x1b3c085816902a6) (w 0xa4c3c384a10f92 0x285c0eb87ef0302 0x12bc11182908943 0xe3c18285a5053e)))) (q (q (q (w 0x10e44558415031e 0xb941598331087a 0x6f43cc810b05c6 0x297c54c818102ca) (w 0x19b434c81bf0862 0x131434b86650d22 0x75c36783150586 0x209434788911302)) (q (w 0x14ec14987870b92 0x5a40a9816714d2 0x1f7425081630fa6 0x1f220c7ca17078a) (w 0xc54161818f10fa 0x1724412868f1122 0x58c53487d30942 0xa4c3c38a1702ce))) (q (q (w 0x6040b4816502a6 0x58e3d583c50fba 0x58c3f3848f14f2 0x5962b6858882c7) (w 0x1c2a0b3c3a1053d 0xf442064169874e 0x63e031809a8303 0x6fe08b807f0149)) (q (w 0x127c251855111d5 0x124455842238bca 0x127424f84f50523 0x1bb448987e702c6) (w 0x1c2c4eb87ba8527 0xe7c1d383d10f56 0x1b3c08388ab082a 0x14ac1c58539069a))))) (q (q (q (q (w 0xc1619889130fce 0x244c3f385131561 0x157c5288304871f 0x1f9c295838b0a72) (w 0x14243ac43059226 0x1f9c182846d08d2 0x127c0b184f71226 0x82c3b84305893a)) (q (w 0x1f9c1c787dd060a 0x16fc11187ef1226 0x17c43f585fb0f92 0x5a445442238f0e) (w 0x244c3f38221048e 0xf5426285a682d3 0xa4c1488222860b 0x249c37689130fce))) (q (q (w 0x1002111c9130fce 0x128c2da8a330512 0x154417a82f3093e 0xe9c47442918fde) (w 0x98c13086208527 0xbce13a82aa84c7 0x23ca17ac97f0445 0xb5c224438f80da)) (q (w 0x26c43d542d785b6 0xf1623e82db83b6 0x1e1c0958af708f9 0x1f9c1e28771040a) (w 0xf163e482231226 0x9243ca880505dd 0xbbe0ed82230b06 0x10e627c85f10fd5)))) (q (q (q (w 0x1fac24885f109e9 0x5a4441443d94c6 0xe1417787eb05ea 0x5a61e289130fce) (w 0x5a43c38ae308bd 0x1fbc48987e70446 0x1eac031890282d3 0xaac15185f104ba)) (q (w 0x88c0b1818302fa 0x8243ac82050f0e 0x244c3f381690ee2 0xcc4231843882fb) (w 0x3a408f84150e16 0x58c24e849f02fa 0x8143c383d10446 0x1a5c33286911016))) (q (q (w 0x5a43b8852f0abe 0x1fbc2e383850a7a 0x10f448987e7078a 0x82410287590f0e) (w 0x127424f81690ee2 0x244c3f385c702c6 0x13ca0b1c3c50fde 0x290416d87871226)) (q (w 0x179448987e70f0e 0xf141b3840b0522 0x11420b1c1630b46 0x1eaa0b4c1a50352) (w 0x29bc0b187bb15f2 0x88a0bec9130fce 0x5f41118a8b14ee 0x58c3dd82230102)))))))) (q (q (q (q (q (q (q (w 0x1f742378a6a82c7 0x244c3f387ab14d2 0x1f720bec16308ce 0x119c3d58a690a26) (w 0x1f9c0be875902c6 0xc7452141639226 0x1cfa0bec3dd06d2 0x178c2dc418387e2)) (q (w 0x1622111c289034b 0x1704521425d8952 0xaa412589088523 0xb6e4d3871e8553) (w 0x221a177c34905b9 0x189437942f580c2 0x6121e2c6db0de2 0x58c0fc826d04e6))) (q (q (w 0x10f60ed88948873 0x123e24a8b010fd1 0xa9a24ec57513c1 0x17043c5449f84ea) (w 0x85c2d544a18b92 0x15440ff44a38aea 0x13ce0b18a5a895f 0x1122284c1631039)) (q (w 0x1dda289c4b1090a 0x12ba2bac7f513de 0x148426a84cd02ba 0xa242a885b70b72) (w 0x17c43bf44af80fa 0x9dc4ee45858bde 0x1d0c38b45a58aa2 0x18962668afc8c43)))) (q (q (q (w 0x1a662a882770b6d 0x1da2367c6df0fd9 0x58c36746ed8bde 0xb6e16d86e48d9f) (w 0x1ddc3b085770d31 0x1cfe28e84408e17 0x1ddc3b085db0e15 0x10cc23884408e17)) (q (w 0x1dac3b688230e87 0x9c60b182708eb3 0x226a0c2c1630309 0x58c137477182c6) (w 0x191e0b1864684df 0x90a3c3c16311ad 0x58c11f424382c6 0x1e660b188b8847f))) (q (q (w 0x25d211dc1630475 0x58c44247ab82c6 0x5860b181608f77 0x22ea3e4c1631119) (w 0x58c4d447d382c6 0x181e0b186068fbb 0x1a8a3f3c1631249 0x58c4dd46a382c6)) (q (w 0xbde0b182f68fd7 0x1b7a3f7c16310fd 0x58c51346df82c6 0x20760b18a18900b) (w 0x1cca411c1631499 0x58c518473382c6 0x21fe0b18a4e904b 0x1cba396c1630e59))))) (q (q (q (q (w 0x58c22c472f82c6 0x22160b18a6488b3 0x24fa0d7c163035d 0x58c304488782c6) (w 0x22360b18ace8c13 0x253a44ac16313a5 0x58c574489b82c6 0x22ee0b189949173)) (q (w 0x237a436c16310d9 0x58c06c48d782c6 0x58e0b188c881b3 0x232638782471105) (w 0x1f3a46fc5fb0f55 0x1c3a16dc76905b6 0x1c3a474c6f5134e 0x131c11b48eb823e))) (q (q (w 0x131e4c288ba846f 0x24da385c70b0ee9 0x754179492583b6 0xa42488ac885e7) (w 0x24de0aa8798924f 0xa9c15681cb04e1 0x51425a8442854f 0x12d42244443890e)) (q (w 0x227249fc487028a 0x176c153824d04e2 0x1f240ea89c2854f 0xa2c3a4485b90b6) (w 0x10ea4a7c7d30e93 0x35c04249758862 0x58c0c281df043e 0x58e014887c81af)))) (q (q (q (w 0x1af243ec4d50fa5 0x1544263497f820a 0x8c05044c78aee 0x265624889708047) (w 0x20d62eb894f1069 0x253e0eb849102e1 0xa1c284823f10e1 0x7140e6818490e3)) (q (w 0xcc05481849353 0x2a612180cf0196 0x612065c14911b9 0x1b7213fc28504fe) (w 0x72c06b49bb878a 0x35e13b82a50382 0xb5419383290b65 0x23bc19684009387))) (q (q (w 0xffc50349d3938e 0x1ac36949dd87ee 0xd2424884fa93c3 0x28663e482a4942f) (w 0x158a513c26d0309 0x2a5c50b4a3183b6 0x21ca519c1d50922 0x9ba342c2490d0a)) (q (w 0x213642682ad0396 0x214a439c273144d 0x17ec443485384fe 0x121c258873e944f) (w 0x171c372473f8846 0x26a520c55f0416 0x142208bc07d022e 0x15440fb816b032a)))))) (q (q (q (q (q (w 0x22fc21c8606949b 0x64411b4a4f83b6 0x1e62528c1a9046f 0x17d4421405980b2) (w 0x7dc12f85ba8beb 0x1660ed805894b7 0x11724a7c027129d 0xd143334a5f89a2)) (q (w 0x23544e5433b8676 0x135c27c49cb830a 0x29961fb866694c7 0xdca25fc4bf0309) (w 0x25ac25f43738586 0x5cc0d587d31416 0x524014848d02de 0x18411f81ee897f))) (q (q (w 0x7740a081849417 0x210a0eec1eb03de 0x28b43ee45eb8bd6 0x12cc15b84489087) (w 0x29961ff8a64945b 0x1e1a534c2831351 0x92e11d824b09aa 0x1122535c3b905ed)) (q (w 0x29be246814b057e 0x29de19a833f0ccd 0xcca53cc5170889 0x141435043338216) (w 0x5644098a588a0b 0x7960f2843a9533 0xd240b18771124d 0x2b3e14281fe9563)))) (q (q (q (w 0xab256ec34109f9 0x257a570c11f0476 0xb142ae495f894a 0x120410e42c58592) (w 0x934137889c843b 0x1fba2aec115109a 0x2136453824f0382 0xa9205dc0bd0175)) (q (w 0x2f60ea84b910e6 0x35e42d857701ad 0x271a44ec2430b39 0x229e2bb85b5065a) (w 0x2b92103c20701a5 0x101a300c1f70c02 0x12e41384ae9899e 0x70e01381c295e7))) (q (q (w 0x199a57bc4cf09f5 0x2bcc27a4af98726 0x2bee22c84cd02ea 0xafe15f81510889) (w 0x154a57fc20901a5 0x12c44b085538a3a 0x21ee43d87d89607 0x1b9a582c4db08b9)) (q (w 0x11bc3a34b0788de 0x15443994b098ed6 0xbc0164b0b84ee 0x11e457d402d8182) (w 0x2bee2428b02805f 0x1f0a39bc73710e5 0x55431a4b0395f6 0x2c3e5118824961b))))) (q (q (q (q (w 0x2c12574c2cf15d1 0x235e2a6818511ae 0x2bda25ec2b70979 0x12e40c24af7866e) (w 0x15ec34185a1160b 0x29ea588c59d0a3a 0x11ac4ba4a7b899e 0x134c57c85b692eb)) (q (w 0x12e425b84f30a12 0x175c2bb88510b3a 0x3ec3814af98aa2 0xcd41f784269627) (w 0x154e2a98598962b 0x27e22ccc15b159d 0x15542cc4acf9032 0x15262a48a548b33))) (q (q (w 0x2ba2516c4851459 0x17643ce4a5588f2 0x1ce623587388f3b 0x4d249ec5411279) (w 0x14e414841358bde 0x2ba62958b008523 0x1a0a0c1c11b0305 0x11e453d46838aaa)) (q (w 0x10861c3842094f7 0x22ea1edc35307b5 0x160c3ac48bb8aa2 0xc1629f83048eb3) (w 0x289a4e5c23f1395 0x17942b44a27824a 0x26fe29989be8ad3 0xb12263c179098d)))) (q (q (q (w 0x17c405e42af855e 0xb1629e88ca817b 0x2902154c27d0551 0x176c06b48cb8a5e) (w 0x92e2f2824a81af 0xf040f5852706bd 0xaa212ac25500de 0x14e446542a98bca)) (q (w 0x92e127824a9197 0x109a1b7c54706dd 0x2c122a3c3e50756 0x29062ce85a10af6) (w 0x135c27d4b018486 0xdbc3b64b05866e 0x257453485b8962f 0x21f42794a6989a6))) (q (q (w 0x21f650885d715f2 0xb7a071c0ab01c5 0x1b4a58cc0a1001e 0x70a58dc1030212) (w 0xf8c17b41c3869a 0x29a258fc3ed163b 0x5540b84a6994ca 0x220c12087d31352)) (q (w 0x7763e981dc9643 0x2c8e389846f0e41 0x2c963a8846d0f89 0x2c9e36c846d0dd1) (w 0x1f8a36ccb070db1 0x7e2583c75f08da 0x1db2594c5170a4a 0x1f12595c76b08d2))))))) (q (q (q (q (q (q (w 0x97c2d6485590aa 0x101c29284c303fe 0xdb4161807308c2 0x15544048819118a) (w 0x84436d446187a2 0x2cb62268368918b 0x2cbe37384690dd1 0x27563e989d50309)) (q (w 0x296429281df11ad 0x231246bc1590a12 0x2b9c0fb48c5840a 0x164c2cb89d502aa) (w 0x76c0a4844914f2 0x229a2c9c0cb04a6 0x107c3b44ae784ee 0xf442d286f29663))) (q (q (w 0x134427d4b338792 0x2cde0068364966b 0x194259cc2c11166 0xa7459a436f86de) (w 0x217423c8b110f92 0x17cc1da85550692 0x15dc34d88169623 0x29b618e8a6c8d37)) (q (w 0x2cee018806d019d 0x2ac06f889b00a5 0x39e02080e6967b 0xee446943ef87de) (w 0x11cc45943b98756 0x11fc4d54b3f8866 0xebc1de866688ff 0x206426186589357)))) (q (q (q (w 0xb0c32f84071012 0x2d061e888f1082a 0x1dca5a1c9e30f11 0x112c5a18203162e) (w 0x27643334b1786de 0x1e225a1c51f0af2 0xd6453b4b458406 0xaf4010867105ce)) (q (w 0x11fe2f6847e94ef 0xd84004801102d5 0x7dc29381d50092 0x17b60ac855504ea) (w 0x2d1e0ea80bd09f9 0x35c3f98b410662 0x35e23f815906ce 0x93c09780271145))) (q (q (w 0x1f2c0ac885b01ae 0x17c423f87ad0bda 0x1ca403b80f308f6 0x1eb43e583870bda) (w 0x11fc3d68b1108fe 0x1dea06bc36f162e 0x82c3b0447f840a 0x23b206bc0d7118a)) (q (w 0x97c26184071026 0x118428688010b4e 0x2064404855507a2 0xc40888b3c880f) (w 0xd4c2b9839088c3 0x75431a439187b2 0x11ec476c1590ae7 0x35e1b780d71623))))) (q (q (q (q (w 0x12dc4ec851f0839 0x35c46286dc93b3 0x11942928a58962f 0x200416184c304be) (w 0x20641b6836b0cb2 0x2c5a32cc5551012 0x1bba588c36f1622 0xdbc06b8b1113c6)) (q (w 0xdbe1e0889c81af 0x101a44ec20b1689 0x1c524f1c54102b2 0x82c3e54b1181e6) (w 0x2cf610587ac962f 0x2d061d783bd05ed 0xda25a2c35306d9 0xf640085ad007a))) (q (q (w 0x191a311c6230cf9 0x1f242ce464790e6 0x2bdc0ab89ab1686 0x1bbc3ad81d50052) (w 0x29a44d541578f12 0x26ac4d0467d877a 0x16e2400c49112ba 0x138e25b84e314ca)) (q (w 0xa0c271867d102d 0x7144d4836f0262 0x12442bb880103ae 0x19f6033890289c7) (w 0x287a271c05b09c6 0x2f45a3859b0af2 0xa40b881550f92 0x1bbc3ad849103aa)))) (q (q (q (w 0xa74531475b8f12 0x21ca400c7c90b2e 0x205e15284fd0972 0x77c058c0b1043d) (w 0x221441282970af6 0x29962a88ae6843f 0x2a32534c5bf1061 0x12c415d8485158a)) (q (w 0xebc1ac835c958b 0x2bde13b80d895cf 0x13e257cc55115f2 0x138c3774b438646) (w 0x2be43c4840b113a 0x2bcc15244e38b7e 0x2b412c4af393d2 0xebc1ce869b0b3a))) (q (q (w 0x2a3c2db8a070a32 0x29244ee874906de 0x75457940ad8aee 0xdbe26a84f284b3) (w 0x96457cc24d0f92 0xacc4f9425995fe 0x2aec20049f3894a 0x19c42dc83af0b2e)) (q (w 0x1f2406c84d50a32 0x7541538af3052a 0x165c0ca8b4281b3 0x134c4468509116e) (w 0x15442bb8a0713a6 0x142414384b910a2 0x102c1b3899113a6 0xa9e12c85511492)))))) (q (q (q (q (q (w 0x96415382890159 0x16fc27185d303c2 0xa9e01488a4815b 0x15e41ac80af0739) (w 0x10064a7812e815f 0x55420080870eb5 0xa3c205815f10b6 0x1942200c24f0f92)) (q (w 0xcdc40044e383c2 0x22144d0875b9356 0x227a200c40109c6 0x26ac43983370922) (w 0x75405e85a1054a 0x167428f86709003 0xebc3f7489f8782 0xea10fc1c7043e))) (q (q (w 0x130c2d886b90c2e 0x1f943cd8a1f09f2 0x5740fd45b187a2 0x15ac2d880731323) (w 0x166c1d785150a42 0x21cc0c384b90b42 0x87c152825f04e6 0x138c44281270da2)) (q (w 0x1004400889f0e1a 0x87e3f986950e52 0x12431a84df1029 0x22243ad80db0376) (w 0x1f2413a885b02aa 0x221206dc23d104a 0x36c2714401822a 0x200432840db8802)))) (q (q (q (w 0x16fc10f840101b6 0x199a06dc0ad03c2 0x242c2cb8321015e 0x11ec27a84fb10da) (w 0x11c1958464843f 0x29640dd81270a4a 0x1554439815b110a 0xd9c201821f09c6)) (q (w 0x2094127824d0816 0x11e3e484d1047a 0x3920ddc5ed09c5 0x11427c83230166) (w 0x26841d789ab0b2e 0x11c13781bb022a 0x8f43e4882509a2 0x5c2022c24f049a))) (q (q (w 0x216c5a3812f009e 0x11ec0ea840b02b2 0x11c0438156808f 0x227c147815f08f6) (w 0x147453d4047808a 0x12e42d0859b1356 0x13e2aa82a510e6 0x15ec0ef83af0161)) (q (w 0x71c41282970fde 0x11c2718885009e 0x10042714045808a 0x16fc06d80450bda) (w 0x149c0fb4045815a 0x441b080478a32 0x24c047816b009f 0x216c43981551112))))) (q (q (q (q (w 0x9343e4820b0de6 0xcdc5a340b183aa 0xef44ed80db8922 0x55e05e85a1075e) (w 0x55a0ddc20b0de5 0x171c2df8aff0162 0x55e2ae81ba8163 0x11605680b10089)) (q (w 0x2c63f985cb0f11 0x2c42e985c70f19 0x11605680450163 0x12e42a8827113a5) (w 0x2be441589e9075e 0x16fc056c40b06ce 0x87e109875e8377 0x1bcc0ec82a50e6e))) (q (q (w 0x9243d58795025e 0x16fc0dd87770e76 0x6ee2e380450816 0x274c26a83af13a9) (w 0x28442a8850909e6 0xd9c0dd87610162 0x174c022840b0b7e 0x6141fb87488377)) (q (w 0x2a3c126823d05ee 0xebc17b41d984fa 0x292454781d91056 0x5040f441d984fa) (w 0x1ddc038857483d3 0x1142df858303b2 0x2a3a137c1bb0b8e 0xebc4028a070506)))) (q (q (q (w 0x29244ee88350e92 0x9bc3b080b10aee 0x1142df85d30376 0x9be51a88a68377) (w 0x6ec022887d0ee5 0x2c403889ee8507 0x1140dd87730506 0x12e40ca84f8808b)) (q (w 0x29a402240b18646 0x656160873e808b 0x1da43e582090ea1 0xa0e57f87768377) (w 0xa5e26b833709f1 0x6ee23e80450375 0xcae25884850aa5 0xebc1de82970a1d))) (q (q (w 0x8f43e488250656 0xa5e21b8b030962 0xd8a195c32d09f1 0x111e2238401801a) (w 0x8f43e4882514c5 0x13cc05888b6847b 0x2a12058c4d30aa2 0x9bc287446587c6)) (q (w 0x92441b872f075e 0x83c3bf426f9492 0x9be3e5875104de 0x1dfc10987950dc9) (w 0x16fc13787cf0b92 0x1143a887cb0376 0x9be03481ea8377 0x3620ddc47d0375)))))))))) (q (q (q (q (w 0x2c1206cc55d06ce 0x12dc28784d78922 0x3642018815015e 0x15740ea836702fe) (w 0x1f2452040af909a 0x36403380ae81b3 0x100e10586e4815f 0x2be3e58769015e)) (q (w 0x2be05780710d09 0xebc28781d509ad 0x1f2406d44d7877a 0xef41d7850f09ae) (w 0x154e13e8a8e89af 0x2bc2df804509ad 0x157602281bb0b7e 0x2b8c3bf82050ed1))) (q (q (w 0x1dfc10886e48aeb 0x6ec2ae85750f96 0x143a022c0450f96 0x6542aec3af077a) (w 0x107426f86348aeb 0x10240da83b50af2 0x137e2488b0c8813 0xed42bcc0d903aa)) (q (w 0x6ec02285bf0b63 0x2b341f189c68bdb 0x292434d85510a12 0xed44d083b50de6) (w 0x82c10887608d0b 0x1cfe5248b1c8e5f 0x1a162df872f0d09 0xd6441682110de5)))) (w 0x4d426a89db0f1a 0x27540e28491142e 0x16fc34283b510ee 0xd0b)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222655533957126),(1,936845490254913678),(9,1468220762757849127),(12,1044931881915941009),(17,761196308224704657),(22,3166850113202627106908418604445470220431294481),(23,1153061709319823553),(27,66498963782546637119004820),(29,47522051017481406482645614444041912337),(30,34897165353580491001487520691349085308468526243902),(34,9335169517164218556503),(35,14161526950),(36,96768366002325),(38,4685909879624235917343),(39,959371185375977620),(44,1107991623890280617),(45,11274821685),(58,846786653651262990050518048787),(69,1843241),(72,548888),(74,3449191),(81,3481957),(82,10738671766),(84,626464157218668824716580651153),(86,633902378470127007489378230359),(87,42540427928832999254512885434342441047),(88,1153061709319626941),(93,708130115659372115451963482134),(94,1139541010806177961),(100,67405731727066671241920652),(101,125906699329705),(102,67405731857672160349945996),(105,1376296),(107,9335092931777203798103),(108,1153060607593291950),(109,9445872490257422188713),(112,21270041497080665636306441369171525654),(113,67103463518288104782012566),(115,67103020796430335752716433),(137,262470492037476332793191841836),(139,123705729687700),(153,77380624464302782478155950),(154,1139538264174731440),(155,1108003719927685273),(156,9371954918371362455710),(171,5192925808546463896743648928145461),(176,9445746381770133438623),(177,123708347064473),(178,114852675801898521180602428),(179,21104030009139818081447655068085469228),(180,108203214755541699262930991),(186,140204712976574),(187,1769972931565568044),(190,63477573699765219866489383506567381071),(192,871548477969045276132096270416),(193,1148541614802854033),(194,12483674284),(196,940942028977764200924332826669),(197,314474553264218049226603929629),(198,107598678058756990325727277),(199,959354692097482902),(202,9445872502353862238377),(210,1148548761964495038),(211,1648386740299874343),(215,140204712665248),(216,2596457949944125916191783693582358),(221,9335169511113884704855),(223,123709487833241),(225,788222854261104785),(236,9445881522746786586783),(238,1139510223205376148),(242,881448370804924729788666912789),(243,1071984268623061157),(244,846776247694762153),(250,12752044182),(254,12148121757),(259,11274723353),(269,117108257243272),(270,127004935749768),(271,1144006672785547289),(273,1148548761964495007),(283,269902967459890680502558244892),(285,106115557081245),(286,77380587570801439376154813),(287,103915996954781),(289,139100905914525),(293,77077581316609641717039261),(298,139102516584605),(299,106692426519498125117997118),(300,9445881522745443819573),(301,21270102391354220583183144566752149535),(302,940873120095352198417305010221),(305,14905541226988472623148),(311,959370086871089305),(312,140200686117036),(316,140204712960220),(319,12819202207),(321,1144013272673927289),(328,14093884498194371297374),(329,871548477895258300936769216537),(331,77380587539285038480236640),(335,314470321470415540720478142508),(339,106114214838425),(340,9408947485158948462749),(343,32040334654438657617354770),(344,140200685912214),(348,127557309145224),(351,127558718603445),(354,2596448045819607004784198146474006),(357,108203214755541699263078479),(363,1062975419496824969),(365,8264708851354975846424),(368,1044943978355630216),(372,15053020595190753755202),(375,127558449938628),(377,1153027618821636255),(378,139100368904345),(379,14631420108),(381,316950433490394291414177030221),(382,106390194929471083827011616),(385,17114833145),(386,115457138711704185628008527),(389,76170591758968490734878868),(394,13208413748962578186278),(399,140203236540585),(405,9445795937860856701104),(409,101553347880813606199631905),(413,9150598490336890331256),(437,12617996333166656798742),(439,1153061709319364780),(440,12618009843414641926169),(441,103370499912668569754288150),(445,122060220711062),(448,14295908505),(455,125908847075485),(456,15495837029652341907482),(476,1139534415615656142),(482,7121127828872801714200),(493,103367511418528140332621849),(503,68009715161141307633746065),(512,990909030104334501),(513,1008889887535661109),(515,68626101373402802420495594263434428503),(516,2832539045683963597121187396445485876236329118),(521,115154907121677145612091424),(524,123705259655192),(526,1139548160517742812),(527,16980582625),(528,106390194929469984247898137),(529,1153060609606852828),(530,13208413752811003355174),(533,9445746397714998100125),(535,1153045214430232721),(538,15436906723),(540,1107991623152009366),(542,140199880605846),(543,1427417853497886287820331148575534319357132822),(545,125909249401001),(547,71335072983983356643000516),(554,118208238657684),(556,140203236270257),(559,11275280449),(560,68007944125088694497583240),(561,14020097521897922011165),(562,9445881521098727366875),(570,127008962683049),(574,1843368),(575,116561118437429),(577,140752589668512),(580,16712122597),(583,114857250594426602126139484),(585,16712015912),(588,13134604256868827963428),(590,115457138711701986000461855),(591,1153027620096704671),(592,1135012667871715449),(593,115457138711701986000478267),(598,269902968788186869195566759980),(599,9445881505701336178841),(606,1139538264443338957),(607,1139536611954204825),(608,1135037413527748780),(611,1148557008100016303),(612,1648378493358686254),(613,1648386740299874350),(619,633901772937342083694121525344),(622,1144045712428351662),(623,11812593833),(625,136350717378613),(633,1153061709319880876),(642,21270183528423902203044975291021099040),(643,316950433453500798318284529724),(644,17114325164),(647,1008926177124515936),(649,139103590449316),(674,127005539819679),(675,9445872500154771832991),(676,139104932864215),(681,1153061706232504479),(685,995408230879887496),(686,9335061429123894853728),(688,140754200363223),(689,127005539770518),(692,140200685936800),(696,114852675792886372512522269),(697,127556302217382),(698,633901773121823035230971568224),(700,1153060607593291945),(704,108206203191132585085149222),(706,141304223498304),(713,9335097462317819273385),(716,1040429382202810518),(719,14765711573),(722,140204712902849),(726,14093889002892771967038),(727,1117010915222290462),(728,9445872500154369056937),(732,1153061708313116862),(733,115457138711705833821421599),(746,38388006895680449608409117),(751,17114800353),(752,21270224100671354205007912149505785888),(757,139104932864169),(758,9335169511115562426455),(762,16711950505),(764,16711950529),(767,218257487446022),(768,633899657538392573543294845096),(769,32039854998555396720312336),(770,224854557212678),(771,9372053980518049562772),(772,1153061707239014572),(773,126458200203463),(774,124826092412252981700476978),(777,3547417),(778,3547421),(779,3547423),(780,9445777926760882086064),(781,14499618272979467206722),(782,14942340130748496445506),(783,1783483730447679532),(784,77380661434346623453364254),(785,33551602663459632861003820),(786,1153061709118496958),(787,76169411045732989051043988),(788,3252537),(789,127557644714120),(792,106692426492474327390945363),(793,2039848),(794,127555161366694),(795,1153060608667254963),(796,115759369887351677789798432),(797,3252551),(798,3318097),(799,129661795582611912733114394),(800,1044961571750051976),(801,119688342092277903713206338),(802,14093884498192089227295),(803,127006546428054),(804,127008492937429),(805,14765695133),(806,13023824702788266934294),(808,136351522816152),(809,15369412761),(810,3514711),(812,68626080930049508829505361863328325654),(813,125908377272456),(814,125909182619784),(818,3514721),(819,1117012568181407864),(822,3416421),(823,3449189),(824,14765695186),(825,8486533715883101331609),(827,21270183520990519459000050312175648800),(828,3481959),(829,9408708775685859311775),(830,117109331067033),(833,127558852821167),(834,5132006767124451856203776915390585),(835,9408974512256620175567),(836,126034796825896133218549796),(837,1044949475913965721),(838,1044962122311188646),(841,139653412757623),(842,139654620700759),(844,1153061709118423233),(845,1153061709319733421),(846,116010624778388),(848,21270183535851542438757256940415844384),(849,140199679328406),(854,314474553190408551085539557407),(855,9445881521095975518376),(864,1044962122512638121),(865,14093884498193632993367),(869,7895855029177391915049),(871,1139532763663155307),(875,9372067491316931739798),(876,8412471985919958523928),(879,140204712902837),(886,1157564204535513140),(891,874024357973937155575280009304),(901,8191165085937522180148),(904,314474552120375782775898505247),(915,123705729687688),(918,140200686035104),(919,105565196853273),(920,1148555359436914878),(921,1148557009710751934),(922,7748727289404285895216090713956439),(923,1139516821416091817),(924,13134545706772720951337),(925,1153060607123431581),(926,9408979023553500029150),(927,77380661434348274802401486),(928,9445872504002324045969),(929,129757876101316),(930,136354877857879),(933,959366238378950809),(938,125908847075538),(940,9334935305786890158132),(952,9445746390018014355616),(956,117109331009686),(963,77380550686333686760472748),(967,122060220833945),(969,16712122561),(970,1139527816666587289),(971,2040037),(972,106115557138606),(974,1148557009711014095),(989,105015844151461),(996,139101174472878),(1001,139100905971886),(1006,77380661402821424854696095),(1011,140199880654998),(1013,140203236073608),(1015,9445872497403912134830),(1019,8265105220903373578304),(1020,1008923978503233625),(1021,135252682383510),(1022,103366241099933),(1023,115457138711705835902058558),(1025,9408852908468268966048),(1027,140202162692303),(1028,3383639),(1029,3416445),(1030,21270041497080665636292930020198055958),(1031,21270183535851542844599138460688384032),(1032,2596457951153199336783898911285280),(1033,1071984270166614182),(1035,77380587552787039927107760),(1036,3383679),(1037,3137917),(1038,1148553159809441964),(1039,14295908533),(1040,16846069941),(1041,959366238379032733),(1042,12953534641),(1043,108203214782563847118823494),(1044,115759370139584047006679128),(1045,1148557007965921468),(1046,990909030104211609),(1047,9150310206077084893214),(1048,2097401),(1049,274854729019115366590001463342),(1052,21270041497080665636292930020198367264),(1053,21270224100671354684636769964616515616),(1054,2040039),(1055,127004935766180),(1056,117111948624017),(1057,9445881518899099697311),(1058,140199679221910),(1059,1062975421309026473),(1060,118210252128406),(1061,127008023134358),(1063,120960574963917),(1064,1153061709319864508),(1065,94569141362841),(1066,8486529217774857560160),(1067,84122639171612),(1068,626466576509302722604189909033),(1069,1153060605781156000),(1070,140752589652128),(1071,1044961021927252105),(1072,2040040),(1073,2039977),(1074,1116976830227611700),(1075,1143998427991883828),(1076,8265145769249180598430),(1077,17181909207),(1079,1153027620231151785),(1080,9408699764637844086932),(1081,12953575596),(1082,120960709206164),(1083,1153060607593193645),(1084,140200686010518),(1085,9371972902526926135401),(1087,1013427028241268932),(1088,86321931657268),(1089,12617949332),(1090,16980123808),(1091,140750441676957),(1093,9298023808193663434908),(1094,9445872513898734149806),(1095,3449209),(1096,3383655),(1097,14161330326),(1098,9408654726441876037777),(1099,125908847091925),(1100,9445881507353287975065),(1101,123709689569425),(1102,136352327180313),(1104,103367622126017478889357334),(1105,1044941227764793480),(1106,106114214838408),(1107,9445881522749001294014),(1108,38388007003775639376035900),(1109,21270102396309607776060446783033704480),(1110,1013416029299310728),(1111,87971199107217),(1112,10738704537),(1113,1044961022799683748),(1114,711652310518341665),(1115,9445881522749001547998),(1116,631425590922509368908993396908),(1117,1148555359906676908),(1118,14295670953),(1119,99517749108884),(1120,1144031963700273247),(1121,12148048020),(1122,98966248038465),(1123,1126035161941164219),(1124,9371815283688270184476),(1125,930998614996886608045738229813),(1126,77380034150470326601253037),(1127,1153052362061512877),(1128,103670111835338168452448288),(1129,119860996194508),(1130,140204578291884),(1131,1148545463831855273),(1132,114854926309179113775988828),(1133,9445881513402145570985),(1134,12617949348),(1135,123708011618464),(1136,75566055071195379098968221),(1137,9408830389920510238877),(1138,12617949362),(1139,869298093987987615),(1140,6678424000345822969884),(1141,9371815272693489451036),(1142,127558852550825),(1143,9445881522749001547966),(1144,2596388618048038957796489825615894),(1145,125908847075476),(1146,76773910803985302521897000),(1147,1040437078246555688),(1148,174245343525695835658299448855886597185565),(1149,2596457951153051749317209468690461),(1150,1108007568553975958),(1151,114856106900799831187292268),(1152,17114800321),(1153,92919471218836),(1154,1108007568553951385),(1155,118211795779732),(1156,9445881518899099844780),(1157,1153052362061488304),(1158,113260906135695),(1159,121508518396059),(1160,2040054),(1161,249),(1162,125908511531156),(1163,38388007003775639510253630),(1164,99517748904073),(1165,1540277),(1166,711654512695975969),(1167,1135011022027219100),(1168,2150128559605231334346751075393563),(1169,99517749002393),(1170,1148544911525978281),(1171,123708212846745),(1172,2040033),(1173,16712007905),(1174,1144019871287582878),(1175,66497856833787026402869393),(1176,1153027620096835647),(1177,107901352330105554903859260),(1178,16711950551),(1179,869298644079419559),(1180,9445881518900173586611),(1181,120960574726322),(1182,14093889002892771942487),(1183,125907236135081),(1184,1153045214430601376),(1185,1153060607928934560),(1186,1153045213557817503),(1187,1153045214095073440),(1188,126455716839591),(1189,9076834016644946075816),(1190,7748727258272121498163080170037273),(1191,11342758033),(1192,16577634485),(1193,12617949321),(1194,75564874335441879278280861),(1195,140200686010534),(1196,117112082432137),(1197,140200686035094),(1198,1153061707910340784),(1199,1153049059767722065),(1200,1153060609606852796),(1201,118211661512857),(1202,99516540985494),(1203,9482765981703577444505),(1204,12148015257),(1205,124807187701924),(1206,124806717800596),(1207,968391031027835033),(1208,1153051262550024368),(1209,1148541614467629206),(1210,107598678076772488547999780),(1211,16711983319),(1212,139104933036225),(1213,99516540985489),(1214,1153027619627049120),(1215,5756032705080064180249),(1216,108203214782563847118823462),(1217,9371810785588952809630),(1218,135255970693295),(1219,124524082331790108523298904),(1220,127006345150639),(1221,135252078354582),(1222,815249399357816980),(1223,127006345175190),(1224,9076834010047607799958),(1225,10268885140),(1226,1153051262079860905),(1227,21270041497080061025804663764105273366),(1228,139101174407346),(1229,16980123829),(1230,135803981529241),(1231,120960574849177),(1232,14765695129),(1233,136349642825769),(1234,1108003719927218247),(1235,140199880548505),(1236,12483698857),(1237,9335169515514951745656),(1238,16712007895),(1239,7626809987158954437275400899592257),(1240,117110136520873),(1241,12148088980),(1242,1144052852475240513),(1243,810733703222796349),(1244,125356406153333),(1245,5608377720134768689176),(1246,135252682383526),(1247,114852675792889672121196597),(1248,9445881489758954578080),(1249,77380661420849021262151879),(1250,8117414168678689382548),(1252,1153060607593250997),(1253,9408654724793481027741),(1254,118210453479583),(1255,9150553440594842026014),(1256,9445881522747390746814),(1258,9445872497403442348204),(1259,990910129817165981),(1260,1139534415548555469),(1262,9408843892471847182400),(1263,1148557009711120606),(1264,815235105437220888),(1265,8377209640308069960310094444560471),(1266,14020660473501886275644),(1267,9298167942076524232860),(1269,1908776),(1270,140202632290485),(1272,9445881511203122577584),(1273,107603142589665840122880101),(1274,139101174407332),(1275,1153061705292939440),(1276,14093889002893308944478),(1277,141295700901952),(1278,114362498449557),(1279,990910129817288852),(1280,63477776523861256272513163484692340768),(1281,120960574947526),(1282,118210252152982),(1283,981897982156210240),(1284,1135012667871666273),(1285,815247201072816281),(1286,990909030104334517),(1287,7637744768021773295756),(1288,140204712566957),(1289,981902380337037398),(1290,1153027620096835759),(1291,1153052361591488681),(1292,9445872482560639369390),(1293,117110941851805),(1294,1044962121573073032),(1295,136354073288824),(1296,16845856949),(1297,1153060608197230779),(1298,14295400541),(1299,15101075613),(1300,21270224108098389977810386484313161760),(1301,2576175539736011340464119670374431),(1302,15369609380),(1303,106393626163482031922282528),(1304,127005741097110),(1305,633894821650741259777816928425),(1306,16577429685),(1307,323988030240682755757852083229603596042392),(1308,14430150837),(1309,1108003719927685279),(1310,15570960582),(1311,124826313813717562738720830),(1313,115457138711705835902189662),(1314,66498484090639526938181777),(1315,9445881521099733713071),(1316,1153061709319676109),(1317,7674633752569565028492),(1318,77075994671426125643939976),(1319,1144049557430255764),(1320,2251617368972795316747496375877660),(1321,2040001),(1322,15503843494),(1323,126458804224199),(1324,127006345150630),(1325,7748489588897590377457149887045663),(1326,140752589668572),(1327,9076843046387410395302),(1328,117112082825369),(1330,1153061709319626945),(1331,16980582646),(1333,1139534415615705294),(1334,2251609936497299083896645445173292),(1335,15839568041),(1336,1062977070912282837),(1337,52896666541324006669254792),(1338,115457138711705834291388478),(1339,74961961118788086796722296),(1340,1112516666678870180),(1341,135255434215631),(1342,1108003720128938134),(1343,1108007568553787551),(1344,17181909238),(1345,37222603058978762911321896711393214600),(1346,1153061709118496990),(1347,1153061707440578750),(1348,2089209),(1349,92919001432212),(1350,125908377288852),(1352,1108003719927685270),(1353,108207678930658481849253958),(1354,9445881507353287975057),(1355,8818588628804915822788),(1356,1071984270166704297),(1357,139102651064525),(1358,106393626312117862257115224),(1359,871548476862227120910640603161),(1360,9408911461862038323398),(1361,9445795942808658911401),(1362,1031445275242569881),(1363,9335178524913699397813),(1364,1153061706366836926),(1365,1071984270166909094),(1366,2040023),(1367,2072825),(1368,1153045211007680665),(1369,9445795942808726134960),(1370,125908511531215),(1371,1044962121103302792),(1372,871548476862218111512295505951),(1374,990910129817165977),(1375,127557107744904),(1376,1108007568822427798),(1377,1126026915603955899),(1378,139103590588564),(1379,117108727029896),(1380,127558449922184),(1381,711647912471830561),(1382,981897982155882520),(1383,15237587135463301144670),(1384,871546361242042795309518037024),(1385,99517749108889),(1386,9445872506202622533789),(1387,21270183535851542438757254739848855581),(1388,8560104498502420471974),(1389,35394955179107382308083712145736007740),(1390,1153051262549860528),(1391,1044931882184417416),(1392,9445602257236074406041),(1393,12148088985),(1394,9076834016644946051240),(1395,139102919499972),(1396,14020097521899533074524),(1397,103371385356380809277882390),(1398,2843685336058163943334888858323959250065965078),(1399,12953297049),(1400,9076834016645147377832),(1402,123709353894041),(1403,1148557009710751933),(1405,140754468774076),(1406,9445881521099197178046),(1407,11275280437),(1408,1153060607593136285),(1411,9371981909726180876393),(1412,8412526037911579992116),(1413,17114833089),(1415,9445872502352050094257),(1416,6641539488606366998553),(1417,8264843959344669401113),(1418,1153045214430617759),(1419,1117015859333079065),(1420,936857584882884744),(1421,702645111263600673),(1423,140202833862860),(1424,9335097435927727997064),(1425,8412471989218493407262),(1426,8486511172590022500448),(1427,8486258962214796730392),(1428,15235268758),(1429,8486529193585601749044),(1430,6936876271849708409218719309029458),(1431,8486529178192438960152),(1432,1139547607002775604),(1433,76471679218438223237406744),(1434,9445777927860393476271),(1435,120960574849189),(1436,1044961022799741141),(1437,8117526762517664342161),(1438,136353669357593),(1439,127008962683044),(1440,139103053717710),(1442,103367511432040588549742614),(1443,77380587552787039927107753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26843a4c72f0db9 0x253c096475b876a 0x281c1ac8547105a 0x124450b8135036a) (w 0x27540e2834910ba 0x17243ad873b10ee 0x4d61da85bf0d0a 0x75c3f782430259)) (q (w 0xc9c50b8163038a 0x217452e8b15065a 0x4d61da85bf026a 0x4d41da849114ed) (w 0x1160dd80450bda 0x109a09ac335084d 0x5543e441bb867e 0x16fc41880448487))) (q (q (w 0xc9e0958884808b 0x234c28483e31211 0x167420e84b7033a 0x15443ce83b90aee) (w 0x167643b89d4883b 0x1e8c2e38b0b0f61 0x2abc3d645ed808a 0x1ec22f6c0450bda)) (q (w 0x174c2e587ad0606 0x1143d185ed0ef6 0x10722f6c47d0b97 0x107602285cb0b7e) (w 0x1b82342c12b1561 0x92440b473b8416 0x12441a4873b0eca 0x17243bd868503aa)))) (q (q (q (w 0x172c2f6841d0f62 0x1d9220ec0450b7e 0x17ac3d646858416 0x17b42e58045083a) (w 0x2b60ec80ac808b 0x7663c6899b0eed 0x2bfc0ec80ad0ec1 0x1354434859c883b)) (q (w 0x142427989dd114e 0x284405685510dbe 0x10740f081d91492 0x3a444241d986ce) (w 0x13ce1cf89a0883b 0x9244e445cb8822 0x10441cf85cb0ca2 0x2a744b445eb883a))) (q (q (w 0x17ac3b086dd1342 0x7641e88aff0426 0x11bc2af86970cca 0x1564022852d01a6) (w 0x21643b541d98a7a 0x7643a9878115fe 0x1b943ca876883b3 0x1dfc10985eb95fe)) (q (w 0x2ae20ecc1d90ea2 0x117c0ec45ed81f2 0xe141c485ea83b3 0x117c3bf45eb83b2) (w 0x7641c285eb0dbf 0x21440588a0683b3 0x53c0c240b1815a 0x288c58789f5142a))))) (q (q (q (q (w 0x12c4058878d0492 0x17ae11e82f68163 0x1b72223c2c1088d 0x111a39dc7610ca6) (w 0x12c4211851d0a3e 0x111e19b82f68847 0x1dda2f5c4b10bd6 0x97c12b40b18162)) (q (w 0x209407482a50822 0x15ac05883d1110a 0x17ac4b08a2310a2 0xe14258853d008a) (w 0x108c1de83af073e 0x18c441c40b195fe 0x95e1c2853d0822 0x34c10980b10e75))) (q (q (w 0x2c622f81d915fe 0x766058829703b1 0x1b7a14bc1c90309 0x392058c0b103b2) (w 0x9417340418082 0x1a403e8a4e83b3 0x17ae4fc87ec8847 0xcce56883330819)) (q (w 0x13262d381a90991 0x1e0a2d3c47305cd 0x18c62f884b114e2 0xd4416280730c0d) (w 0x44506852d0a32 0x76c3a580690f02 0xf442eb8045158a 0x1a40f5859513f6)))) (q (q (q (w 0x34c0ed82130dba 0x2c42f887610b06 0x165657f845f0816 0x11bc23686310f01) (w 0x2c42f8859508ce 0x1656069845f0816 0x16b212cc5f104b1 0x1a459045ad84d2)) (q (w 0x1b7e2f88aa28c63 0x1cee24382bb0d15 0x6523a9c8bd1371 0x1b7c27a83251682) (w 0x12c424385f103aa 0x199402285ca864b 0x1143a9855f0d2e 0x172e2ca83850a7a))) (q (q (w 0xb8c16184f304ad 0xa42e582bb091a 0x19f212bc595008a 0x95e2ca825701d2) (w 0x77638a806903b9 0xf242eb82590c41 0x169438b45cb87a6 0x7740ed84c68c43)) (q (w 0xef450341dd8e2a 0x19f608a867c898f 0x1d4e014807d0435 0xf241e982050c42) (w 0x772310c59504ae 0xf242ca86210ea6 0x219a0eec25707a6 0x1f43c6809d040a)))))) (q (q (q (q (q (w 0x77446080290cfa 0x16541b3825707a2 0x1e344fd815683bb 0x26ea0abc5950b06) (w 0x1b742c185a304b2 0xe7c2f8857884af 0x96634b86650822 0xe1420580451196)) (q (w 0x95c37986dd1666 0x1b6a12bc1dd0b2a 0x774310c595117a 0x19f420e82568cfb) (w 0x188410281dd0dba 0x95e10581dd83ba 0xc944dc82590abd 0x16541c2853d008a))) (q (q (w 0x77410882570ec2 0x172c0ab88c084af 0xf241b385830e16 0x774108825707a2) (w 0x1cdc2f8886e82af 0x22f40ab42578492 0x123445941578b2a 0x70e07481c284b3)) (q (w 0xf040e1806d0151 0x107437e87170d8e 0x3f408480e90b2a 0x7740ab810701e6) (w 0x2b62eb80ac8153 0x55e3c184690f01 0xa439d860b05c5 0x137427a41c38576)))) (q (q (q (w 0x5543e480bd01b6 0x22940ea85f1015a 0x2a423381570052 0x16541b381c30b2a) (w 0x2caa056c0a908ce 0x55c59782570416 0x2f605680a90b2a 0x21cc0fb824315f5)) (q (w 0x2cb449e40db8be2 0x36c3a441dd86a6 0x164c22085170a4a 0x2f425882bb127e) (w 0x2a42338595015a 0x268457384c6815b 0x2954153821d0022 0x2cd205ec1590052))) (q (q (w 0x35a06dc59d038a 0x2b402280bd117a 0x81459540ad8b2a 0xa431880a9015a) (w 0x2f605484670b2a 0x2a405e8211165d 0x70c46240bd815a 0x2b4054846706ce)) (q (w 0x5b20e1c595017a 0x9043e989a902aa 0x2f40e181490196 0x2a605484670b2a) (w 0x240c1e088530261 0x87403389a10286 0x11406b8029129e 0x564056828f0816))))) (q (q (q (q (w 0x165445e85950152 0x161423e80b08153 0x2762056c45f0152 0x151c56640b1876a) (w 0x70e1ac88e2817b 0x2ba10ec8670de5 0x1dfc2ac858509ae 0x2682057c0ad0152)) (q (w 0x16c436e4241876a 0x2b405485850482 0x1cfc2044243815e 0x7541da836701b2) (w 0x285c196811d015a 0x2b40ea8a5d10ba 0x2bc1da80a90b0a 0x13f44f98a96854f))) (q (q (w 0x1d842ce81c5142e 0x19b424883490416 0x55c296855f0d22 0x2bc1da82a70f02) (w 0x14f402283670b0a 0x90c1c480ad0152 0x157419b862a82af 0x2a424880291342)) (q (w 0x90e05480ad0dca 0x2c41a48b150179 0x297452b81628163 0xd9c05ec5ef076a) (w 0xed40584163815a 0x5544a740b18bde 0x231412a859d025a 0x17bc0b1885d0162)))) (q (q (q (w 0xed40ab828f015a 0xd0417b40b18486 0x844058412d866e 0xb241b540b182ae) (w 0xd5403a415780f2 0x58e1da819480eb 0x2a41b386730dc9 0x58a0cac0b1015a)) (q (w 0x2b40ca81638bde 0x2acc2ba41958162 0x12c42c281d50dbe 0x844054877f090e) (w 0x2b4058819502c6 0x1f1405e86e88163 0x2c41b380ad0152 0x75450a8184817b))) (q (q (w 0x2a9c290857b03d2 0x17cc105876d0492 0x2a43e283b5015a 0x1e0a0b1c0bd0162) (w 0x2f405881630422 0x2f622f80ae8163 0x8143728ae30ed1 0x2a405780bd0422)) (q (w 0x11412080d68153 0x36a057c0a90162 0x2c424085ef0692 0x2b405780a9076a) (w 0x5642aa89bc8153 0x17a42f88788815b 0x40c08586bc815f 0x2f642b80a08163))))))) (q (q (q (q (q (q (w 0x1dba06dc0811095 0x82c3c28757124a 0x6120b1c2110426 0x15fc341845b119a) (w 0x116457e851d0afa 0x65613b85e5099a 0x8140ac82b10f09 0x117c3c241e995fe)) (q (w 0x7a43b7895b1462 0x1f6c0b186eb0102 0x26b20b1c7b90fda 0x1f6c3dc81e988ee) (w 0x26b20b1c1630fca 0xd5c3d4424188ce 0x1f942ee8a808487 0x9563dc85570716))) (q (q (w 0x126405186a7137d 0x14c424d8495027a 0x10f44c5815c8147 0x16fc3c280a30ede) (w 0x1d5c235886b1202 0x155c3cb87d110c6 0xc0c3f480810896 0xa9e00f821a8147)) (q (w 0x1bac158c0810f52 0x9563f687b904aa 0xfa4164c78f0f51 0xcb6105876e864b) (w 0x177c3f287a91472 0x9543e383250dd6 0x25aa12ac7ed0f72 0x1f9c0a7852904a6)))) (q (q (q (w 0x1f442bb835703b6 0x14b43f487a90ede 0x53e2ab852b0a5e 0x1fb43c282770e65) (w 0x1d5c4d887a884a7 0x102619681db0426 0x10763f685dd10d5 0x116e431820d0ead)) (q (w 0x1ee4204841d0fc9 0x2b04535888c8813 0xfa44e885770aae 0x17644e88329050e) (w 0x25cc1f485570e7a 0x1ea41ab8378883b 0x102620486ea88ef 0x15dc0fa82871119))) (q (q (w 0x109413c87d08933 0x109624b849902a6 0x3a407c81af0f09 0x1266102876e835f) (w 0x22443328a2f0849 0x1f42212c68f0d2e 0x117c234876f097e 0x53c212855f040a)) (q (w 0x20443587e50a76 0xff439281af0792 0x1b3c3b741af8bae 0x155c12981af040a) (w 0x155c12985d30fda 0x6be3f683030fca 0x1fb40d7841d0f8d 0x2af424c41af8102))))) (q (q (q (q (w 0x3e4407839f0f52 0x94e2e6849b092a 0x23ec384811f0149 0x1e1413b8a050ede) (w 0xf241fe872504a6 0x126c0a785cd0592 0xc943e387e90102 0x53c05187e4829f)) (q (w 0x58c12a8409035e 0x1f6a051c7b90fda 0x16fc435414f83d2 0x6be4c284f882c7) (w 0x120c4a383e105ed 0xa740d741e99286 0x12dc2d086370f92 0xf9c20d83e105ee))) (q (q (w 0xed43d441af8aae 0xd240f481af084e 0x171c3f487850f8e 0x58c3f285c10b92) (w 0xb3423b41638b7e 0x21fa0d7c7b90aae 0x1ee43d48357057a 0x2a6c3d441af835e)) (q (w 0xd5c42741e985ee 0x202c247839f0f52 0x1f9429582910d62 0x125c0f487e91252) (w 0xf241f383e105ee 0x6be3dc80a3035e 0x1f6a0f4c1590c69 0x157c233846911da)))) (q (q (q (w 0x27e429686b3111e 0x1c9406583d70fa2 0x1d5c3c289cd00b2 0x14e41c582130422) (w 0x2b3c34f42538aae 0x92439289e507ae 0x7e212ac221139a 0xf5c12f87250106)) (q (w 0x1e12164c5eb0b52 0x246c12a830388b6 0x9563dc82530fca 0x1f9412a853f029d) (w 0x16320a7c7b904a6 0xf5c1d38a431036 0x92439287090fd2 0x126c24a89cd048e))) (q (q (w 0x246c1818221092e 0x94c3f2814f09fe 0x126c164414f8f72 0x94e2d18557092e) (w 0x1ee40b1814f0dd5 0xcb4375414f8f8e 0x28c15881af029e 0x19c43d442558f72)) (q (w 0x161c129839f0a4e 0x19d433c880b0d6a 0x209a129c49b092a 0x14fc24b82530482) (w 0x299c3f442418a6a 0x155c4bb87d10482 0x90616887db0586 0x1ea440588ff0ce1)))))) (q (q (q (q (q (w 0xde41e489f90d62 0x155c120849b092a 0x27f2129c2430a66 0x2b9c17b83610646) (w 0xde43d48a9b057a 0x155c12987e90486 0x20f43ed42418482 0x9543f282410a7e)) (q (w 0x6bc3e3814f0ede 0x1ee405182b102c6 0x53e11986a08147 0x79a0b1c0fd074e) (w 0x5e4175834109ba 0x79e2fd82f2835f 0x90628a851b12a9 0x127c0b082391049))) (q (q (w 0xeac52e416192fa 0x35e02280d68487 0x94e08280f10d7d 0x1682121c3e10485) (w 0x1a62126c4b9049a 0x2a43b9425587c6 0x15e2158c7651662 0xb2623e83b50be6)) (q (w 0x2cf212bc25708f9 0x102c12b82b1083e 0x4d212bc2c90dc2 0x1a143d6413587ce) (w 0x1e84370899b0a92 0x13e212bc2570592 0xc9c12b42b18652 0x1ef423787b484af)))) (q (q (q (w 0x170c3f842c98e9e 0x14042c842f3808a 0xec40e143038b1a 0x13641698aa08387) (w 0x77c0ea828c85a7 0x6b60fa81fb035a 0xf1a146c38b0f59 0xc961b28361072a)) (q (w 0x2122012c0250d89 0x25b4459432784ea 0x215c0f5432982a2 0xcb60f08221045e) (w 0x132114c2290099 0x77c412404d8456 0x10260a1816a8757 0x5ba0f3c11d03cd))) (q (q (w 0x1e8a20ec159003a 0x1b0432044258152 0x116e014848d0576 0x11de3b380a90ec9) (w 0x2502241c31b0225 0x4c227448f8766 0xedc1b2401388a2 0x12661d48428889f)) (q (w 0x4a24dc3b713ad 0x1d2c3d040138c76 0x8143b3814703b6 0x127e22f82110dc6) (w 0x265c0398a8b15fd 0x1cac46088fb0a1a 0x156434a83670b9a 0x1e32258c3a7070a))))) (q (q (q (q (w 0x12c62588115040a 0x244225fc46f0abd 0x131e00883610a32 0x135e54685190911) (w 0x131e3d88867098d 0x1e3226cc8630fe5 0x1d7c379820d14a6 0x131e3f984c709b2)) (q (w 0x2cda27fc2070de5 0x14643c945018022 0x14a6033801106c2 0x1e321fac3f51581) (w 0x1fcc27f852900b6 0x131e3d884c709b2 0x136621c81df0309 0x13fe1df83b105ed))) (q (q (w 0x14a61d983a905ed 0x25bc37945478a02 0x1d7c00882830426 0x22aa141c7b1098e) (w 0xe4c28045498b9a 0x151c0528115080a 0x1ddc54882050f1a 0xd5c4b7878f0102)) (q (w 0x51c3bb44058aae 0x1014379820b0a8f 0x131c3d882830022 0x82c2a3875e8507) (w 0xe6405a44058426 0x101620284c68733 0x131c22f82050a8d 0x240c25888ea8a8f)))) (q (q (q (w 0x1f3c05487f5001a 0x240a2bac8bd0eee 0x1ec42ba812b001a 0x1e3414187c1098e) (w 0x15d620286f30a8e 0x15e6202809b0de5 0x101426382090439 0x265a10ec5750ebe)) (q (w 0x88443d83a70a0e 0x220c32988c90e56 0x1cc57f877700fa 0x1014379853d0af2) (w 0x17342ba85470f1a 0xe143d880a90fea 0x87414187c1098e 0x5443ec45078f9e))) (q (q (w 0x1ddc331888f097e 0x23041d384b10822 0x3a408f81150e1e 0x17341c2821d0a0e) (w 0x1fd4295853d0f9e 0x1ec414187c10152 0x1e3420286f3098e 0x11f42ba875f0a8e)) (q (w 0x7540b641518aea 0xa0e1ab8380843b 0xe2c1c286f30f82 0x10163d889130fe6) (w 0xb52227c063089d 0x282258c01f0b4e 0x26090844f0012 0x2b72227c5e313e1)))))))) (q (q (q (q (q (q (q (w 0xbc41e344c78976 0xf44514450785d6 0xb3417b45478b86 0xc8c18382f68aeb) (w 0xeec01b43238726 0x17c04c403785da 0x2660dc804a80bf 0x156a0dcc3b50ec9)) (q (w 0x6dc0c242ed85aa 0x156e55787748777 0xbda2bcc33d05ed 0xeea19cc3390686) (w 0x86427e84fb033a 0x75415582ad0692 0x24c405d42ad88fa 0x202c2c485870442))) (q (q (w 0xa4435c86b10c2e 0x265450b84a50986 0x1c541ef807703aa 0x49408e86db0df6) (w 0x15b423e82ad0256 0x11dc3ba85c10a56 0x2ee2fc877306ce 0xab61c48af50db5)) (q (w 0x23f205dc5fb0175 0xeee2ab83438106 0x235200cc1d30031 0x13ec17b84d5098e) (w 0x15fc2be882512ba 0x15ee1fe82a883a7 0x2b821d5c3ab0549 0x1dca2c2c11f1382)))) (q (q (q (w 0xd5c3b2458d9512 0x164e52987728b23 0xf5c38a827514fd 0x8842a345958792) (w 0x134626887868b3b 0x1ffa2d3c3410c31 0xe143b445b18c72 0x176625987428b97)) (q (w 0x1924168832305b9 0x177e01082e28bbb 0x52c53784eb02e5 0x13ae15d85df05b2) (w 0xaec275802105cd 0x17743b6846d0e8e 0x13ae23382bb112e 0x1cba2eec2d11479))) (q (q (w 0xc8c4d086db11da 0x2cac58486490bba 0x1002275c46709d6 0x1dd42528ae9073e) (w 0x10dc3ac8743088a 0x100623884330896 0x1d8204cc32f0131 0x52c12c432f8216)) (q (w 0x10de2ab890484b3 0xcdc222cb410ec9 0x2c2401487ea88e3 0xcd417b45dd9656) (w 0x1d942efc3070752 0x17ae1ac8a608bd3 0x197c18f89e30eed 0x1bec3628101082e))))) (q (q (q (q (w 0xe142e6839f0762 0xaf43b2431f8ed2 0x278c0ca87768bdf 0x17bc2f586db0e5e) (w 0x197c233831f0a2e 0xd343628101082e 0xcc41cf83b10df6 0xe1423887750b9a)) (q (w 0x13ac3b385e90ed2 0x10043bb431f8eca 0xaec3b08555032a 0x202c18f8b0908be) (w 0x1b1408084170cc2 0x119c1cf8331069a 0xe1423887750b9a 0x13ac3b385e90ed2))) (q (q (w 0x1d941d886fb06b2 0x10062a8881c863f 0x110447880731651 0x2ba436184a5089a) (w 0x21cc200877707a2 0x11b43a3893f08ce 0x197c40c86611016 0xaec1c285cd082e)) (q (w 0x100627587670ed2 0x10043b0845b1189 0xd343a386c50202 0xc7c3b68b2b08da) (w 0xe7c19883b10df6 0x1da423887750646 0x111c3b284eb0bd2 0x17945424101860e)))) (q (q (q (w 0x10063248764863f 0x40c3b0444d8646 0xec41cb86fb063e 0xaa419786c4872f) (w 0xe5c17b83c7067a 0x10341e887770a9a 0x22ac38a86970cca 0x14f412d87650abe)) (q (w 0xe7c198844d0ece 0x40429583070646 0x1dd41a487690b9a 0x10043b3432f88e2) (w 0xd243b4832f070a 0xc1c223432f8646 0x1d9c1418764872f 0xe2c1c286db0803))) (q (q (w 0x11362ef8768888f 0x152228bc765088e 0xd24362876901ee 0x1c542958331069a) (w 0xe5421b407f80fe 0xe5619183070aea 0xe7c1ca807f06f5 0x40423887750646)) (q (w 0x145c197876d0a76 0x1da4083854880ff 0x1b6c1a683490d8a 0x14ac1cf833100fe) (w 0x14ec08084710eea 0x1fe28b832f0eda 0x1b1437d81c30af1 0x96c08581030e2a)))))) (q (q (q (q (q (w 0xc1c1cf83311156 0xcbc3b6853b0a56 0x1fc3b387650a2e 0x11c43ba85cf0202) (w 0x16e427382aa86f7 0x1c543b0827d0bca 0x22ac12d837b01d2 0xcc42ef87690b9a)) (q (w 0x1dd42958323073e 0xcbc3b6853b08e2 0x1fc3b387650a2e 0x604226425b8202) (w 0x17042af86970cca 0x1d9c3b2825b0eee 0x1db429d851700fe 0x1dd42958101065e))) (q (q (w 0x1fe1cf833108e2 0x1dca080c0830e29 0x21820c0c07f1062 0x60403f877309da) (w 0x606248868a80ff 0x11dc3b486ed0485 0x90e2c1855b0ee6 0x1dcc23b84eb0ec9)) (q (w 0x2d0212dc5830ab6 0x11dc191c897156a 0x1d942c1855b0ee6 0x11dc54d8764865f) (w 0xdee2c1855b0ee6 0xd721cac54f13bd 0x11dc3b28357001e 0x11362c1855b0ee6)))) (q (q (q (w 0x11dc22688750ec9 0x11142c1855b0ee6 0x1dcc23b82cd088b 0x1dca226c5830ab6) (w 0x6e409a447188be 0x1bb4121837b05ee 0x156c3b984770ed2 0x280c3b241358b06)) (q (w 0x11dc2ab83788373 0x11342c1855b0ee6 0x10441cf81b88487 0x3cc2af86970cca) (w 0xcbc4dc825b0716 0x1c541e48337089a 0x1ddc2e3853907f6 0x111423b824307f2))) (q (q (w 0x4d42c1855b0ee6 0x4d409b86da826b 0x156c3b984770aae 0xe5209ac4450b06) (w 0x4d209bc4d307f2 0x156c3b984770b22 0x13242d541358b06 0x161c52882908373)) (q (w 0x1a3c10b880b1032 0x157c48b88a90d22 0x2a62121c5390ada 0xa443ff84c304be) (w 0x96e29c865f1032 0x10a2197c1350ee9 0x20721bdc42d00fe 0xabc3b643958a9e))))) (q (q (q (q (w 0x18d41b5876f02b2 0x202433282fd0922 0xb14347869706aa 0x164c29e81d50abe) (w 0xfee03b8a270ed2 0x5ca214c4670ae5 0x754216c14b0042 0x10a40ac8b2b088b)) (q (w 0x1564328844d88ce 0xfea264c6db0e5e 0x1dd429585cd0362 0x11dc29e83d300ee) (w 0x25621fdc38b0ece 0xaf4483451780ce 0xfa42f3837a8a93 0x15ce07e82428ab7))) (q (q (w 0x4042bcc3d7153d 0x14ac2af86970cca 0x4061c585c70a72 0xf24080855706f9) (w 0x157c34b86650822 0xe2c2e3852b01fa 0xefc3b487750df6 0xd5c1cf83b3077a)) (q (w 0x14e427582830db6 0x1bea080caad0ee6 0x4242b9437d80da 0x157c34b86650822) (w 0x171c29c838b0a56 0x44c116826a8ae7 0x16ac52181a90946 0x8b630e862f0ada)))) (q (q (q (w 0x14040ea849102e5 0x1cbc3288101000a 0x2ab43b982830db6 0xe9c2b941018a92) (w 0x13ac3b7832f0947 0x1dcc2ab872f0b2a 0xdf414186db155a 0xec4470437d8a92)) (q (w 0xf841f382f68b23 0xcd400789fc87c3 0xcd62a482f70aea 0xf9e080837d0ed2) (w 0x1b6c21385fb0e5d 0xa0c1d4810107c2 0x1dcc1be876907ce 0xdf43b48349155a))) (q (q (w 0xdf611d82a28203 0xd40668a4b0475 0x592066c11900da 0x153c2bd41198a56) (w 0x1dda0b2c1010eee 0x1c521f0c1010ab6 0xf843b480f302ca 0x1bec14186db01d2)) (q (w 0x3a41f0876901fa 0xcba0b2c2830db6 0x29721f0c6fb074e 0x4043bb83e90bce) (w 0xd5c036835e87cf 0xe7c1f3876907c2 0xf862eb8a4880db 0x16dc44681b7116d))))))) (q (q (q (q (q (q (w 0x109e2eb81b78aee 0xe9c2e18533029d 0xee40db414f8ada 0x1e8409b83e90a9e) (w 0x1ebc3d887a3008a 0x16fc2e785c90ba6 0x15260818ad68773 0x48e09183b7085d)) (q (w 0xafe2398433057d 0x10be377845f0db9 0x181a239c0f10de9 0x156e0ed88bf0d46) (w 0x15ee36680f50e3d 0x5c42cac1df0f75 0x1074014856303ea 0x269c21145638902))) (q (q (w 0x29ec25882dc8847 0x2afa219c4330576 0x5642b144b1856a 0x8de10b82368ac7) (w 0x14ec18a81a7104d 0x142c54985bc834f 0x6a452145ab8ad6 0xecc33345bd94ea)) (q (w 0x176c53245df8752 0x154e2f285528bd3 0x25e21dac3b50ab9 0xfac1dd455d8a96) (w 0x46e08d83ee8777 0xca20ddc3b30375 0x15f412a432980e2 0xc9e041832684ab)))) (q (q (q (w 0x16421f5c4850b4d 0x170408c43ef86b2 0xbe2ed802e8233 0x65206cc5f101b1) (w 0x14b425f41958aa2 0x8de24a8236897f 0x8f224ac4970c45 0x17ec0b0423d8be2)) (q (w 0x15262e8854882c3 0x58a2c8c5f1168d 0x17142d841638a66 0x101e2a084068b4f) (w 0xb20eec54303b9 0x150432c402d81d6 0x8b64fc822c81d7 0x10742a1c0111591))) (q (q (w 0x1c8220ec02908ce 0x2b622d8c72308d2 0x564056887303aa 0x17461a4844e8b8b) (w 0x1762214c42908f9 0x15f423245d9856e 0xf640ee44658bc6 0xf664da878c83bb)) (q (w 0x1172227c459089d 0x153428e88d50356 0x5e60bc888a8bb7 0x7da2f5c5e31131) (w 0xc6424a45ef90e6 0xa44206829f0352 0x7ba2f9c5cd122e 0x2a43d345f980ca))))) (q (q (q (q (w 0xc6c18e82908c0f 0xc6418b82908637 0x77c22181848633 0xe9c47c44438a4a) (w 0x286c13787070442 0x15b429587a703b6 0x181c2e383850fc2 0x1f144ad87e307a2)) (q (w 0x12661f284988c0f 0x17a011c1290045 0x1dc4564405f803e 0x182e1db864a8253) (w 0x2ae05583ad0739 0x2b7a1cec1490439 0xfdc2db43ad8042 0x149c28b46198afa))) (q (q (w 0x18863d7809d131a 0xb52311c81f0f5d 0xb7c173862f88f2 0xc941b282eb060e) (w 0x188c29381ed0022 0x1ebc310809306ce 0x149c49146218256 0x18844b445178a2e)) (q (w 0x188e2f289f08c43 0x18c637882130eb9 0x1fc231ac0691325 0x1e2c572883d08be) (w 0x1464310862702f2 0x442808361018a 0x76c47287bf0e96 0x18d403489b30102)))) (q (q (q (w 0x1eda0bcc7af12d2 0x11b41648767057e 0xb262ac815f0412 0x1022310c1591145) (w 0x1772204c87303aa 0x14ac2af88c508b6 0x1d9c29e81350eea 0x189e27987648bbb)) (q (w 0x1c5431ac07d054d 0x177434b86650bda 0x17343b287470c4e 0xe141b381350eea) (w 0x1f408a80a48bbb 0x17ae1a485ea814b 0x2943b0820f0bb9 0x16343b282830ece))) (q (q (w 0x1d82052c5eb0ed2 0x18c050458d841e 0x67c18884c08bd7 0x12fc23e85ca833f) (w 0x124423e43118e8e 0x104407782428b97 0x12a40c681188c6f 0x90a0c6c80b0cda)) (q (w 0xe4420888a90172 0x1a5c332888f0742 0x16f205cc3d1070a 0x75446d439187a2) (w 0x179429d86510eda 0x1bdc44784a50abe 0x164c29585590cc6 0xff458884108b7b)))))) (q (q (q (q (q (w 0x153c1a146398792 0x12b21a1c1010eee 0xbfc30e8681034e 0x1dbc2c585870322) (w 0x14ac27581010ec6 0x69c13b85aa834f 0x22441a18715079e 0x157c348868f1016)) (q (w 0xde43b682c30a76 0x104420b83170c92 0xd5c03684470c72 0x153c14186db09d6) (w 0x14ac0b281010eee 0x17342de85930b9a 0x13ac0368283088e 0xcbc08087770b26))) (q (q (w 0x123c58f837a80db 0x249c23e41658bc6 0xfb417b8765056a 0x7c32e41a787c6) (w 0x178c52e43178eca 0x49e09388ae8687 0xae20e8c1d1052d 0x4043b242978042)) (q (w 0x3e41eb85e08573 0xbc41e143cf84ca 0x19342f643c385d6 0x50c41f448f87a6) (w 0x15b429c81b8895b 0x23b20dcc3d10b82 0x14ac2af865108ce 0x244c3b980d70eea)))) (q (q (q (w 0x187434081b889d7 0x1a5c40c86651402 0x1d8c3b784eb0d1e 0x17042b685390896) (w 0xe941d089130ee6 0x1d841c480d70eea 0x21c48987730422 0x119c12d86508373)) (q (w 0x1dbc0dc85730822 0x35c3ba85c10712 0xf444898773010e 0x2ba411b858a8373) (w 0x96e2e0856d0a56 0x20cc18d808906d5 0x29d412d83a1074a 0x202440c86c30722))) (q (q (w 0x13ac348868f1016 0x8443b081b901fa 0x112c3b1876f07a2 0x1dd42e083890a72) (w 0x244c3b9808701ae 0x47442e40898eee 0x413141b98bf6 0x2c240c681b90ec2)) (q (w 0x1d8c3b787550ed6 0x648987730a56 0x11ec0ac881303fd 0x1e403b87150002) (w 0xdac1a8851100e6 0xc6c0be825f0986 0x206403a8a751486 0x1554348868f1012))))) (q (q (q (q (w 0x1dd42e083890a72 0x14a41ee808701ae 0x244c3b987650626 0x1cbc0ac84288003) (w 0x14e4000855f08fa 0x1dd42e0852b0712 0x244c3b9808701ae 0x157c214872e8003)) (q (w 0x1dcc2e0852b0a72 0x26da03cc1591226 0x129c17b811907de 0x1d84131861d05f2) (w 0x1dac1e4871503ce 0x24f44a685a9030e 0x133c0c284430522 0x77c4098a5f0986))) (q (q (w 0x1d8c3b785210a4a 0x17042b685390aaa 0x202c0ac847b0002 0x1a3c40c88090d22) (w 0x35c3ba876500f2 0x244c3b98389010e 0x244c39787728003 0x79c52d87148233)) (q (w 0x1a3c40c80010232 0xe242aa815900f2 0x21c06b87750b82 0x1da423e89130ee6) (w 0x1d9a000c7770112 0x1ddc00080798572 0x22604587688003 0x1b6c06bc2a70ec9)))) (q (q (q (w 0xb1c24a417d8002 0x187c2ff88a10d86 0x9a41aa88091032 0x245c162868f04ce) (w 0x1dbc3b58b09097e 0x171c0af85390ec6 0x1dcc29583d1088e 0xe7c31b41879226)) (q (w 0x1a5c1a8866506c6 0x14e43b7855f058a 0x14ac1e884470b8e 0x23ca148c9130ee6) (w 0xa44233843300fe 0x11dc3ba87670582 0x19c48987730506 0x1a4428886888523))) (q (q (w 0x12fc16284a90276 0xa443b58b09030e 0x5f4039807d0e2a 0x14e42aa844b051e) (w 0xf4422385c702be 0x14ac3bb80890ece 0x1d9414184770eea 0x244c3b980010db6)) (q (w 0x22648987730b1a 0xf4439a825f14e9 0x202440c84010b8e 0x14e4295855f0d1e) (w 0x1d1c0ac80010db6 0x111c3bb85c70112 0x4ee19789130ee6 0x6b400e80490139))))))))) (q (q (q (q (q (q (q (q (w 0x5642aa8081037e 0x4ec3b480890e8e 0xea024c0010db6 0x185c336880b0312) (w 0x26dc35c86b10b4e 0x48432282650df6 0xf7c362876101d2 0x1dac01188ad0142)) (q (w 0x7423a80670e2a 0x17040be807300fa 0x1d9c23b87650eea 0x1dbc09d87690092) (w 0x1dcc3bb85390ec6 0x1b6c04487471226 0x189c1e740238002 0x1d8420e8769088e))) (q (q (w 0x1dd4310856d0b82 0x1f423b801d0e2a 0x1dcc3bb85390102 0x1b6c01184671226) (w 0x158c04487470002 0x436d80890e8e 0x120425688d68003 0x11c2011c1590002)) (q (w 0x652011c0231226 0x8c3b0803b88f2 0x235456140018002 0x173c1974023830a) (w 0x2312024c9130ee6 0x226489877301ae 0x17e37d810d00bd 0x244c3b98a8b08bd)))) (q (q (q (w 0xf4436d854910ae 0x14ac3b384470422 0x40423b87750ada 0x35e48987730eca) (w 0xc4208cc28f0231 0x2a3415e876b0302 0x1914359888f0692 0x14ec03e871500ce)) (q (w 0x1d9c02480010eda 0x1d9408084770eea 0x231404489130ee6 0xf3a09dc9130ee6) (w 0x1bec38a864b073e 0xf4436d854900fa 0x4ec3b484470422 0x1dd4295856d0112))) (q (q (w 0x14ec080876708ee 0x244c3b980010eda 0x123a044c7650092 0xe7c03f82df0586) (w 0x1c5415e89a1003e 0x111c024807300fa 0x1dcc3b282830ece 0x29438a41019226)) (q (w 0x4ee36d80890eee 0x1a5c33286270bd9 0x14ac223853b0abe 0x244c3b984770eea) (w 0x5f63b282830ece 0x4ec0be846d0bb9 0x1dcc36d82830ece 0x124000876d1226))))) (q (q (q (q (w 0x4ee04487770eca 0x154404183fd11f9 0x1da408c813a82fb 0x1a1c248845e8233) (w 0x1d9418b83430a52 0x1dca09dc9130ee6 0x1dda0c0c913118a 0x60408c8089034e)) (q (w 0x46404487770276 0x1d940c0828308ee 0x1d1a044c9130ee6 0xb7a08cc7650ef2) (w 0x1fe4d082bd00fe 0x244c3b9820f0231 0x1ab409d87768233 0x1fc1cf89b714ae))) (q (q (w 0x1c5400f89a10c16 0x1d9c000811900fa 0xd5c23b87750a56 0x244c3b987650112) (w 0x1fe4898773118a 0x1ddc04485271089 0x35e03f876901ae 0xdb41d0807b055d)) (q (w 0x3e41e985ed05fa 0x2bb41e8877680f7 0x12403981f1058a 0x1d9c1a8851f0a32) (w 0xd5c23b87750a56 0x1da422387650112 0x466489877300fe 0x1c54332865500f5)))) (q (q (q (w 0x4644d780d70d2e 0x2cac18a89810986 0x1dbc0a982590ed6 0x124000876d0a76) (w 0x14ac3b3852306a2 0x2241ab84770eea 0x1fc3b484470eca 0x22203dc9130ee6)) (q (w 0x40446240d79126 0x1dcc03f876901ae 0x2cac2af40d79226 0x1ec44882590d1e) (w 0x43b6853b01ae 0x1dd429585230092 0x1d94044835708ee 0x1dcc03f8769088e))) (q (q (w 0x244c3b9845f1226 0x103417f85868093 0x9405e407b874a 0x1b6c07480f701de) (w 0x1dcc22384210822 0x9631383d31226 0xe9c37d844d07f5 0x1b6c32880f30842)) (q (w 0x1dd40248761004a 0x244c3b9836708ee 0x244c2648772804b 0xd9c22d876480ff) (w 0x1db423687471656 0x1fc48987730002 0x94331888f0abe 0xd9c23b87750a56)))))) (q (q (q (q (q (w 0x111c000876d0a76 0x1a62012c9130ee6 0x1d9203fc5e503a6 0x2263b3806d80da) (w 0x960248761004a 0x2f6024806d0ec1 0x1d9c1e8807f0eed 0xcc420883c9017a)) (q (w 0xe9c22380e9082e 0x43c37d81350eea 0x1243b080250e2a 0x244c3b986970cca) (w 0x1fc248865080ff 0x9438a81151226 0x17a03fc0490ec2 0x15a4328405f80fa))) (q (q (w 0xda428683050eee 0x1d430282af05d2 0x14ec3b1876f02ae 0x1243b080010eda) (w 0x20244898773088e 0xe9403f868f1032 0x1c5402f86db0742 0x4d43ba83a7004a)) (q (w 0x1ddc2a882a880bf 0x1bec02f83c907a2 0x1c540248761074e 0x17e09a8775004a) (w 0x73c2b588d90cf5 0x15442f2881d0d32 0x1d841e483d10eee 0x202c01287150092)))) (q (q (q (w 0x1dd4295807f0d22 0x17c4898773026a 0x1bec07e86da817b 0x17942b482a9095e) (w 0x35e02487610aa2 0x162c11681dd0171 0x1dbc18c856d00f6 0x43b6853b0ec6)) (q (w 0x1a4440580250092 0x14ac34788191012 0x199420681350eea 0x244c3b984470d2e) (w 0x1b141df80cc81ef 0x1b6c07e81070df6 0x186417b8765014a 0x15442f2855301ae))) (q (q (w 0x103419880f70eee 0x111c02f80bd0822 0x1c5413a89130ee6 0x19940248761004a) (w 0x10da012c07f0d2e 0x94044405f92c6 0x15a012c0490ec2 0x119c2224057806a)) (q (w 0x11b43a38b2b00ff 0x4d43ba852b0abe 0x1db4012853b088e 0x1d8448987730002) (w 0x1fc3b040258092 0x11b43a38b2b0092 0x244c3b980010eda 0x1ddc2e580ba80ff))))) (q (q (q (q (w 0x1d9c02487610aa2 0x22601287690aae 0x162440e850d15d5 0x13f403b84a5033a) (w 0x88440588090db6 0x1a44347812b0672 0x157c2b4825513ee 0x124405d82ad0eee)) (q (w 0x14ec0f381d50e2a 0x1dd429580010eda 0x1d842fd877304ae 0x1fc3b280890092) (w 0x11f448980250ed2 0x1e403fc0250ed2 0xbdc0dd876480f3 0xfa413b85b909a6))) (q (q (w 0x1ddc12a807f0ece 0x1243b085fb00f2 0x200a012c0250ed2 0xfb417b8529067e) (w 0x1d9203cc5e706f6 0x1dd42e0877702ca 0x94489877304ae 0x1d9203fc0490ec2)) (q (w 0x106c2dc84d30a52 0x17043bb827700fe 0x1d8412b87750b7e 0x244c3b980250092) (w 0x942df8a5c80ff 0x124454b408980fe 0x12ec46a40a5856a 0xbdc05284f90b6a)))) (q (q (q (w 0x1d941f3808907da 0x40ea89f7123e 0x95419c82770aa2 0x1dd42df85c10eee) (w 0x244c3b9802504ae 0x1243b0812500fe 0x1e43b2400188fa 0x17043bb82550002)) (q (w 0x244c3b982570eea 0x942df80490ec2 0x1dd403684768003 0x9400087690b9a) (w 0x244c3b980490ec2 0x9611e859a8003 0x2024c72d0001 0x82c000406d8f32))) (q (q (w 0x1a6c1b780d880f3 0x1ecc2e387c10b7e 0xef43d0407f84ae 0x17a42d283931426) (w 0x1ecc2e387c100fe 0x11e4227407f84ae 0xd2451940898692 0x12444ae8a13061a)) (q (w 0x112c23e81d5132a 0x17043e085bf04aa 0x1fc3df85cd0f66 0x29404487b6814b) (w 0x17042e687c10f66 0x1df203fc07f0f7e 0x203fc07f093e 0x5e431840898492))))))) (q (q (q (q (q (q (w 0x29452987f0814b 0x1bfc1d387ae814b 0x2f626682228177 0x145a066c0a90f49) (w 0x76c3a540d78126 0x7ac04787fa81b3 0x20c40ed829b0542 0x140c40640f78a96)) (q (w 0x88412380bb0a8e 0x2ee1e887af0b86 0xe72055c3e50155 0x640974101926e) (w 0x130200cc1470ffa 0x25c42168297075a 0x17ec23e81d50922 0xeac30041078692))) (q (q (w 0x49618784c08233 0x1eda083c257020d 0x209ac53d0a76 0x16403c413b93da) (w 0x9dc2f282aa80f3 0x59650d800082af 0x34c06881d5146d 0x119c316821304d6)) (q (w 0x97c0d4857302ee 0x88411a8227094a 0x203c2f084c3092e 0x14e4147883b0d42) (w 0x14ac1c580870b8e 0x60607e80b70ada 0x4a080c1010195 0x1a3c14f86431122)))) (q (q (q (w 0x157c17d8235044e 0x10c423488ab1152 0x14e43c887b70f6a 0xf442b6852b0b8e) (w 0xa8a009c3d5079a 0x28fa00cc9cd0032 0x89c347825f053e 0x10c400c82fb046a)) (q (w 0x1c8445588a90abe 0x1e42d887190e46 0x4040098557139a 0x14e40ea84910b8a) (w 0x14ac1c580870b8e 0xf341eb80fd0ada 0x23d2009c3d10146 0x60400980198426))) (q (q (w 0x4e2d18001020e 0x1c0200cc5a30031 0x1e64e688e7048e 0x28e37a82470ff9) (w 0x273403c810f0e01 0xf4400c81d50146 0x43c473401987ae 0x11a42b94079848e)) (q (w 0x28e38387090e0a 0x203c2f081a9046d 0x15b40798a2b1076 0x16c439282428303) (w 0x171408080a300f2 0x60400081d50922 0x14e42e3838b0a56 0xafc3914187851e))))) (q (q (q (q (w 0x1c942b98b2308da 0x2bc20c4c0010e26 0x1e40e388250482 0x90a0cec275048e) (w 0x1c1c37c846d0e12 0x414782bf033a 0x67405141a78a56 0x6040c481a70002)) (q (w 0xe2c14785390a56 0x28844aa40a38b8e 0x9d40ed8079104a 0x1c14237857280f3) (w 0x1e6403c87090df2 0x6240d380a30a8a 0x4c00c8181030e 0x14e400081db051e))) (q (q (w 0x4e295838b0b8e 0x91c10987fd0e99 0x76c49d40199436 0x6437f839f00f3) (w 0x4e0008013074e 0x663d788bd0149 0x1bc2009c0010026 0x171459740a382f2)) (q (w 0x1b52052c4670db2 0x1b820c0c6e3139a 0x61e00086d31436 0x6061eb83d10301) (w 0x2064332807b0be5 0x1a3c34b80b91016 0x157c11a82270d22 0x171c29c83851152)))) (q (q (q (w 0x2e61d3856d0a56 0x2e43718a390dc1 0xafc0808b270313 0x1bac048828f090a) (w 0x4060008181030e 0x60408080a50311 0x414786eb030e 0x5342fc40a58122)) (q (w 0x2474030809a8203 0x1e64080406181d2 0x155c040898b09b2 0xb2423686068203) (w 0x18a4316821504d6 0x223c30f81770abe 0x125c0d48191131e 0x1a8412f82170cc6))) (q (q (w 0x1784208883b101e 0x171c29c8001051e 0x1fe20a6c56d0a56 0x294080814d054e) (w 0x268437f414d8002 0xe9c42b809b023e 0x49c030814d073e 0x405281011182)) (q (w 0x4544b240618b46 0x41c00080a500c2 0x49e1d386fe80c3 0xd640a6c12d09f1) (w 0x1e844d0881f024a 0x13cc05d41818ca6 0x14ac29c83850a8e 0x26140c040bb8442)))))) (q (q (q (q (q (w 0x7dc3cc81db03e6 0xa7414a87a112a2 0x220c12282a10176 0x4040ed80e9011e) (w 0x294030896900e6 0x4e00080130146 0xd6409289850299 0x2b4c150829d0f32)) (q (w 0x26844a8881f12d2 0x76c32987a304de 0x164109875080c3 0x29637281db11ca) (w 0xaf40388b2515b5 0x28d411087a31362 0x155c2aa87b30712 0x40ed80a50a32))) (q (q (w 0x4c3e680610dca 0x2522009c001020e 0x186152886f08b2 0x12140cf801b00a9) (w 0x2961a684fb09f2 0x4bc047830b0f45 0x1abc28f839b014a 0x16414e84d50366)) (q (w 0x37403082470f32 0x1cb44f6895b12ae 0x1f3c2a882770bca 0x49c350405983b6) (w 0x14ac2e6830b0ff2 0x3a40bc808f0102 0x2ec052812e8177 0x37428f856b0736)))) (q (q (q (w 0x27b44ad86af0792 0x8840ed85e50e5a 0x20941228873048e 0x6d40d981550472) (w 0x12ac0bb40a58f32 0xc74265867f0c36 0x142c2b7845108a6 0x2244181858b0ae2)) (q (w 0xe9c348868f1016 0x1a4c29585cd0abe 0x1fd4202870f0fc6 0x2943f6879f160e) (w 0x21cc0d1898902aa 0x1640ed81530f32 0x29612282470442 0x87c24881470439))) (q (q (w 0x76c4ab807d0de6 0x265c07786768177 0x1f0405d88c10e56 0x7d429b855700e6) (w 0x17bc29585cd074e 0x1fd4202870f10e6 0x91c12280a512ae 0x16602c81db0442)) (q (w 0x41c02c815111b9 0x17940308956814b 0x4c02c80a504ee 0x266400081db020e) (w 0x2bfc009c00103b6 0x1a3456a812e80b3 0x18840ac802905b2 0x216c2c88133069a))))) (q (q (q (q (w 0x209425c80590922 0x9b42f8810710e6 0x9cc3e4827304ea 0x184437805880c3) (w 0x10943d940618be2 0x2ee0e382a4814b 0x162066c0cd0f69 0x1843e481c709be)) (q (w 0x1861d2816680b3 0x4060bb862d04d5 0xdaa071c3f701c5 0xa1c4c4412591a2) (w 0x4ce1398988824f 0xe9c36a810f0da5 0x3a420a841707a6 0x59e1cc80c6829b))) (q (q (w 0x2d12094c3490251 0x7ac00041778796 0xfc14580e482f3 0x31c01989ca81cb) (w 0xe8c070418181ca 0x294c3bd40e18796 0x62607d897e830f 0x192a0c8c2bd0c81)) (q (w 0x744001419d8782 0x69e12380008347 0x20d6c33d0479 0xffc07341bb91ca) (w 0x71e28f836081cf 0x267a0e8c4791555 0x11e42e841d38576 0x79e24d800083bb)))) (q (q (q (w 0x210a037c06f0001 0x246c00041eb87fa 0x8562f8824c83e7 0x210ec2510001) (w 0x7b400041418282 0x7f60fe800083db 0x210fc7fb0001 0x1a40004223848a)) (q (w 0x7be0f7800080d3 0x2113c7fd0001 0x194000406b80d6 0x1c6038800080cb) (w 0x20a3c1470001 0x52400041db83b6 0x8b641080008293 0x211bc23f0001))) (q (q (w 0x256c00042399186 0x8fe4a98000847b 0x2120c9a70001 0x1f4c0004243917e) (w 0x91e3f38000848b 0x2124c98b0001 0x78448f424d9246 0x9464e7800083c3)) (q (w 0x212ac9190001 0x1b5c00042599046 0x9b64e2800084d7 0x2145c9690001) (w 0x259c0004291954a 0xa5e4c68000852b 0x214eca390001 0x22f400042a1912a)))))))) (q (q (q (q (q (q (w 0xab64bd80008553 0x215cc2f50001 0x293c00042c1887a 0xb1e4c78000858b) (w 0x2164c9e10001 0x32c00042d99396 0xba646f80008197 0x217ac8710001)) (q (w 0x282c00042f991d2 0x9be137800085ff 0x2056c0ad0001 0xca4000430d865a) (w 0x5860b08000861f 0x2188c55b0001 0xafc00043138846 0xc5e34e8000857f))) (q (q (w 0x218cc5f90001 0x364000431b9366 0x3de07b800081b3 0x2051c0a30001) (w 0x35c00040198032 0x6060c0800081af 0x2c62000c0790001 0x1eca03cc12b0692)) (q (w 0x20a4521431d820e 0xb62194c5c10a72 0x8da196c237125e 0x118a0c0c18101ca) (w 0xcbe2e183a70826 0xcd219fc89d0ddd 0xcd62cf83a90766 0x16ca088c1110855)))) (q (q (q (w 0xd862a7857d07e6 0x281a16bc2d706f1 0x1dea1b1c3b30752 0x146c0f64369866a) (w 0x33e0b380ce86df 0xadc25984850881 0x2ee2f280ba82cf 0xade242812d05cd)) (q (w 0x1ef21bcca530ef9 0x218c3de437b9252 0x1efc55787bc8723 0xe7654487bc8737) (w 0xe443de805b06f1 0x169c02a86ca8747 0x8e401c82210016 0x23c04980d503e6))) (q (q (w 0x13b4277826b00e6 0x1ae430b85650ace 0x3dc3be82650ffe 0x230407483910e9e) (w 0x20f43db853f01a2 0x1ecc1ce87c10b86 0x152c1d1839b06f6 0xc4c3d040398f7a)) (q (w 0x4543be839100b6 0xe438e87bd0a96 0x16e1c8805a8073 0xde402d80390515) (w 0x21bc08c40398f7a 0x24e08e816080b7 0xf1a06ac01f0cb5 0x35419c81d3060e))))) (q (q (q (q (w 0x135c50f40f786b2 0xd6406a80f700c6 0x46619082f681ef 0x46207bcaff01ed) (w 0x123442382e30612 0x7c1ac85230576 0x12f408c411d81aa 0x3dc242852305c6)) (q (w 0xd6406a801f0576 0xe5c14840f7823a 0xe041ac80d501ee 0x3de0028a8c81ab) (w 0xc1c19b82f706b2 0x121415d82e305ba 0xd640068a8c8233 0x138c22286dc823b))) (q (q (w 0x156424280d5040a 0x217c07b41618416 0x74e32e848501ef 0x16ba0f9c4a107b1) (w 0x1fcc07e832f07ae 0x1bbc3f887cb0e1a 0x1384274856106c2 0x29e4224833111fa)) (q (w 0x1400682b705ce 0x245424280d50576 0x10e43c44005866a 0x168c0d7820312ee) (w 0x1a8a0d7ca2d090a 0x6bc0a88207127e 0xf1c51681670a4a 0xaec19a83230726)))) (q (q (q (w 0xddc1ba84890dde 0x3541688323000a 0xb52002c1610232 0x141a0b0c2eb0bb2) (w 0x4640b3c2d503a6 0x47417b41af800a 0x4640b081af059e 0x34562411d800a)) (q (w 0x144c0b3411d823a 0x46415d811d167e 0x148c59c4005800a 0x121415d800506ba) (w 0xada08cc38f000b 0x1408c83b101ee 0x34a002c4850576 0x17043e740f78426))) (q (q (w 0x17343fa41198f9a 0xc3a08cc1190b8e 0xbda002c485000a 0x3dc217411d86b2) (w 0x5862f28a4681ef 0x2e20b3c5090b69 0x178c54340b987a2 0xa840188a0e835f)) (q (w 0x81e1eb849c83a7 0xa5a132c3bf1489 0xc6a135c06903b6 0xaa4370429180d6) (w 0x1b74102855901ee 0xa5e05486e081ef 0x9dc02c855d0ddd 0x119c0f48b2e8543)))))) (q (q (q (q (q (w 0xade1c2891703d3 0x1ba215dc0210811 0x7c40ac837f0b02 0xd5c0f482bb02a6) (w 0x75415b86e30aae 0x1ffc35980950dce 0x1b5408386e507ae 0x1bc42e0825f04ea)) (q (w 0x9dc37985390542 0x138c14e86e283d3 0x7a406984bf070a 0xf5c3ff86b3111e) (w 0x14e42e081070dca 0x9dc379825f0dde 0xa8437882750daa 0x1b620f4c8310dce))) (q (q (w 0xe142af8467075a 0x16fc37786f10a62 0xade37386f30a82 0xadc167c1070dc9) (w 0x16ec359888f0bee 0xade2df86f10de6 0x54c0f889a508a5 0x1acc57f80950576)) (q (w 0x1b941eb87ff0026 0xd5c2ab85bf066a 0x1bbc59785390dc6 0x21cc14c82b70bee) (w 0xa8437881e904be 0x9dc37982750daa 0xaee37386e90862 0x11e40e884e505b9)))) (q (q (q (w 0x212c15e82d103e2 0xadc37183570576 0x21cc12f81e90532 0xa8413a86d504ee) (w 0x34a0e8c6e1000a 0x74407b40cb8196 0x1ebc2e7877a83d3 0xe4009877c8533)) (q (w 0x4b416f42a1851e 0x5ce0b980d2856f 0x34a15dc1a703dd 0x143d641498292) (w 0x7c040809c85d7 0xc3e04082488613 0xa8615080650611 0xc261c283d1122d))) (q (q (w 0x1eb218dc52102f1 0x170c2f0432384de 0x4c19143398ada 0xc5a191ca5303b6) (w 0xc5e1b2835f0022 0xd7600989130f59 0xc9412a850705d9 0xa841b383170022)) (q (w 0x4cc06c81a70112 0x76c191835d00da 0x4cc09582e88267 0x4cc00988648267) (w 0xf5c197413394a6 0x260318008834f 0xa8611983a70605 0x13e20b7c16f01a5))))) (q (q (q (w 0x147418f42e9860e 0x143a169c3f905a6 0x116448586231552 0x153413b85b50afa) (w 0xbb623c85e5099a 0x76c0fb8155046d 0xc400b80508607 0xc0c4a581f70366)) (q (w 0x5e412182370a12 0x90417c86bf1102 0xc1e2a885a303b6 0xfc0d5825500a1) (w 0xb240fe803105b2 0xa242a881db03ee 0xffc27f80c885b3 0x1aec16c8b1a8193))) (q (q (w 0x3e40858307116a 0x1b8216cc0e90206 0x226c54a43078c16 0x1aec37085e30932) (w 0x3a418386d301fe 0x15a183c2d90dca 0xf8c1f68acd068a 0x5740da81b3034a)) (q (w 0x15440ed81ff1292 0x15c143899080af 0x15e369855103b6 0x5ec10e8033019d) (w 0xc41a780528067 0x67c6e50036 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14765695028),(1,936845490254913678),(2,1876181),(4,123709353599129),(9,12953002036),(12,138551418126388),(17,9408879933364702134444),(18,77380587633867227389354177),(22,386578382959305066761281567924922548912145),(23,140204712976577),(25,52291945368091361583177780),(27,8301958159064443887764),(28,117658012811350),(29,17114652865),(30,34897165353580491001487520691349085308468526243902),(32,67103020796430335752749201),(34,16979599447),(35,14161526950),(36,140200685862964),(38,4686035998006323879967),(39,959371185375977620),(43,347126234128194206101455087597121161101336),(44,139654956851321),(45,9445840977704414331068),(47,122060220645529),(48,2576175538225075449395465035399212),(50,10268876852),(52,117108257234996),(53,10537312308),(54,106115557081140),(55,117108525670452),(56,14295408692),(58,103367511432038939214684179),(60,1013418780762775688),(61,63145469524914422841368397206182887501),(63,117656402206806),(68,139101174472756),(69,1843241),(72,548888),(73,123708011438132),(74,3449191),(76,16040312975),(81,138546787024920),(82,1139533865389334624),(84,139102516093015),(85,9224385467181551575197),(86,127006345076788),(87,141304223694912),(88,702640713217089569),(92,172884214037704915515739414656665107464221),(93,1148524020603781295),(94,1148544913673797791),(100,631416825509016589837861552268),(101,125906698272808),(102,1139536064412590180),(103,48362825746851179271028760),(105,1376296),(106,15369674905),(107,959350843404001332),(108,117108995465268),(109,127008023134361),(112,2596440612436493993450895095078934),(113,77077101530108795473338518),(114,77077212143019243320066193),(115,77076658808251026444042385),(117,8377207144781434183276034200887318),(123,105563317805080),(128,32038895686787773401235486),(131,1843393),(136,9445746397714998091933),(137,262470492037476332793191841836),(139,123705729687700),(140,1144052858850648185),(141,8301967182756440096913),(142,117112150016204),(145,1153045213960446097),(146,2596388618048186536256527420096534),(147,140203236147375),(148,9445777924561254482056),(150,1786065),(153,12953264180),(154,126458199482487),(155,140204712845519),(156,9371954918371362455710),(157,140202632290356),(160,95119098552372),(163,11342749748),(164,125905154768936),(166,479149643515923986301965296052444880044056),(167,314474552489441284032781615133),(168,17047003262),(171,140200685994144),(176,9408965512751597732015),(177,2596457951153051749317209468674073),(178,117110941655092),(179,9445881521099734106284),(180,108203214755541699262930991),(183,1044926384022028328),(185,1044931881580167208),(186,140204712976574),(187,103367511445551387431854102),(188,103366039601204),(190,140202162692255),(192,5172564142671518223299024740556852),(193,1148541614802854033),(194,12483674284),(195,16711843904),(196,702640711069343769),(197,314474553264218049226603929629),(198,8458079279276121550873565743300653),(199,959354692097482902),(200,1044961571750191240),(202,140203303690433),(206,16980287645),(207,138554371768461),(209,936850987813052558),(211,314474552489378214395135647773),(214,9335115464621499588753),(215,140202833731774),(216,2596457949944125916191783693582358),(219,9445881522749001416924),(220,123709823656095),(221,12617924660),(223,123709487833241),(225,1148538315798208669),(227,138003005079700),(232,106115691118616),(233,77076658673142487732854836),(236,1044949475913834641),(237,1466420),(238,140203236532400),(240,1135011021691519029),(242,881448370804924729788666912789),(243,1013428127953821748),(244,105013561991192),(245,9445881518898629935263),(246,97867541938228),(247,103365100077108),(249,1144052856703164537),(250,12752044182),(254,11611119668),(259,115457138711701986201788447),(266,139102986444973),(269,117108257243272),(271,135252682129460),(273,106115557072948),(275,103365435695156),(276,4685909879623765975069),(278,16846069812),(283,103915527053364),(284,11007066164),(285,106115557081245),(286,140200685781044),(287,12617588788),(288,140198404104244),(289,97868145918004),(290,139100905914420),(291,140199276494900),(292,135251675496500),(293,77077581316609641717039261),(294,97867273543732),(296,9150553440590747828254),(297,711647910324084761),(298,97866468106292),(299,16980385985),(300,959364588843016244),(301,63140905975324750946952262498361131036),(302,940873120095352198417305010221),(305,14905541226988472623148),(306,64382863906313925882445969),(309,117108257243188),(310,8117414157133615890484),(311,959370086669557812),(312,140200686117036),(316,140204712960220),(319,12819202207),(321,14430150809),(325,10738671668),(326,1117009262330716185),(328,11342684212),(329,871548477895258300936769216537),(330,9482765981703577215028),(331,1139494276729331736),(332,1135023667215868025),(334,14430150708),(335,314470321470415540720478142508),(336,114852675792881974801506333),(339,14295441558),(340,14295572532),(342,87971199066164),(343,32040334654438657617354770),(344,9445795929614452318384),(347,119860056588424),(348,139098758258740),(349,869284898573287476),(351,15504023604),(352,140198873841716),(354,1144049555349864500),(355,127006344921140),(356,684629060466475032),(357,108203214755541699263078479),(359,106113073414168),(361,9408884439713444389057),(363,609137834401373061459521863817),(364,77077506939591417754034200),(365,8264708851354975846424),(368,1044943978355630216),(372,9445804952207809421488),(373,16644874360),(374,1148544913606451296),(375,127558449938628),(377,9150166094738910617687),(378,9408699758039968940084),(379,14631420108),(380,5756073271013090246684),(381,316950433490394291414177030221),(382,106390194929471083827011616),(383,783716505653289012),(385,9076653872109491298356),(386,115457138711704185628008527),(387,631418939136920979696714522648),(388,38388007003775639711572030),(389,76170591758968490734878868),(390,6567730009707427373108),(391,1108003717578432564),(392,1107991071516950580),(393,1108002616993062964),(394,13208413748962578186278),(396,103365100118068),(397,138001326964788),(398,117660696969302),(403,118210453455007),(404,314474553374984090860693209176),(405,9445795937860856701104),(406,5172559195142638352926123196817460),(407,314474552489441279634735104029),(409,3925388515712633758514657782762701783212589121),(410,15101255893),(412,2576175540340474259280834415018016),(413,9150598490336890331256),(415,1116998270905679925),(417,140202833854684),(432,1153061708313092311),(433,8302030245798761463872),(436,123709488103488),(437,12617996333166656798742),(439,135800693096500),(440,12618009843414641926169),(441,103370499912668569754288150),(444,136903559659584),(446,7121298993149788815517),(448,14295908505),(458,1148539965200146604),(460,121508518412443),(474,1139532216055480416),(476,116556890579009),(477,123709488275615),(481,1135030266232471759),(482,7121127828872801714200),(493,103367511418528140332621849),(496,140204712829133),(501,140752857964720),(506,1108005919286091926),(513,1008889887535661109),(515,8377209640307959279845652187250775),(524,123705259655192),(527,16980582625),(531,1148557009710989532),(535,1116998271979683864),(538,15436906723),(543,1427417853497886287820331148575534319357132822),(554,118208238657684),(556,140203236270257),(560,68007944125088694497583240),(561,14020097521897922011165),(562,140203236532443),(569,5829873724570430832665),(575,116561118437429),(577,2150170653798176453410861072367660),(585,16712015912),(591,117655865049153),(593,21104030033899525819792412863057076249),(600,127557644689544),(607,113643749955258444944179241),(611,1153049061714428077),(616,633901471001080129457650786476),(622,1144045712428351662),(633,14295441501),(639,121510330744989),(640,14765695141),(642,21270183528423902203044975291021099040),(643,1135030266232430748),(644,17114325164),(647,1008926177124515936),(673,127558449668232),(675,2576175539736011340464121482543136),(676,309521886338924840862033125405),(681,140201625657503),(698,119861197504711),(700,871548477969045276132095811609),(701,8264852992934283845665),(706,9445881489758954430617),(714,105015374389413),(716,1040429382202810518),(718,3833689889643356141197864492261408),(719,14765711573),(726,115457138711697587953852447),(741,1908961),(746,38388006895680449608409117),(749,77078282337941882249027756),(751,9150598491986426708088),(757,959354692097482888),(759,1107991623152009382),(762,16711950505),(769,32039854998555396720312336),(772,1153061707239014572),(774,124826092412252981700476978),(777,3547417),(778,3547421),(780,9445881518898898518175),(786,1153061709118496958),(789,127557644714120),(791,128107467620551),(793,2039848),(794,14295490713),(798,3318097),(799,129661795582611912733114394),(802,14093884498192089227295),(803,127006546428054),(805,14765695133),(810,3514711),(818,3514721),(819,1117012568181407864),(822,3416421),(823,3449189),(824,14765695186),(835,9408974512256620175567),(842,139654620700759),(844,1153061709118423233),(845,1153061709319733421),(849,140199679328406),(854,314474553190408551085539557407),(865,14093884498193632993367),(904,314474552120375782775898505247),(915,123705729687688),(920,1148555359436914878),(924,13134545706772720951337),(928,9445872504002324045969),(930,136354877857879),(963,77380550686333686760472748),(967,122060220833945),(971,2040037),(996,139101174472878),(1006,77380661402821424854696095),(1019,8265105220903373578304),(1020,1008923978503233625),(1027,140202162692303),(1028,3383639),(1029,3416445),(1031,21270183535851542844599138460688384032),(1032,2596457951153199336783898911285280),(1033,1071984270166614182),(1036,3383679),(1042,12953534641),(1043,108203214782563847118823494),(1045,1148557007965921468),(1047,9150310206077084893214),(1053,21270224100671354684636769964616515616),(1054,2040039),(1056,117111948624017),(1066,8486529217774857560160),(1067,84122639171612),(1072,2040040),(1074,1116976830227611700),(1076,8265145769249180598430),(1081,12953575596),(1084,140200686010518),(1088,86321931657268),(1090,16980123808),(1091,140750441676957),(1096,3383655),(1097,14161330326),(1107,9445881522749001294014),(1108,38388007003775639376035900),(1112,10738704537),(1114,711652310518341665),(1116,631425590922509368908993396908),(1117,1148555359906676908),(1123,1126035161941164219),(1127,1153052362061512877),(1130,140204578291884),(1143,9445881522749001547966),(1147,1040437078246555688),(1157,1153052362061488304),(1158,113260906135695),(1159,121508518396059),(1160,2040054),(1161,249),(1163,38388007003775639510253630),(1168,2150128559605231334346751075393563),(1172,2040033),(1173,16712007905),(1174,1144019871287582878),(1177,107901352330105554903859260),(1178,16711950551),(1180,9445881518900173586611),(1186,1153045213557817503),(1188,126455716839591),(1195,140200686010534),(1198,1153061707910340784),(1199,1153049059767722065),(1210,107598678076772488547999780),(1217,9371810785588952809630),(1219,124524082331790108523298904),(1230,135803981529241),(1232,14765695129),(1233,136349642825769),(1237,9335169515514951745656),(1238,16712007895),(1249,77380661420849021262151879),(1267,9298167942076524232860),(1269,1908776),(1279,990910129817288852),(1283,981897982156210240),(1284,1135012667871666273),(1290,1153027620096835759),(1292,9445872482560639369390),(1294,1044962121573073032),(1295,136354073288824),(1298,14295400541),(1301,2576175539736011340464119670374431),(1309,1108003719927685279),(1313,115457138711705835902189662),(1317,7674633752569565028492),(1318,77075994671426125643939976),(1321,2040001),(1322,15503843494),(1324,127006345150630),(1334,2251609936497299083896645445173292),(1337,52896666541324006669254792),(1342,1108003720128938134),(1345,37222603058978762911321896711393214600),(1348,2089209),(1366,2040023),(1371,1044962121103302792),(1376,1108007568822427798),(1379,117108727029896),(1380,127558449922184),(1381,711647912471830561),(1382,981897982155882520),(1395,139102919499972),(1399,12953297049),(1403,1148557009710751933),(1408,1153060607593136285),(1417,8264843959344669401113),(1419,1117015859333079065),(1421,702645111263600673),(1431,8486529178192438960152),(1437,8117526762517664342161),(1440,139103053717710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f446a80431599 0x21401b83e91176 0xb2401980cf0132 0xb6437280e900ae) (w 0x3d435d80ed0da6 0x89a01bc3070daa 0xb2417a80438606 0x3b401b86d30aa2)) (q (w 0xab201bc3070daa 0x1bfa02bc03701d2 0x25c52681f10606 0x51c154801d0632) (w 0x154407481db00ca 0x3fc07686be803b 0xdc1208057003a 0x9240ae82c0803b))) (q (q (w 0x26615686be80af 0x90407480ff01da 0x22c437a40cf806e 0x35c36441a58482) (w 0x3d442b80a1055a 0x3a406781a50367 0x154400e8057006e 0x1bd4144821e803b)) (q (w 0x7407d80f10aa2 0xdc0fe8246806f 0xfc00d8050806f 0x7dc018894902ba) (w 0x10c144855103b6 0x1c0c366871f0512 0x186417b401b8aa2 0xfc42f181af0222)))) (q (q (q (w 0x3ec00d85510512 0x74082810901e2 0x79c38d404381d2 0xdc00d8043010a) (w 0x41408480f101f6 0xde074801d010e 0xfc42a885e30fb9 0xbdc05980408087)) (q (w 0x5ec37f83b30752 0x5fc48780e48083 0x144020804280a3 0x1bd40c1828907e2) (w 0x3ec00d80370312 0x74082810901e2 0xfc405e401b81d2 0x59a01bc01b003b))) (q (q (w 0x31c18d80b502f6 0x49c17f82370016 0x2142a881db1102 0x3a426684650bc6) (w 0x1b52020c0370036 0x1b4a021c0fb01da 0x6ca028c04308e6 0x10402880e901da)) (q (w 0x3fc04c4057806e 0x15c02880e905f2 0x10601b85a30082 0xcc0ed85e30c11) (w 0x3d416486bb0067 0x10c1f480e901e2 0xdc020808100a2 0x94c03580328087))))) (q (q (q (q (w 0xfa402880430daa 0x3a401b80410102 0x1c7c07886e48067 0x2040418037916a) (w 0x68c1a3850e8083 0x6042bf80df03a6 0x1e8c0e180c90e62 0x424366803100d6)) (q (w 0xdc14480e9020a 0x2b4217801b0066 0x20f414780370512 0xe62021c0330036) (w 0x21a406387310502 0xc6c13683c30016 0x49c11b825905fe 0x10c12082b91102))) (q (q (w 0x10400d80e903b6 0x3e437a400b8066 0x3b438140418206 0x21c120804105b6) (w 0x10600580330b46 0x10e58d8b130dc9 0x2e019800b0082 0x6c028801d0085)) (q (w 0x178c091871a8067 0x6c00e80f104a6 0x1b841db8b3a8083 0x1aec0ff815b046e) (w 0x1bbc36a80f503d2 0x3a40ed801d0082 0x6c005883d0aa2 0xefc370401d8066)))) (q (q (q (w 0x1aec073832d159a 0x2dc37282c90216 0x10601b80e901c6 0x143c03582650f45) (w 0x41408486cd01ce 0x166407182370082 0xcc00e80370512 0x6c00580e903b6)) (q (w 0x6c03283108037 0x2e14785510016 0x1bd407f80170d7d 0x3d400b86bc8037) (w 0x3a4050801b01da 0x19408b401b80ca 0x220408b401b8036 0x3d438d401d8036))) (q (q (w 0x220404d40338d92 0xca020c0e90036 0x74020801701ae 0x6c44080e90142) (w 0xab4565857a8037 0x7600d80e900fa 0x2c436680ff0e05 0x1c1b7824905fe)) (q (w 0x3a40328097002e 0xb1200bc01d0036 0x1184063401b8a96 0x3da00ec031047e) (w 0x5c14780338422 0x1aec08486cc8083 0x41408586e48087 0x1c53981f680a3)))))) (q (q (q (q (q (w 0x7b4018827f046e 0x152c02bc24302f2 0x2dc0ed86ef0592 0x152c0358056812f) (w 0x10c04b81090f96 0x3a40ed803700a2 0xa01bc041002e 0xe0d5803f0696)) (q (w 0x1ac018825500a5 0x14542a580ab0676 0xfc00181f7008e 0x72001c1db050a) (w 0xe001823700d6 0x24a439480f10ddd 0x10407480370006 0x5c20c4003802e))) (q (q (w 0x1b4200ec0370082 0xc00e81051252 0x1b22001c0370082 0x414368801b00de) (w 0x2e00180410016 0x5c00589130ddd 0x17d40ae400b8082 0x20f42a581fb0492)) (q (w 0x6e001803703b6 0x2ac52580350ccd 0xa4428a851902ba 0x87c16381f50236) (w 0x7f413f4031869e 0x3c400d87290062 0xdc001800b003a 0x1bba001c0e90082)))) (q (q (q (w 0x104489870d01f6 0x1e8a001c0170006 0x4cc1e2400b94fa 0x6e2e382f2802f) (w 0x58200ec27b0175 0x76c2f7403184f6 0xde2a781ea806b 0xca201fc55102cd)) (q (w 0x8ac18640418a56 0x11e296818c8087 0x92028c20b0945 0x72c06940258be2) (w 0x15e0e680d280a7 0x34a035c14301a5 0x70406940978282 0x26e0ea80d28133))) (q (q (w 0x34a055c48b01a5 0x11ec06940ad890e 0x2ce0eb80d28163 0x34a05ac1c501a5) (w 0xa40694027804e 0x2de0a380d28053 0x34a05dc15501a5 0x51406940bd82b2)) (q (w 0x3260a580d2818f 0x34a010c02101a5 0x5ac06940cf82da 0x34e0b880d281bf) (w 0x34a071c15f02b9 0xa417140e58136 0x27ac01382e081cf 0xa44f582e281d3))))) (q (q (q (q (w 0x16e13b805a81db 0x3c62a8893903ed 0x24aa07ac1db04dd 0x124c4d640f98926) (w 0x3fe05d823a81f7 0x20c13a81f50546 0x1a1c16a82ee8207 0x84400c878a820b)) (q (w 0x27ac0b9410b8416 0x1f405981308223 0x34c56480a109fe 0x39415e89a1054e) (w 0x2ce01480d28143 0x61208dc3491439 0xb9202bc057016a 0x255a091c02913d6))) (q (q (w 0x1bc15d4127817a 0x50e14b86f08283 0x7ec12f85250079 0x2f4075807303ea) (w 0xf640c88090aaa 0x37a075c539130e 0xc743be414580d6 0x1e8a0a5c205028f)) (q (w 0x82c14e415581aa 0xe241c587b30f46 0x56e27f864a82b3 0x139c1b0415d900e) (w 0x294c3bf415f89e2 0x21e4047830a82c3 0x59e28f85210afa 0x1f2c52982010efd)))) (q (q (q (w 0x38c0fb416b8412 0x2a2410787ca81c7 0x5b60b581330efe 0x2820aac15510a9) (w 0x19c05e80a194aa 0x6420b8c0290162 0x2dc06c417b8052 0x5ee4f5817a82ff)) (q (w 0x86a0b8c28302e2 0x5b40b841818052 0x27ac0c8416d8f46 0x5b40ac86e48307) (w 0x1dfa0acca890f96 0x5860b087cb0026 0x5843bf8a53162d 0x12ec14d84f882c3))) (q (q (w 0x27c26e81cf0682 0x7c13988730aea 0x2042ab805f1582 0x1e8a02fc2cd05a2) (w 0xb3408a81391342 0x1dfc0b086e500be 0x19c3d1405f82b2 0x584372805f08aa)) (q (w 0x1b9404085570016 0x824014400b82c2 0x1dfc52987cb0266 0x39202fc1610dca) (w 0x11bc42a809f817a 0x27a09cc7c308ce 0x17c0c1809f8162 0x294c3e5800b0ff2))))))) (q (q (q (q (q (q (w 0x294c3e582090efe 0x1dfc0b086e50266 0x36c05e88928017 0x814005405f8102) (w 0x2040bf87f881b7 0x36c1078065013a 0x2ac43040db8016 0x19405b81ee8157)) (q (w 0x36c48987ca82b3 0x244c10887ca81b7 0x5b6372800b02c3 0x83400540db81b6) (w 0x1b9400f80da8017 0xa40b6400b8016 0x34a005c0db0016 0x36e0fa81fb0b2a))) (q (q (w 0x77c0fa80bb0309 0x9aa0b6c6a30a12 0x1c7c3d1807d0412 0x157c34788190c8a) (w 0x2c295853d0b82 0x244c3e580a50f9a 0x5ec3d1418986ce 0x68e1b3844b031b)) (q (w 0x8240d141898312 0x1f2c0c4877f0266 0x244c3e581551226 0x52411c41558896) (w 0x4e4064816e8293 0x1c7c1ef80eb08ce 0x1704295800b00fa 0x244c3e580a50f9a)))) (q (q (q (w 0x5543e280bd06ce 0x5fe0bf87a28273 0x34c1ef846701d5 0x191c13a80530e3e) (w 0x14ac005813903ea 0x1dfc3e280bd0b82 0x1f340aa817f040a 0x244c3e58367014a)) (q (w 0x82415f40eb8052 0x4e600584bf0f86 0x191438f83130f45 0x20642aa81330efe) (w 0x1f1407581390d1e 0x2943e685c102aa 0x244c3e5853d06ce 0x244c3e580eb0412))) (q (q (w 0x2f405880d281d7 0x3ac17687ce8273 0x5560b5813281d7 0x5120b5c3670319) (w 0x149c01180530052 0x8e09380bd0a4a 0x136c29280b108b9 0x15340118127017a)) (q (w 0x554075816a8047 0x27ac09c819081d7 0x8140bf41278052 0x3ac3bf89130f96) (w 0x1f2c075877f041e 0x58437240eb9226 0x36c0b7415581d6 0x290c0b4848281b7))))) (q (q (q (q (w 0x10c414f85a9104e 0x10ea0b0c56d0a7e 0x4fe29984a9027e 0x14cc11884a91266) (w 0x5ae1f9850e82d3 0x1620bfc3210561 0x626052855715ee 0x5fc19e832b0705)) (q (w 0x4dc1da882a831b 0x1e8c052818900b2 0x68e2a78af68313 0x824088c0290221) (w 0xc441281850332 0x20443c852103be 0x4c201854f0266 0xbb42a7805a8063))) (q (q (w 0x154402d40318062 0x2ec01a41a585da 0x82c01ac22300da 0x15440d280eb0dca) (w 0x4642df80310f66 0x84c37241a58312 0xc40d287b301d6 0xc62df81890232)) (q (w 0xf841da816b036d 0x2943d1854f026e 0x173c2e487cf0f9a 0xc62df80310efe) (w 0x1dea052c3af0ef5 0x294213416b87c2 0x6260358172814b 0xb9a0d2c3950136)))) (q (q (q (w 0x2920d5c9eb0042 0x153c2bb83f30d32 0x2940b582f6814b 0x68c02d40a5826e) (w 0x11403f854f014a 0x2962df80310ba6 0x68c22c82e90b41 0xd8417b84b702d6)) (q (w 0x1fc09b80a5099a 0x16fc01885d3008a 0x84c1048016814b 0x29450485cd0b8e) (w 0x25c06741378062 0x135405d80f0812f 0x1734105801881e3 0x6601880a51412))) (q (q (w 0x282200ec1e10039 0x26c2df82a504ee 0x2940188a09026e 0x282404d811082d7) (w 0x12c44f381a48223 0x189401485010322 0x66413888d513d6 0x161400e816b0222)) (q (w 0x16fc09b809b0de2 0x17342e38019002e 0x1ebc05280311412 0x5e01885cd014a) (w 0x174c3c680590231 0x5e01885c7002e 0x5c1dc82570ef5 0x5c022807f066a)))))) (q (q (q (q (q (w 0x5a018c2990033 0x1a1a022c031066a 0x814051407f8b96 0x29600c85cf0422) (w 0x2941a1807f06c5 0x64018800503e6 0x14082407f802e 0xf8c50382b50b96)) (q (w 0x114052807f07da 0x640f980170062 0x233c2ed803e8063 0x16fc1a4847903ba) (w 0x7cc01884cd002e 0x77c07140198032 0xaac04d8825133a 0x6408380168063))) (q (q (w 0x6609986e0802f 0xfe0cb819b02e5 0x3da022c0b703d9 0x3ac3d9407f8416) (w 0x38e0c4816c814b 0x9dc02d80f10475 0x41609088b081e3 0x76c05b806503d9)) (q (w 0x4463bd803308fe 0x31c25a82d702e5 0xbdc1f9835b072a 0x27ac04d895d07d6) (w 0xbda063c54f0bca 0x9f401b8619098e 0xde2a785e512ba 0x38e014808101c5)))) (q (q (q (w 0xa40b9801101d9 0x13f2076c09b13d6 0xd340138055033e 0xdc063804b025e) (w 0x17944f5809b12ba 0x4ac0948078806f 0x3b2025c9eb0052 0x82c37080e305aa)) (q (w 0x17944f5809b12ba 0x15608880130222 0xa0401480570271 0x2c405e881314b2) (w 0xb4c17b4079899a 0x242c26685e506c2 0x26c2f284cd0162 0x65403c807e818f))) (q (q (w 0x25a071c0550162 0x2964140850900ae 0x38c05881db017a 0x1ec157405780aa) (w 0xdb41b5850d06aa 0x25e3d4807302ee 0x1b9a071c081043d 0x15a076c7810266)) (q (w 0x84c00c4111841e 0x15c088877b0412 0x643c7807e8033 0x2b4064817280af) (w 0x55c02b41118042 0xd34096815f025e 0x57415e802105ce 0x643c789eb02fa))))) (q (q (q (q (w 0x76c038804480af 0x6419a801900ae 0xa7400c40458412 0xa0c03f4045808a) (w 0xa425840578032 0xfcc17b801913d6 0x55a08cc04507f2 0x12c4013815d025e)) (q (w 0x15c04d811913d6 0xbdc1fe83e90032 0x82402283f907e6 0x1f22022c019053a) (w 0x47c15140578176 0xa7c2d681128233 0x4060d481008227 0x4861cf859f0f59))) (q (q (w 0x77c0fc40fb81f6 0x3ea094c27f030a 0xcd43d640fb8402 0xd5c1cf86708257) (w 0x285207dc0fb030e 0x8404f41378132 0x3ee07d8120813f 0x5ca081c10f0205)) (q (w 0x26409441218042 0x155c081808300a6 0x7d402b82a480a7 0x266041827500af) (w 0x85425c818d1355 0x155c04d805710e6 0x15e1ab828f015e 0x27fc4d585970359)))) (q (q (q (w 0x2ec06f800d0022 0x37e013809b0f92 0xa9443981f10289 0x26c02b802701be) (w 0x4bc3d6828f015e 0x26c14780af0132 0x21cc50c4057910a 0x9c07287410176)) (q (w 0x9e04d89eb069a 0x61403589eb0241 0xc9c0fa81df0176 0x26604d808304ea) (w 0x1fcc0ab801d006d 0x26439485d5006f 0x1f2c02b87f10136 0xad40d540998e1a))) (q (q (w 0x28ec1fa8667143e 0x37e1ab85570106 0x29c180802d0c05 0x9a405f80c1060a) (w 0xcbc0c586151032 0x14fc1eb86ab0d3e 0x8cc2e184630ada 0x37c3948037005b)) (q (w 0x15c3f88099051a 0x1e6c3f280fb0fbe 0x1743e580fd0136 0x33a01bc6ef0e1a) (w 0x15e05e8139000e 0x15a01bc09f006d 0x1ac0d040578162 0x21cc10a84b90186)))))))) (q (q (q (q (q (q (q (w 0x93c0578885054a 0x1ae01b809b051e 0x155c2f280c701e1 0xe3450f84f68133) (w 0xc1441d81130986 0x27c40887df0a7e 0x26c3cd87e50faa 0x12945158231044a)) (q (w 0x15b429985c3101e 0xbac4f583d701f6 0x170c2bc865f1032 0x1ca407980990fe6) (w 0xada029c0fb00a6 0x8415e82f1059a 0x14c146809982b6 0x1bbc01b806b0fe2))) (q (q (w 0x4ac4d1833f0f96 0x842a18172806f 0x3bc0d3405393d6 0xdc14187ac80d7) (w 0xe1c2034037955a 0x2fe087837c814f 0x30e05d802101c9 0x31e4f587890f92)) (q (w 0x287c33382b505b9 0x154c2a8861905aa 0x1fc41d385470fe6 0x1ef41528221018e) (w 0x26c4f58275006e 0x143ea85350f12 0xf440a740c78e1a 0x17942f887f30fe2)))) (q (q (q (w 0x1e2438680fd018e 0xdc3de86ef070e 0x2fe06180be818f 0x26c4f58275018e) (w 0x30e4d187ad0f12 0x1e2406189a3013d 0x6e44a285de8187 0x1f2c41787ad0bf6)) (q (w 0x30e3c480d10186 0x93c1e081371601 0x9c09740c7815e 0x1eb405780c7110a) (w 0x1fca013c7890fe2 0x16fc00d82a504ee 0x103c2df895e818f 0x8cc1d381630b1e))) (q (q (w 0x92c3f940d18a66 0xaba063c01b018e 0x34438680c705fa 0xf6c03a836d0a1a) (w 0x202c404866906e2 0x1f94308860f0c26 0x1bbc079838700ee 0x26c4f5872907a6)) (q (w 0x1e243de87450fbe 0xdc061840b004e 0x4bc15e80e881a3 0x1c340a787f302ae) (w 0xf4c37780f3070e 0x1e2404d87bd0e52 0xdc061840b004e 0x31c40882ae81bf))))) (q (q (q (q (w 0xdb4161850d01be 0x1f941b883db00ea 0x1bbc079838700ee 0x26c4f5872907a6) (w 0x1e243de87450fbe 0xdc061840b004e 0x2a0a03ac0050faa 0xac19880e5121a)) (q (w 0x16fc00a895d02ae 0x2343f980c1081e 0x53c11983a70526 0xe1c03b870d00ba) (w 0x1ca41e986ef01e6 0x1e2404d89eb0f7a 0xdc061840b004e 0xa7c118825c802b))) (q (q (w 0x14cc2b686c3040e 0x1544125805a8057 0xbf401587f30bca 0x1adc00a80c70362) (w 0x195430a880b0cbe 0x1d432b864f1012 0x1e6c00287d501a2 0x1bbc079838700ee)) (q (w 0x26c4f5872907a6 0x1e243de87450fbe 0xdc061840b004e 0x1e2404d80570f5a) (w 0x26c02940159346 0x268c3c480150f96 0x2b1a00ac6ef0406 0x26c0934027822a)))) (q (q (q (w 0xdc3d68789002a 0xd641b982b680a7 0x20241c082bd06a2 0x71c01240578a82) (w 0x287c16f806705aa 0x25d415984a515ce 0x1ef402b866b0e72 0x143ea813d0a6a)) (q (w 0x1f7c00a80370f5a 0x2ada012c015003e 0x11e44d089ab066e 0x1ef41e88025003e) (w 0x9601b87ad002a 0xbc2a88af700b5 0x2bc02980250fe6 0x1eb2012c7890fe2))) (q (q (w 0xcc4315402f804e 0xa4386806b0f5a 0x14e3f989eb002a 0x14c08f85eb0f59) (w 0x54014802f0e52 0x14e282843e805f 0x133445c803f09e9 0x64401fc5e50136)) (q (w 0x27ac0148037000a 0x1e2401787ad002a 0x1c32017c0250b06 0x47c443405795de) (w 0x134c43489a080bb 0xc40b385b50b6e 0x9dc2a880370f5a 0x9a00ec01d002a)))))) (q (q (q (q (q (w 0xd4c31f4027803e 0x206416581611242 0x1aa413482671122 0x118c0c582fb0d3e) (w 0x5a41e983a700d6 0x11ac02b856d0862 0x143ea87e50f36 0x543d680270e52)) (q (w 0x1ef43f9801b0d2a 0x7c3154031806e 0x9c394806b0662 0x1f7c23c8057002a) (w 0x543d687f30062 0x9c02e801c803f 0xec2f280150f5a 0x942c1802f003e))) (q (q (w 0x1eb200ec7890816 0x7400a8073054e 0x1f40c787ac803b 0x6043d6401f821a) (w 0x74114872900fa 0x7410080150fe6 0x1340ce87f0804b 0x94386801f0e52)) (q (w 0x7400a87f30f5a 0x10d44638184803f 0x47426a82790d36 0x5d445388ef1356) (w 0xf842eb85770aa2 0xa403c8182804b 0x7e00a801f006e 0x2104283862f03b1)))) (q (q (q (w 0x9e1a689a1057a 0x1eb400e8201003d 0x7e2fd804a803b 0x27ac56482bd0f59) (w 0x743e580150052 0x5600e87cb0116 0x1b9a005c3870015 0x244c00a401d800a)) (q (w 0x6600c87b0802b 0x1dfc47b80b1014d 0x1143be402f8f06 0x9d405f40318f1a) (w 0xee1058014806f 0x12e08383690ef9 0x1b82026c1070f01 0x5202bc03b066a))) (q (q (w 0x12c42ba405d840a 0x155c53e83f50042 0xec37089eb0106 0xb425281e480cf) (w 0x1ba459784f70862 0x19bc521809f0986 0x1a7c35283311032 0x118c1d3806b01de)) (q (w 0x1bac048852f002e 0x1b7404d89eb0a72 0x19c36a83d700ba 0x11437980570dca) (w 0xec002801d002a 0xb404c86d2805b 0x1b8c01d86e10076 0x16436e402d8076))))) (q (q (q (q (w 0x1bc400a804500ba 0xb601d86e3005a 0x27ac01082bd1591 0x13f425282a08043) (w 0x53412583310da6 0xb3c03f405780b6 0x2cba02dc0150076 0x5401d807f013e)) (q (w 0x19c00286e080cf 0x27c03f40678076 0xdc36a406b802a 0x1ec36983a10056) (w 0xf442b684631152 0x1fc04d89eb0122 0x202c370801d0286 0x199434788190d22))) (q (q (w 0x5c033855f0d2e 0x16c1c2853d0a5e 0x1ac374802d002a 0x15c0ab402b8076) (w 0x26c4f585510bca 0x1b84002814300fe 0x1994348880b0076 0x5c033855f0d2e)) (q (w 0x16c1c2853d0a5e 0xde035802d002a 0x894306835302c1 0x15b4015807b03c6) (w 0x4fc01b86f307a2 0x199403586e90862 0x19b440588911032 0x1a443478697003a)))) (q (q (q (w 0x5c033855f0dc2 0x14f437580910a5e 0x16c1c2803b0286 0x54104802d002a) (w 0xae0a58014803b 0x7405880290235 0x7c3c1402d8056 0x74016801f80ba)) (q (w 0xb402f87c4805b 0x72015c01d0056 0x84075402d80be 0xa40724021803a) (w 0x1dec01bc0b1017a 0xac00e805d0042 0x7401580eb003e 0xb4415e80e6803f))) (q (q (w 0x5440b940218162 0x13a015c09b007e 0x36c0c9808f0a12 0x1534069816f158e) (w 0x2c4014878d11ee 0x35401480b10056 0x54054801d00ba 0x8c01687c08057)) (q (w 0x7400a802b0062 0xa4050402380ba 0x157c37e846700c6 0xf434f868f08c6) (w 0x14bc00b878b11ee 0x5405483850a72 0x112c00f802307a2 0x7200fc01d00ba))))))) (q (q (q (q (q (q (w 0x1df200fc01f006e 0x17400f80370042 0x11fc00a401f803a 0x7401b801f0043) (w 0x8e00e817b003f 0xae08c80ff03e9 0x7c01180550f61 0x8c010402d802a)) (q (w 0x8c00f87a68063 0x25c01586fe806f 0x202c404866508c6 0x97c348868f0d2e) (w 0x4d400b83090abe 0xf4404d8023003e 0x5400e83850a5e 0x5e0188037005a))) (q (q (w 0x5c23481110f49 0xdc00a809b0046 0x41c01840178062 0x5e00e8017014a) (w 0xc400b80590f5d 0x5400f802300aa 0x5c01187a0802f 0x741418020802f)) (q (w 0x340b9401f802e 0xa404e809b13d6 0x7c00b801d0102 0xb12006c0150412) (w 0x340a040158102 0x155c0348014802f 0x340f64015801a 0x7e0068178803b)))) (q (q (q (w 0x1ba010c00d03dd 0x340384023801a 0xb600681da8057 0x222018c00d0459) (w 0x344324037801a 0xf6006806c8077 0x90201fc00d0479 0x34121404f801a)) (q (w 0x15e006824480ab 0x94202cc00d0499 0x3409d405b801a 0x17e006825880bb) (w 0x122031c00d0515 0x340dd4049801a 0x1ae006829480cf 0xae2036c00d0539))) (q (q (w 0x34188406f801a 0x1ce006825a80e3 0x28a03ac00d01b1 0x340094079801a) (w 0x1fe00680d68027 0x592044c00d0171 0x34032408d801a 0x1a6006806880cb)) (q (w 0x24a000c00d0001 0x34099408f801a 0x25e00680b68127 0xc3a001c00d0005) (w 0x340654099801a 0x2860068148813f 0x562051c00d01e9 0x3401a40a5801a))))) (q (q (q (q (w 0x29e00680ec806b 0x1eb2006c00d01c5 0x19437040198032 0x1eb2050c0a1000a) (w 0x28400282110156 0xf405d80ce8143 0x143bd80ad0136 0x83c050809f0192)) (q (w 0xf648980050f5a 0x1dea04fc2110f59 0x1eb401e80050026 0x272002c797000a) (w 0x29201ec02900ca 0x24b40c28219041e 0x155c2d1800d0132 0x83c01e409d8066))) (q (q (w 0xf604e80330106 0xac00ec0970039 0x54377820d0107 0x168c016803d0f5a) (w 0xf424f87bc807b 0x20e0168082807b 0x5404182130db9 0xf43bd87890efa)) (q (w 0x25c01040158b46 0x25c00b40218056 0xae0098014802f 0x1ef43e5806d0519) (w 0x54049802b0dde 0x25e04687ac807b 0xe9c515822100cd 0xb407980970e1a)))) (q (q (q (w 0x1fc4298803d00b6 0x1bbc3de87cb0faa 0x1400a80930056 0xdc01680668057) (w 0x18cc00ac0150056 0xf655680148057 0xe4371820d06f1 0xf401580150ab2)) (q (w 0xb4032801c802b 0x1eb2015c143003b 0xac01cc6ef02e2 0x27ac059402b802a) (w 0x16e05d80b5007b 0xcca032c02d00be 0x1ec13180610c7a 0x131440580470cca))) (q (q (w 0x1a4434b8261092e 0x10c42af89170082 0x15b41e8854108d2 0x1e92023c52b070a) (w 0x11c38286e700ca 0x14ac1e885490122 0x11e002856d070a 0x155401681e903ed)) (q (w 0x11c00e86e9017a 0x1b740b8877a803b 0x6c0158039003a 0x2a4085401d802a) (w 0xac108877a8057 0xe604187ac8057 0xae00a801d0056 0x17c02a80b50f0d)))))) (q (q (q (q (q (w 0x27ac37e84c30046 0xf4423480510082 0x1e143c0802d0b06 0x2d42684047800a) (w 0x1bf4011805f00aa 0xbc058865f0526 0x2c1e880470f06 0x140168583002a)) (q (w 0x7400d82110ef6 0xac2c185fd002a 0x28942a3402f8b46 0x54011801f0442) (w 0x152438687ad005a 0x1f543c485310212 0x2c015856d005e 0x1400a83d1003a))) (q (q (w 0x7240bf401d8c66 0x1f45a085970262 0x164573806b056e 0x1bc01682a706ca) (w 0x1c00880a300ae 0x2a4377803b00ea 0x1e2a003c01500f2 0x1c10687890152)) (q (w 0x1dea003c01d002a 0x1c011c7ad041e 0x3140004007803a 0xae05180019162) (w 0x8bc35686350e51 0x14c4015870d074e 0x541c287d50dde 0xe7c1b2402b800a)))) (q (q (q (w 0x1d402185470022 0x14c401d802d0006 0xac10787d50dde 0x1ca015c005002a) (w 0x1a440d4880b09e6 0x12fc48b80890082 0x1e2436e87f708de 0x24401587810f0a)) (q (w 0x741e8854106ce 0x1400380150036 0x8341098788800f 0x74011801d000e) (w 0xdc03340079226 0x1c01680130fe2 0x85c11a8a6c803b 0x204419c883b024a))) (q (q (w 0x3f41d380e100a6 0x14c42b683d10a82 0x24c00986ee8047 0xe9c2ce80208057) (w 0x1f54386853101fa 0x1401580170026 0x54003802b0016 0x1c0158213003a)) (q (w 0x85c11a8100802f 0x151c41d833900ee 0x1c3407e83a70046 0x1f943ea8531011a) (w 0xac00580170f36 0xf442a0801d0ada 0x5400d8007051e 0x4c3d6400b800a))))) (q (q (q (q (w 0x1c52980070016 0x1f5406687d6800f 0x5543bf400b800a 0x1f2a00ac015000e) (w 0x294c00a80070026 0xcd43d24007802a 0x143da8007000a 0xd9c20f800a802b)) (q (w 0x1400387d7002a 0xe7c35687208017 0x1c144d08117045e 0x29c37380690012) (w 0x1c3d2800b0a56 0x132004c005002a 0x1400380090422 0x2449487d48013))) (q (q (w 0x1e22002c005000e 0x1dea004c093126a 0xeec3d6400b8106 0x2644c180a4802b) (w 0x1bba006c557001a 0xa3c006801781ee 0x6e003808b0b46 0x32004c0090ddd)) (q (w 0xd4152400d8126 0x3dc0e885fb0136 0x6c0048557001a 0x26003808b0b46) (w 0x3600382110095 0x34003808b0071 0xcc00540098012 0x1c047808b037e)))) (q (q (q (w 0x260038009002a 0x243de849f028d 0x1c49480070816 0x1c04580828013) (w 0x15c007801e8017 0xc543d3400d80f2 0x25401e813902a6 0x191438886b3037a)) (q (w 0xc00480050e36 0x1c9c1a481230586 0x1eb4003808b0052 0x2b2402d800d045e) (w 0x27ac08280290dfe 0x2c01680070116 0x2c04f828f002e 0xe003808b01f2))) (q (q (w 0x2c3bd8107000d 0x11437940038006 0x62002c0030dc6 0x1e31980030106) (w 0x1bcc3d8815100e9 0x2a2400c40098006 0x14377400b8006 0x9c03589c2800b)) (q (w 0xadc09882e708ae 0xc41ac80c5025a 0x7dc1c080631342 0x44040807f0a12) (w 0x28c03a807100aa 0xb40498069009e 0x4c2002c0050aa2 0x602c8001004e))))))))) (q (q (q (w 0x13c00283670152 0x2400580930146 0x94000400d805a 0x28c02a8509001a) (w 0xb40498069009e 0x24005800506ce 0x1bbc00980f68003 0x242a889110002)) (q (w 0x1a000c0070116 0x244c3f940058426 0x160018001000a 0x2600382130001) (w 0x1e003820d0001 0x12406e806d0109 0x2a243c4803f00ba 0x40438009000e))) (w 0x2a243d84001800a 0x180010032 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h66 h81 h91 h100 h108 h120 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u28 Z1405 28),Z2430,Z3322⟩,⟨(R u91 Z548 91),(R u91 Z1592 91),(R u100 Z2683 100),Z3824⟩,⟨Z792,(R u37 Z1909 37),(R u57 Z2915 57),Z3951⟩,⟨(R u85 Z1068 85),(R Z2221 u108 108),Z3155,Z4071⟩⟩,⟨⟨(R u100 (R u66 Z183 66) 100),Z1500,Z2476,Z3524⟩,⟨(R (R Z617 u92 92) u108 108),Z1648,(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨Z816,(R u101 Z1985 101),(R u121 Z2941 121),Z3973⟩,⟨Z1128,Z2332,(R Z3210 u122 122),(R Z4114 u42 42)⟩⟩,⟨⟨Z335,Z1533,(R Z2588 u122 122),Z3663⟩,⟨Z697,(R u66 Z1758 66),Z2804,Z3898⟩,⟨Z920,(R u120 (R u100 Z2049 100) 120),(R u57 Z3011 57),Z4011⟩,⟨Z1213,Z2374,Z3265,Z4132⟩⟩,⟨⟨Z497,Z1557,Z2644,Z3759⟩,⟨Z763,(R u100 Z1867 100),(R u120 Z2888 120),(R Z3929 u42 42)⟩,⟨Z1012,(R (R Z2167 u108 108) u122 122),(R (R Z3099 u108 108) u122 122),Z4035⟩,⟨Z1288,Z2409,Z3297,Z4152⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u28 Z1409 28),Z2434,Z3331⟩,⟨(R u28 Z571 28),(R u91 Z1598 91),(R u100 Z2687 100),Z3835⟩,⟨Z796,(R u101 Z1934 101),(R u57 Z2922 57),Z3955⟩,⟨(R u21 Z1077 21),Z2233,Z3180,Z4076⟩⟩,⟨⟨(R u100 Z187 100),Z1512,(R Z2484 u108 108),Z3583⟩,⟨Z647,Z1656,Z2771,Z3878⟩,⟨Z821,(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122),Z3978⟩,⟨(R u21 Z1144 21),Z2356,Z3233,(R Z4118 u42 42)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1539,(R Z2593 u122 122),Z3689⟩,⟨Z719,Z1785,(R Z2829 u56 56),(R Z3907 u42 42)⟩,⟨Z924,(R u120 (R u100 Z2054 100) 120),(R u121 Z3028 121),Z4019⟩,⟨(R u120 Z1218 120),Z2382,Z3271,Z4136⟩⟩,⟨⟨Z501,Z1573,Z2649,Z3764⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),(R u120 Z2899 120),Z3933⟩,⟨Z1028,Z2191,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4041⟩,⟨(R (R Z1336 u92 92) u122 122),Z2414,(R u120 Z3301 120),Z4158⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u28 Z1413 28),Z2458,Z3433⟩,⟨Z593,Z1630,(R u120 (R u100 Z2692 100) 120),Z3859⟩,⟨Z807,(R u101 Z1941 101),(R u57 Z2926 57),Z3961⟩,⟨(R u21 Z1085 21),Z2299,Z3184,Z4083⟩⟩,⟨⟨(R u66 Z284 66),Z1518,(R u57 Z2490 57),Z3614⟩,⟨(R (R Z666 u69 69) u73 73),(R u37 (R u1 Z1677 1) 37),(R u120 Z2790 120),Z3882⟩,⟨Z827,Z2011,(R u57 Z2951 57),Z3987⟩,⟨(R u85 Z1166 85),Z2362,Z3237,(R Z4123 u42 42)⟩⟩,⟨⟨Z400,Z1543,Z2616,Z3719⟩,⟨Z724,(R u100 Z1799 100),(R u120 Z2839 120),Z3915⟩,⟨(R u66 Z929 66),Z2064,(R u121 (R u91 Z3038 91) 121),Z4025⟩,⟨(R u120 Z1224 120),Z2388,Z3280,Z4142⟩⟩,⟨⟨(R u66 Z505 66),Z1583,(R u120 Z2674 120),Z3780⟩,⟨Z783,(R u101 Z1895 101),(R u120 Z2905 120),Z3938⟩,⟨(R Z1040 u92 92),Z2195,(R u57 Z3112 57),Z4045⟩,⟨(R u91 Z1384 91),Z2418,(R u120 Z3305 120),Z4165⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),(R u85 Z1475 85),Z2464,Z3508⟩,⟨(R Z613 u108 108),Z1641,(R u37 (R u21 Z2719 21) 37),Z3864⟩,⟨Z811,(R u37 Z1961 37),(R u121 Z2937 121),Z3967⟩,⟨(R u85 Z1107 85),(R u101 Z2311 101),(R Z3205 u122 122),Z4092⟩⟩,⟨⟨Z300,Z1527,Z2562,Z3619⟩,⟨Z674,(R u100 (R u66 Z1751 66) 100),(R u120 Z2794 120),Z3886⟩,⟨Z883,(R u120 Z2045 120),(R u57 Z3000 57),Z3999⟩,⟨(R u85 Z1171 85),Z2369,Z3261,Z4127⟩⟩,⟨⟨Z404,Z1547,Z2639,Z3737⟩,⟨Z754,(R u100 Z1851 100),Z2849,Z3922⟩,⟨(R u91 Z971 91),(R u121 Z2096 121),Z3052,Z4029⟩,⟨(R u120 Z1228 120),Z2394,Z3293,Z4147⟩⟩,⟨⟨Z521,Z1587,(R u120 (R u100 Z2679 100) 120),Z3789⟩,⟨Z787,Z1905,(R u120 Z2909 120),Z3943⟩,⟨(R u85 Z1060 85),(R Z2217 u108 108),(R u121 Z3137 121),Z4065⟩,⟨(R (R u91 Z1390 91) u92 92),Z2425,Z3309,(R (R u91 Z1390 91) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R u28 Z1406 28),Z2431,Z3325⟩,⟨(R u91 Z557 91),Z1595,(R u120 Z2684 120),Z3825⟩,⟨Z793,(R u37 Z1911 37),(R u57 Z2917 57),Z3952⟩,⟨(R u85 Z1073 85),Z2222,Z3158,Z4072⟩⟩,⟨⟨Z184,Z1504,Z2477,Z3525⟩,⟨Z619,(R Z1653 u92 92),(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨Z818,(R u101 Z1986 101),(R u121 Z2942 121),Z3974⟩,⟨Z1129,Z2333,Z3211,(R Z4115 u42 42)⟩⟩,⟨⟨Z336,Z1536,(R Z2589 u122 122),Z3665⟩,⟨Z712,Z1765,Z2806,Z3900⟩,⟨(R u66 Z921 66),(R u120 Z2051 120),(R u57 Z3013 57),Z4013⟩,⟨Z1214,Z2376,Z3267,Z4133⟩⟩,⟨⟨Z498,Z1562,Z2645,Z3760⟩,⟨Z773,(R (R u100 Z1868 100) u108 108),(R u120 Z2889 120),Z3930⟩,⟨Z1016,(R Z2168 u122 122),(R (R Z3100 u92 92) u122 122),Z4036⟩,⟨(R u28 Z1289 28),Z2411,(R u120 Z3298 120),Z4153⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u28 Z1410 28),Z2435,Z3339⟩,⟨(R u28 Z585 28),Z1599,Z2688,Z3840⟩,⟨Z797,(R u101 Z1936 101),(R u57 Z2923 57),Z3956⟩,⟨(R u21 Z1078 21),Z2242,Z3181,Z4077⟩⟩,⟨⟨Z247,Z1513,Z2485,Z3598⟩,⟨Z648,(R Z1657 u92 92),Z2773,Z3879⟩,⟨Z822,(R u101 Z1997 101),(R u57 Z2947 57),Z3980⟩,⟨(R u85 Z1156 85),Z2358,Z3234,(R Z4119 u42 42)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1540,Z2594,Z3694⟩,⟨Z720,(R Z1787 u36 36),(R Z2830 u56 56),Z3908⟩,⟨(R u66 Z925 66),(R u100 Z2055 100),(R u121 (R u91 Z3029 91) 121),Z4020⟩,⟨Z1219,Z2383,Z3274,Z4138⟩⟩,⟨⟨(R u66 Z502 66),(R Z1574 u27 27),Z2651,Z3775⟩,⟨Z779,(R u101 Z1889 101),(R u120 Z2901 120),Z3934⟩,⟨(R Z1036 u92 92),Z2192,Z3105,Z4042⟩,⟨(R (R Z1337 u92 92) u122 122),Z2415,Z3302,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u28 Z1414 28),Z2459,Z3439⟩,⟨Z596,Z1634,(R u100 Z2693 100),Z3860⟩,⟨Z808,Z1958,(R u57 Z2929 57),Z3963⟩,⟨(R u85 Z1103 85),(R u101 Z2304 101),Z3199,Z4085⟩⟩,⟨⟨Z287,Z1519,(R u121 Z2516 121),Z3615⟩,⟨(R (R Z669 u69 69) u73 73),Z1712,(R u120 Z2791 120),Z3883⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2034 u36 36) u56 56),(R u57 Z2953 57),Z3989⟩,⟨(R u85 Z1167 85),Z2366,Z3258,Z4124⟩⟩,⟨⟨Z401,Z1544,Z2618,Z3721⟩,⟨Z747,Z1808,(R u120 Z2840 120),Z3918⟩,⟨Z936,(R u57 Z2076 57),(R u121 Z3039 121),Z4026⟩,⟨Z1225,Z2389,Z3283,Z4143⟩⟩,⟨⟨Z512,(R u91 Z1584 91),(R u100 Z2676 100),Z3784⟩,⟨Z784,(R u101 Z1896 101),(R u120 Z2906 120),Z3939⟩,⟨(R Z1041 u92 92),Z2196,(R u57 Z3117 57),Z4047⟩,⟨(R u91 Z1387 91),Z2420,Z3306,Z4166⟩⟩⟩,⟨⟨⟨(R u100 (R u66 Z180 66) 100),(R u85 Z1481 85),Z2465,Z3517⟩,⟨(R (R Z614 u92 92) u108 108),Z1642,(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨Z812,(R u37 Z1969 37),(R u121 Z2938 121),(R Z3970 u42 42)⟩,⟨(R u85 Z1109 85),(R u101 Z2316 101),(R Z3206 u122 122),Z4097⟩⟩,⟨⟨Z305,Z1529,Z2563,Z3620⟩,⟨Z681,(R u100 Z1752 100),(R u120 Z2795 120),Z3895⟩,⟨Z896,Z2046,(R u57 Z3001 57),Z4001⟩,⟨Z1180,Z2370,Z3262,Z4128⟩⟩,⟨⟨Z459,Z1550,Z2641,Z3739⟩,⟨Z755,(R u100 Z1854 100),Z2850,Z3923⟩,⟨(R u91 Z980 91),(R u121 Z2102 121),(R u28 Z3070 28),Z4031⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2395,Z3294,Z4148⟩⟩,⟨⟨Z525,Z1588,(R u120 Z2680 120),Z3810⟩,⟨Z789,(R u37 Z1906 37),(R u120 Z2910 120),Z3944⟩,⟨(R u85 Z1062 85),(R Z2218 u108 108),(R u121 Z3138 121),(R Z4068 u42 42)⟩,⟨(R (R u91 Z1391 91) u92 92),Z2426,(R u120 Z3310 120),(R (R u91 Z1391 91) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u28 Z1407 28),Z2432,Z3327⟩,⟨(R (R Z560 u67 67) u73 73),(R u91 Z1596 91),(R u120 (R u100 Z2685 100) 120),Z3830⟩,⟨Z794,(R u37 Z1913 37),(R u57 Z2919 57),Z3953⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2229,Z3178,Z4073⟩⟩,⟨⟨(R u100 Z185 100),Z1507,Z2481,Z3564⟩,⟨Z621,(R Z1654 u92 92),Z2753,Z3876⟩,⟨Z819,(R u101 Z1987 101),(R u121 Z2943 121),Z3975⟩,⟨(R u21 Z1140 21),Z2343,Z3231,(R Z4116 u42 42)⟩⟩,⟨⟨Z346,Z1537,(R Z2591 u122 122),Z3668⟩,⟨Z713,Z1782,Z2823,Z3901⟩,⟨Z922,Z2052,(R u121 Z3026 121),Z4015⟩,⟨(R u120 Z1215 120),Z2377,Z3268,Z4134⟩⟩,⟨⟨(R u66 Z499 66),Z1563,Z2646,Z3762⟩,⟨Z774,(R (R u100 Z1869 100) u108 108),(R u120 Z2893 120),Z3931⟩,⟨Z1021,(R (R Z2169 u108 108) u122 122),(R (R (R Z3101 u92 92) u108 108) u122 122),(R Z4039 u42 42)⟩,⟨(R u28 Z1302 28),Z2412,(R u120 Z3299 120),Z4156⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u28 Z1411 28),Z2456,Z3341⟩,⟨Z587,Z1603,(R u100 Z2689 100),Z3854⟩,⟨Z804,(R u101 Z1937 101),(R u57 Z2924 57),Z3958⟩,⟨(R u21 Z1081 21),Z2276,Z3182,Z4078⟩⟩,⟨⟨Z261,Z1515,(R Z2486 u108 108),Z3608⟩,⟨Z660,(R Z1658 u92 92),(R Z2776 u56 56),Z3880⟩,⟨Z824,(R u101 Z1998 101),(R u57 Z2948 57),Z3981⟩,⟨(R u85 Z1157 85),Z2359,Z3235,(R Z4121 u42 42)⟩⟩,⟨⟨Z353,Z1541,Z2600,Z3716⟩,⟨Z722,(R u100 Z1796 100),(R u120 Z2837 120),Z3909⟩,⟨(R u66 Z926 66),(R u120 (R u100 Z2056 100) 120),(R u121 Z3036 121),(R Z4023 u42 42)⟩,⟨(R u120 Z1221 120),Z2385,Z3276,Z4139⟩⟩,⟨⟨(R u66 Z503 66),(R u91 Z1580 91),Z2656,Z3776⟩,⟨Z780,(R u101 Z1891 101),(R u120 Z2902 120),Z3935⟩,⟨(R Z1037 u92 92),Z2193,(R u57 Z3106 57),Z4043⟩,⟨(R (R Z1338 u92 92) u122 122),Z2416,Z3303,Z4160⟩⟩⟩,⟨⟨⟨Z141,(R u28 (R Z1415 u27 27) 28),Z2460,Z3458⟩,⟨Z602,Z1635,(R u37 (R u21 Z2710 21) 37),Z3861⟩,⟨Z809,(R u37 Z1959 37),(R u121 Z2935 121),Z3964⟩,⟨(R u85 Z1104 85),(R u101 Z2307 101),Z3200,Z4087⟩⟩,⟨⟨Z288,Z1520,(R (R Z2537 u81 81) u97 97),Z3616⟩,⟨(R (R Z670 u69 69) u73 73),(R u100 Z1749 100),(R u120 Z2792 120),Z3884⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z2042 100),(R u57 Z2955 57),(R Z3995 u42 42)⟩,⟨(R u85 Z1168 85),Z2367,Z3259,Z4125⟩⟩,⟨⟨Z402,Z1545,Z2627,Z3722⟩,⟨Z749,(R (R Z1817 u67 67) u97 97),(R u120 Z2841 120),Z3919⟩,⟨(R u91 Z967 91),(R u57 Z2080 57),(R u121 (R u91 Z3040 91) 121),Z4027⟩,⟨(R u120 Z1226 120),Z2390,Z3291,Z4145⟩⟩,⟨⟨Z516,(R u91 Z1585 91),Z2677,Z3786⟩,⟨Z785,(R u101 Z1901 101),(R u120 Z2907 120),Z3940⟩,⟨(R u21 Z1045 21),Z2213,(R u57 Z3118 57),Z4048⟩,⟨(R (R u91 Z1388 91) u92 92),Z2421,(R u120 Z3307 120),Z4167⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),(R u85 Z1482 85),Z2470,Z3519⟩,⟨(R (R Z615 u92 92) u108 108),Z1646,(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨Z813,(R u37 Z1970 37),(R u121 Z2939 121),Z3971⟩,⟨(R u85 Z1111 85),Z2325,(R Z3207 u122 122),Z4099⟩⟩,⟨⟨Z308,Z1530,Z2565,Z3645⟩,⟨Z687,(R u100 (R u66 Z1753 66) 100),Z2796,Z3896⟩,⟨Z898,(R u120 Z2047 120),(R u57 Z3002 57),Z4003⟩,⟨Z1182,Z2372,Z3263,Z4130⟩⟩,⟨⟨Z471,Z1551,Z2642,Z3756⟩,⟨Z757,(R (R u100 Z1865 100) u108 108),Z2858,Z3925⟩,⟨(R (R Z985 u67 67) u81 81),(R (R Z2164 u108 108) u122 122),(R u28 Z3072 28),Z4032⟩,⟨(R u121 Z1268 121),Z2399,(R u120 Z3295 120),Z4149⟩⟩,⟨⟨(R u91 Z544 91),Z1589,(R u100 Z2681 100),Z3816⟩,⟨Z790,(R u37 Z1907 37),(R u120 Z2911 120),Z3946⟩,⟨(R u85 Z1064 85),(R Z2219 u108 108),(R u121 Z3143 121),Z4069⟩,⟨(R (R u91 Z1392 91) u92 92),Z2427,Z3313,(R (R u91 Z1392 91) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u28 Z1408 28),Z2433,Z3328⟩,⟨Z565,(R u91 Z1597 91),(R u120 Z2686 120),Z3833⟩,⟨Z795,(R u101 Z1933 101),(R u57 Z2921 57),Z3954⟩,⟨Z1076,Z2230,Z3179,Z4074⟩⟩,⟨⟨(R u100 Z186 100),Z1510,(R Z2482 u108 108),Z3570⟩,⟨Z622,(R Z1655 u92 92),Z2770,Z3877⟩,⟨Z820,(R u101 Z1995 101),(R u121 Z2944 121),Z3976⟩,⟨(R u21 Z1142 21),Z2345,Z3232,(R Z4117 u42 42)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1538,(R Z2592 u122 122),Z3670⟩,⟨Z718,Z1783,Z2824,Z3903⟩,⟨(R u66 Z923 66),(R u120 Z2053 120),(R u121 Z3027 121),Z4017⟩,⟨(R u120 Z1217 120),Z2379,Z3270,Z4135⟩⟩,⟨⟨(R u66 Z500 66),Z1569,Z2647,Z3763⟩,⟨Z775,(R (R u100 Z1870 100) u108 108),(R u120 Z2895 120),Z3932⟩,⟨Z1022,Z2170,(R (R (R Z3102 u92 92) u108 108) u122 122),Z4040⟩,⟨Z1313,Z2413,Z3300,Z4157⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u28 Z1412 28),Z2457,Z3432⟩,⟨Z592,Z1606,(R u120 (R u100 Z2690 100) 120),Z3858⟩,⟨Z806,(R u101 Z1939 101),(R u57 Z2925 57),Z3960⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),Z3183,(R Z4081 u42 42)⟩⟩,⟨⟨Z262,Z1516,(R Z2487 u108 108),Z3611⟩,⟨(R (R Z665 u69 69) u73 73),(R u37 (R u1 Z1672 1) 37),(R Z2777 u56 56),Z3881⟩,⟨Z825,(R u101 Z2000 101),(R u57 Z2950 57),Z3983⟩,⟨(R u85 Z1159 85),Z2361,Z3236,(R Z4122 u42 42)⟩⟩,⟨⟨Z397,Z1542,Z2615,Z3718⟩,⟨Z723,(R u100 Z1797 100),(R u120 Z2838 120),Z3913⟩,⟨Z927,(R u120 Z2057 120),(R u121 Z3037 121),Z4024⟩,⟨(R u120 Z1223 120),Z2386,Z3277,Z4140⟩⟩,⟨⟨Z504,Z1582,Z2662,Z3778⟩,⟨Z781,(R u101 Z1892 101),(R u120 Z2903 120),Z3937⟩,⟨(R Z1039 u92 92),Z2194,(R u57 Z3111 57),Z4044⟩,⟨(R (R Z1340 u92 92) u122 122),Z2417,(R u120 Z3304 120),Z4161⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),(R u21 Z1449 21),Z2461,Z3467⟩,⟨(R Z612 u92 92),Z1640,(R u37 (R u21 Z2716 21) 37),Z3863⟩,⟨Z810,(R u37 Z1960 37),(R u121 Z2936 121),Z3966⟩,⟨(R u85 Z1106 85),(R u101 Z2310 101),Z3204,Z4089⟩⟩,⟨⟨(R u66 Z291 66),Z1521,Z2541,Z3618⟩,⟨Z671,(R u100 Z1750 100),(R u120 Z2793 120),Z3885⟩,⟨(R u21 (R u1 Z849 1) 21),(R u120 (R u100 Z2043 100) 120),Z2999,Z3997⟩,⟨(R u85 Z1170 85),Z2368,Z3260,Z4126⟩⟩,⟨⟨Z403,Z1546,Z2630,Z3724⟩,⟨Z751,(R u100 Z1848 100),(R u120 Z2842 120),Z3920⟩,⟨Z969,(R u121 Z2093 121),(R u121 (R u91 Z3041 91) 121),Z4028⟩,⟨(R u120 Z1227 120),Z2392,(R u120 Z3292 120),Z4146⟩⟩,⟨⟨Z519,(R u91 Z1586 91),(R u120 Z2678 120),Z3787⟩,⟨Z786,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u120 Z2908 120),Z3941⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2214,(R u121 Z3132 121),Z4049⟩,⟨(R (R u91 Z1389 91) u92 92),Z2424,(R u120 Z3308 120),(R (R u91 Z1389 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u100 (R u66 Z182 66) 100),Z1496,Z2471,Z3521⟩,⟨(R (R Z616 u92 92) u108 108),Z1647,(R u101 (R u85 Z2742 85) 101),Z3873⟩,⟨Z815,(R u37 Z1972 37),(R u121 Z2940 121),Z3972⟩,⟨(R u85 Z1112 85),Z2329,(R Z3209 u122 122),Z4101⟩⟩,⟨⟨Z334,Z1532,Z2577,Z3661⟩,⟨Z694,(R u100 (R u66 Z1754 66) 100),Z2797,Z3897⟩,⟨Z901,(R u100 Z2048 100),(R u57 Z3010 57),Z4006⟩,⟨Z1199,Z2373,Z3264,Z4131⟩⟩,⟨⟨(R u66 Z496 66),Z1553,Z2643,Z3758⟩,⟨Z761,(R (R u100 Z1866 100) u108 108),(R u120 Z2886 120),Z3926⟩,⟨Z989,(R (R Z2166 u108 108) u122 122),Z3073,Z4033⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2401,Z3296,Z4151⟩⟩,⟨⟨Z545,(R u91 Z1591 91),Z2682,Z3820⟩,⟨Z791,(R u37 Z1908 37),(R u57 Z2914 57),(R Z3950 u42 42)⟩,⟨(R u85 Z1066 85),(R Z2220 u108 108),(R u121 Z3144 121),Z4070⟩,⟨(R u91 Z1393 91),Z2428,Z3321,(R u91 Z1393 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
