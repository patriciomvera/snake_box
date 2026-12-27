import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1465561 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1053962173398220994) (lf 3162411) (lf 9518817198302440767492)) (node (lf 117110136348821) (lf 1549285556453179416) (lf 3383707) (lf 117110136348821)) (node (lf 1368103) (lf 62129453998121) (lf 14362001443) (lf 1368103)) (node (lf 12282290327) (lf 8523833435) (lf 876616) (lf 12282290327))) (node (node (lf 13221666949) (lf 14966972615) (lf 3473729) (lf 13221666949)) (node (lf 118208171532423) (lf 123709890928845) (lf 12215058456) (lf 118208171532423)) (node (lf 11342766217) (lf 132507057823917) (lf 11274879016) (lf 11342766217)) (node (lf 4094074925) (lf 2089087) (lf 131955757547606) (lf 4094074925))) (node (node (lf 112709673787525) (lf 14698586323) (lf 3318163) (lf 112709673787525)) (node (lf 8117414157133615890572) (lf 123710025195679) (lf 92369446043676) (lf 8117414157133615890572)) (node (lf 15906218125) (lf 1974385) (lf 125356405981236) (lf 15906218125)) (node (lf 1144019321196298414) (lf 1974497) (lf 17046683755) (lf 1144019321196298414))) (node (node (lf 7748434236364146507923) (lf 103367511432038389123694614) (lf 3285391) (lf 7748434236364146507923)) (node (lf 417827) (lf 1876195) (lf 125354929586206) (lf 417827)) (node (lf 1466419) (lf 1007667) (lf 16912924796) (lf 1466419)) (node (lf 125908377182341) (lf 3244303) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 1597573) (lf 14027432133) (lf 3309867) (lf 1597573)) (node (lf 47830836387863) (lf 14698569883) (lf 85771570872336) (lf 47830836387863)) (node (lf 11342766215) (lf 909419) (lf 15302156388) (lf 11342766215)) (node (lf 1499305) (lf 17114816699) (lf 17046683720) (lf 1499305))) (node (node (lf 2617319431) (lf 1712209) (lf 3178821) (lf 2617319431)) (node (lf 1677910037) (lf 139103053717709) (lf 116558433779736) (lf 1677910037)) (node (lf 1532077) (lf 130307497500845) (lf 125355600674856) (lf 1532077)) (node (lf 8389107741) (lf 14093884496544365527102) (lf 15772418144) (lf 8389107741))) (node (node (lf 113810124972175) (lf 8043744303020015894674) (lf 3391845) (lf 113810124972175)) (node (lf 122606352326799) (lf 123710025097375) (lf 10469572636) (lf 122606352326799)) (node (lf 7449468967) (lf 13577312604388730732592) (lf 138550545711156) (lf 7449468967)) (node (lf 21475328048) (lf 3195139) (lf 21475328048) (lf 21475328048))) (node (node (lf 46732801122323) (lf 122060220809366) (lf 3482023) (lf 46732801122323)) (node (lf 1466531) (lf 129757741859012) (lf 11274616867) (lf 1466531)) (node (lf 12550824083) (lf 2056403) (lf 14362894422) (lf 12550824083)) (node (lf 14430036103) (lf 3162395) (lf 14430036103) (lf 14430036103)))) (node (node (node (lf 1335443) (lf 13758931085) (lf 3424565) (lf 1335443)) (node (lf 87421443301511) (lf 53332555702301) (lf 123154966773776) (lf 87421443301511)) (node (lf 6715398561535624495238) (lf 2056427) (lf 16107462768) (lf 6715398561535624495238)) (node (lf 1384601) (lf 14020088513050675347516) (lf 14227955796) (lf 1384601))) (node (node (lf 11208417415) (lf 53331750395921) (lf 3293515) (lf 11208417415)) (node (lf 32437673631771) (lf 1826911) (lf 10201423896) (lf 32437673631771)) (node (lf 1925295) (lf 69826572574767) (lf 138549740404776) (lf 1925295)) (node (lf 1564735) (lf 17114718431) (lf 15301697636) (lf 1564735))) (node (node (lf 1543675923) (lf 102762974726246480931749908) (lf 3178857) (lf 1543675923)) (node (lf 88521357598865) (lf 9371950412022486253726) (lf 138548935098396) (lf 88521357598865)) (node (lf 16040452239) (lf 974965) (lf 1491016) (lf 16040452239)) (node (lf 1728707) (lf 3326211) (lf 1728707) (lf 1728707))) (node (node (lf 46732801187861) (lf 5839167561) (lf 3187075) (lf 46732801187861)) (node (lf 55528894308389) (lf 16040648871) (lf 1490979) (lf 55528894308389)) (node (lf 11363716799950764785700) (lf 137454121795762) (lf 1597547) (lf 11363716799950764785700)) (node (lf 5436416009) (lf 3178789) (lf 5436416009) (lf 5436416009)))) (node (node (node (lf 10000343173) (lf 7449747535) (lf 3350935) (lf 10000343173)) (node (lf 118209782161559) (lf 123709890978005) (lf 10200834072) (lf 118209782161559)) (node (lf 10920940892388331929608) (lf 68727060930605) (lf 17046986878) (lf 10920940892388331929608)) (node (lf 16845856923) (lf 16980599021) (lf 123159664394326) (lf 16845856923))) (node (node (lf 40134926016521) (lf 132505178595473) (lf 3178841) (lf 40134926016521)) (node (lf 120407194837147) (lf 69825364451415) (lf 139648178307096) (lf 120407194837147)) (node (lf 12684992677) (lf 16175194287) (lf 12080185396) (lf 12684992677)) (node (lf 105015911309471) (lf 2089201) (lf 139653278580836) (lf 105015911309471))) (node (node (lf 12013707411) (lf 990909030104334484) (lf 3309933) (lf 12013707411)) (node (lf 123705863938201) (lf 15101321425) (lf 12215107614) (lf 123705863938201)) (node (lf 7583703081) (lf 974931) (lf 15302312036) (lf 7583703081)) (node (lf 97926090784102505085681668) (lf 3547567) (lf 97926090784102505085681668) (lf 97926090784102505085681668))) (node (node (lf 117108525670547) (lf 6510256201) (lf 3441021) (lf 117108525670547)) (node (lf 125905424130181) (lf 15973531814) (lf 589859) (lf 125905424130181)) (node (lf 12148170901) (lf 7852433461) (lf 14227767368) (lf 12148170901)) (node (lf 1794253) (lf 3211559) (lf 1794253) (lf 1794253))))) (node (node (node (node (lf 1106053) (lf 5436448837) (lf 3195179) (lf 1106053)) (node (lf 117110136283269) (lf 14967087323) (lf 3408255) (lf 117110136283269)) (node (lf 1324083581831888902) (lf 1621357445551784008) (lf 14362632278) (lf 1324083581831888902)) (node (lf 855784546461073558) (lf 8523833403) (lf 1925192) (lf 855784546461073558))) (node (node (lf 13221798021) (lf 16040714439) (lf 3506497) (lf 13221798021)) (node (lf 118209782210711) (lf 139103322218709) (lf 10201096216) (lf 118209782210711)) (node (lf 385069) (lf 132507057627309) (lf 116559507521576) (lf 385069)) (node (lf 4094074909) (lf 14093884496544902529118) (lf 138552827412566) (lf 4094074909))) (node (node (lf 112711552868493) (lf 14295916691) (lf 3408225) (lf 112711552868493)) (node (lf 10551960982613777399830) (lf 123710025162959) (lf 98966515908636) (lf 10551960982613777399830)) (node (lf 8707709976289488437388) (lf 62129856946281) (lf 12080472116) (lf 8707709976289488437388)) (node (lf 175926021685296) (lf 139654890127584) (lf 138554572243056) (lf 175926021685296))) (node (node (lf 1220629) (lf 122609976631495) (lf 3408241) (lf 1220629)) (node (lf 811043) (lf 107598678076773038304280644) (lf 10604077086) (lf 811043)) (node (lf 3959857203) (lf 811059) (lf 17047142526) (lf 3959857203)) (node (lf 954875284410613892) (lf 3293455) (lf 954875284410613892) (lf 954875284410613892)))) (node (node (node (lf 1204359) (lf 15906513101) (lf 3326251) (lf 1204359)) (node (lf 47830836371463) (lf 1810525) (lf 86871082516496) (lf 47830836371463)) (node (lf 12282355879) (lf 1941739) (lf 1335403) (lf 12282355879)) (node (lf 1499289) (lf 16846119099) (lf 117661971955796) (lf 1499289))) (node (node (lf 1543626759) (lf 62128917192783) (lf 3162443) (lf 1543626759)) (node (lf 1261021641035644936) (lf 121510330736797) (lf 117657945423896) (lf 1261021641035644936)) (node (lf 1925293) (lf 9298240007368015970476) (lf 11275165736) (lf 1925293)) (node (lf 68723570810909) (lf 14093884494345342271550) (lf 131956428636256) (lf 68723570810909))) (node (node (lf 7674638247921714299016) (lf 1744981) (lf 3424613) (lf 7674638247921714299016)) (node (lf 8191210140627843104918) (lf 140202699612375) (lf 123155772080156) (lf 8191210140627843104918)) (node (lf 7449468943) (lf 16175194349) (lf 139650057355316) (lf 7449468943)) (node (lf 565315) (lf 3227907) (lf 565315) (lf 565315))) (node (node (lf 29139004497941) (lf 118211594469526) (lf 3359091) (lf 29139004497941)) (node (lf 1859747) (lf 129757741858980) (lf 11275624488) (lf 1859747)) (node (lf 6863008549520194945170) (lf 1859795) (lf 15033983072) (lf 6863008549520194945170)) (node (lf 963883583311200390) (lf 3277083) (lf 963883583311200390) (lf 963883583311200390)))) (node (node (node (lf 1597587) (lf 15906611405) (lf 3473717) (lf 1597587)) (node (lf 100615985504407) (lf 68725987057693) (lf 131951059927056) (lf 100615985504407)) (node (lf 1384489) (lf 1941613) (lf 16912449571) (lf 1384489)) (node (lf 100067639099544) (lf 14020088513050675216444) (lf 131955623329876) (lf 100067639099544))) (node (node (lf 13355901063) (lf 62128917192777) (lf 3342667) (lf 13355901063)) (node (lf 50029859676187) (lf 69825498701915) (lf 15771828248) (lf 50029859676187)) (node (lf 1053944579064430754) (lf 13503521126143666798638) (lf 139649252048936) (lf 1053944579064430754)) (node (lf 8523341883) (lf 17114718399) (lf 15772450916) (lf 8523341883))) (node (node (lf 1812111379) (lf 120960574963908) (lf 3260777) (lf 1812111379)) (node (lf 123705863954585) (lf 1843297) (lf 10940039198) (lf 123705863954585)) (node (lf 1450033) (lf 1007733) (lf 14228570196) (lf 1450033)) (node (lf 1859779) (lf 3350935) (lf 1859779) (lf 1859779))) (node (node (lf 46732801122309) (lf 6510272585) (lf 3219847) (lf 46732801122309)) (node (lf 55528894341157) (lf 15973761222) (lf 1491107) (lf 55528894341157)) (node (lf 11363716799950764785684) (lf 8389566565) (lf 16107724912) (lf 11363716799950764785684)) (node (lf 12175328519692063703106) (lf 3195173) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 11074084997) (lf 7449862223) (lf 3375425) (lf 11074084997)) (node (lf 100615985488019) (lf 123709890977949) (lf 10939990040) (lf 100615985488019)) (node (lf 10920940892388331913224) (lf 110016382146554406048989228) (lf 98967321215016) (lf 10920940892388331913224)) (node (lf 1548349) (lf 16980599005) (lf 125358687682646) (lf 1548349))) (node (node (lf 40134926082057) (lf 132505178579089) (lf 3211609) (lf 40134926082057)) (node (lf 51129237069845) (lf 69825364418639) (lf 86871887822876) (lf 51129237069845)) (node (lf 11611185293) (lf 17114718415) (lf 116560312827956) (lf 11611185293)) (node (lf 140200551866551) (lf 2089185) (lf 16107044971) (lf 140200551866551))) (node (node (lf 12013723795) (lf 120960574849172) (lf 3162479) (lf 12013723795)) (node (lf 1335331) (lf 15101321377) (lf 13087522846) (lf 1335331)) (node (lf 62125695639569) (lf 974899) (lf 1491051) (lf 62125695639569)) (node (lf 125908377247941) (lf 3383707) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 117110136283283) (lf 6510256153) (lf 3506557) (lf 117110136283283)) (node (lf 125905692565637) (lf 62129454227529) (lf 1335368) (lf 125905692565637)) (node (lf 12282388647) (lf 8523800663) (lf 14362001480) (lf 12282388647)) (node (lf 1695939) (lf 3408169) (lf 1695939) (lf 1695939))))) (node (node (node (node (lf 1204357) (lf 7315529805) (lf 3244331) (lf 1204357)) (node (lf 6641530511650192507012) (lf 16846135515) (lf 3539327) (lf 6641530511650192507012)) (node (lf 11745435815) (lf 1621357445551554600) (lf 15033172003) (lf 11745435815)) (node (lf 1499317) (lf 16980599003) (lf 16107044936) (lf 1499317))) (node (node (lf 1105927) (lf 16040845519) (lf 3522881) (lf 1105927)) (node (lf 118209782145159) (lf 123709890928797) (lf 13087473688) (lf 118209782145159)) (node (lf 10994736881380318609442) (lf 139104127590605) (lf 117659019165736) (lf 10994736881380318609442)) (node (lf 8389107765) (lf 14093884496544902529086) (lf 125359358771296) (lf 8389107765))) (node (node (lf 9961593105863934074886) (lf 14698602707) (lf 3490145) (lf 9961593105863934074886)) (node (lf 10551960982613777399822) (lf 140202833862871) (lf 12215091228) (lf 10551960982613777399822)) (node (lf 7449485359) (lf 13577312605488510992432) (lf 15772057652) (lf 7449485359)) (node (lf 21475344444) (lf 3162371) (lf 139654083887216) (lf 21475344444))) (node (node (lf 29138736029715) (lf 118211661586583) (lf 3441009) (lf 29138736029715)) (node (lf 1351843) (lf 107598678076773038304280612) (lf 131951999451166) (lf 1351843)) (node (lf 12550856883) (lf 679987) (lf 1597512) (lf 12550856883)) (node (lf 1026932878448541828) (lf 3178773) (lf 1026932878448541828) (lf 1026932878448541828)))) (node (node (node (lf 1335431) (lf 14832738501) (lf 3375413) (lf 1335431)) (node (lf 87421443301523) (lf 68725718605853) (lf 12214992912) (lf 87421443301523)) (node (lf 11745419399) (lf 1958123) (lf 1925283) (lf 11745419399)) (node (lf 1482921) (lf 9372081034554964132026) (lf 123159530176596) (lf 1482921))) (node (node (lf 4764852231) (lf 53331750395977) (lf 3195211) (lf 4764852231)) (node (lf 10268893333) (lf 139103053717661) (lf 123155503644696) (lf 10268893333)) (node (lf 1433763) (lf 1957999) (lf 15771959336) (lf 1433763)) (node (lf 68723570745373) (lf 17114816751) (lf 138553498501216) (lf 68723570745373))) (node (node (lf 7674638256168252850316) (lf 6241820693) (lf 3457381) (lf 7674638256168252850316)) (node (lf 8191210140627843072142) (lf 122610245099679) (lf 125354795368476) (lf 8191210140627843072142)) (node (lf 16040468655) (lf 16175194321) (lf 1491011) (lf 16040468655)) (node (lf 1614019) (lf 3252619) (lf 1614019) (lf 1614019))) (node (node (lf 46732801155093) (lf 122060220711062) (lf 3252619) (lf 46732801155093)) (node (lf 1351717) (lf 125909249589412) (lf 12080021539) (lf 1351717)) (node (lf 1482805) (lf 1859763) (lf 15301640259) (lf 1482805)) (node (lf 5436416069) (lf 3326235) (lf 5436416069) (lf 5436416069)))) (node (node (node (lf 873787397950718084) (lf 15906480269) (lf 3506485) (lf 873787397950718084)) (node (lf 118208171548823) (lf 68725718556701) (lf 85772107743256) (lf 118208171548823)) (node (lf 10920940892388331929636) (lf 68727060930661) (lf 16912769148) (lf 10920940892388331929636)) (node (lf 12685107355) (lf 14020088513050138345532) (lf 138552693194836) (lf 12685107355))) (node (node (lf 13356032135) (lf 62127843385361) (lf 3490133) (lf 13356032135)) (node (lf 10404369013426366930962) (lf 69825498701911) (lf 131951596797976) (lf 10404369013426366930962)) (node (lf 1417261) (lf 17114734831) (lf 12215287860) (lf 1417261)) (node (lf 8523341871) (lf 1148555359906676926) (lf 131956697071716) (lf 8523341871))) (node (node (lf 10134659219) (lf 120960574963860) (lf 3309929) (lf 10134659219)) (node (lf 123705863954577) (lf 1585320401457348688) (lf 92369580261406) (lf 123705863954577)) (node (lf 7583703085) (lf 958515) (lf 14362787926) (lf 7583703085)) (node (lf 1613893) (lf 3416479) (lf 1613893) (lf 1613893))) (node (node (lf 83418980732527781374738436) (lf 6510272537) (lf 3391869) (lf 83418980732527781374738436)) (node (lf 88255274378863047984037892) (lf 15973761190) (lf 1597475) (lf 88255274378863047984037892)) (node (lf 11363716796102272647188) (lf 8389566517) (lf 16913031292) (lf 11363716796102272647188)) (node (lf 1695949) (lf 3260709) (lf 1695949) (lf 1695949)))) (node (node (node (lf 11074117765) (lf 7449731087) (lf 3408193) (lf 11074117765)) (node (lf 118208171532435) (lf 139103053766869) (lf 92369177608216) (lf 118208171532435)) (node (lf 11342766245) (lf 110016824881924623630434348) (lf 12215189544) (lf 11342766245)) (node (lf 4094124085) (lf 16980598973) (lf 14362173526) (lf 4094124085))) (node (node (lf 79791760533807327459983364) (lf 1080978823360118928) (lf 3227993) (lf 79791760533807327459983364)) (node (lf 8117288054694580748428) (lf 69825364418591) (lf 10469269532) (lf 8117288054694580748428)) (node (lf 15906218149) (lf 17114718383) (lf 117659824472116) (lf 15906218149)) (node (lf 105015642808479) (lf 2072817) (lf 16108052592) (lf 105015642808479))) (node (node (lf 12013756563) (lf 1761367) (lf 3211631) (lf 12013756563)) (node (lf 303139) (lf 15101305041) (lf 10603790366) (lf 303139)) (node (lf 7583703057) (lf 1007715) (lf 1925302) (lf 7583703057)) (node (lf 117111747289221) (lf 3178761) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 117108525703317) (lf 5704851481) (lf 3539325) (lf 117108525703317)) (node (lf 125906229436549) (lf 62129454227497) (lf 14227767331) (lf 125906229436549)) (node (lf 12282388631) (lf 2056315) (lf 15033172040) (lf 12282388631)) (node (lf 1794255) (lf 3424553) (lf 1794255) (lf 1794255))))) (node (node (node (node (lf 1335429) (lf 7315628109) (lf 3260715) (lf 1335429)) (node (lf 1237015) (lf 16846151899) (lf 83572547584016) (lf 1237015)) (node (lf 12282306727) (lf 893035) (lf 15033720928) (lf 12282306727)) (node (lf 12282306713) (lf 16980598971) (lf 16912449608) (lf 12282306713))) (node (node (lf 1543577607) (lf 8781650092566125265038) (lf 3547567) (lf 1543577607)) (node (lf 1253401) (lf 123709890863261) (lf 10201137176) (lf 1253401)) (node (lf 1433773) (lf 139104127590573) (lf 123156577386536) (lf 1433773)) (node (lf 8389107757) (lf 14093884496544902398014) (lf 15033262176) (lf 8389107757))) (node (node (lf 87420906365063) (lf 14430134419) (lf 3514795) (lf 87420906365063)) (node (lf 10551960982613777367054) (lf 123710025162911) (lf 13087506460) (lf 10551960982613777367054)) (node (lf 4228243495) (lf 13577312605488242360368) (lf 131953475846196) (lf 4228243495)) (node (lf 21475344432) (lf 3187075) (lf 139654889193596) (lf 21475344432))) (node (node (lf 29139004465171) (lf 122060220809414) (lf 3457393) (lf 29139004465171)) (node (lf 1368227) (lf 107598678058756990325784612) (lf 138549069316126) (lf 1368227)) (node (lf 12282388627) (lf 111830139851395718072385586) (lf 14228676692) (lf 12282388627)) (node (lf 14430101703) (lf 3424537) (lf 14430101703) (lf 14430101703)))) (node (node (node (lf 1597575) (lf 15906480325) (lf 3391797) (lf 1597575)) (node (lf 118207768879251) (lf 68725987057749) (lf 9664266256) (lf 118207768879251)) (node (lf 12282290311) (lf 1925347) (lf 16107044899) (lf 12282290311)) (node (lf 1482905) (lf 2072701) (lf 125358553464916) (lf 1482905))) (node (node (lf 2617434119) (lf 62128917192781) (lf 3244363) (lf 2617434119)) (node (lf 1269787) (lf 9298167940976811278492) (lf 125354526933016) (lf 1269787)) (node (lf 1532079) (lf 69826572574799) (lf 131952670539816) (lf 1532079)) (node (lf 1135011022429913260) (lf 17114816735) (lf 139653010145376) (lf 1135011022429913260))) (node (node (lf 7674638256168252833928) (lf 5704818709) (lf 3539301) (lf 7674638256168252833928)) (node (lf 88521357631641) (lf 122609976598687) (lf 131951865233436) (lf 88521357631641)) (node (lf 16040452263) (lf 1085498367919390896) (lf 1597622) (lf 16040452263)) (node (lf 1630403) (lf 3293443) (lf 1630403) (lf 1630403))) (node (node (lf 29139004465157) (lf 6510272597) (lf 3449251) (lf 29139004465157)) (node (lf 29140078370853) (lf 15235342503) (lf 12080930868) (lf 29140078370853)) (node (lf 11363464594523139899412) (lf 1728691) (lf 15302418532) (lf 11363464594523139899412)) (node (lf 7047094345) (lf 3359007) (lf 7047094345) (lf 7047094345)))) (node (node (node (lf 2483200005) (lf 8707854109071898083468) (lf 3522869) (lf 2483200005)) (node (lf 118207768879239) (lf 68725718491165) (lf 86871619387416) (lf 118207768879239)) (node (lf 10920940888539839889416) (lf 68727060930637) (lf 17046683683) (lf 10920940888539839889416)) (node (lf 12550824091) (lf 14020088509751603462204) (lf 139652204838996) (lf 12550824091))) (node (node (lf 22541666230281) (lf 123709085573265) (lf 3359063) (lf 22541666230281)) (node (lf 87421711769747) (lf 69825498701855) (lf 138548666662936) (lf 87421711769747)) (node (lf 15906250925) (lf 16175194319) (lf 13087703092) (lf 15906250925)) (node (lf 8523341855) (lf 2089213) (lf 138553766936676) (lf 8523341855))) (node (node (lf 10403094675) (lf 117112082825364) (lf 3178861) (lf 10403094675)) (node (lf 88521223381137) (lf 15101321437) (lf 98966650126366) (lf 88521223381137)) (node (lf 3288670225) (lf 1007735) (lf 15033876576) (lf 3288670225)) (node (lf 55531042054213) (lf 3449251) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 117108257235091) (lf 5839069209) (lf 3416479) (lf 117108257235091)) (node (lf 125905692598437) (lf 15168225446) (lf 1597603) (lf 125905692598437)) (node (lf 11363716799950764670996) (lf 7852564533) (lf 17047249022) (lf 11363716799950764670996)) (node (lf 1679555) (lf 3309861) (lf 1679555) (lf 1679555)))) (node (node (node (lf 11074183301) (lf 14027448463) (lf 3440961) (lf 11074183301)) (node (lf 118209782145171) (lf 121510733455517) (lf 98966247473176) (lf 118209782145171)) (node (lf 11879653543) (lf 132507057823949) (lf 13087604776) (lf 11879653543)) (node (lf 8389107771) (lf 16980484317) (lf 15772336214) (lf 8389107771))) (node (node (lf 756688309476966532) (lf 14430150867) (lf 3277145) (lf 756688309476966532)) (node (lf 8117414157133615939724) (lf 123710025195735) (lf 10940022812) (lf 8117414157133615939724)) (node (lf 15906349229) (lf 9372026984762365821102) (lf 123157382692916) (lf 15906349229)) (node (lf 140200551833775) (lf 2072801) (lf 16913358972) (lf 140200551833775))) (node (node (lf 14161240211) (lf 6376054867) (lf 3244399) (lf 14161240211)) (node (lf 319523) (lf 1013431976714698912) (lf 123155906297886) (lf 319523)) (node (lf 132503030833297) (lf 1007699) (lf 16107618416) (lf 132503030833297)) (node (lf 125907840311429) (lf 3211529) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 117108257235077) (lf 6510157849) (lf 3359103) (lf 117108257235077)) (node (lf 6641602578041397330052) (lf 57731139051561) (lf 14228414548) (lf 6641602578041397330052)) (node (lf 12819292327) (lf 8523849851) (lf 15301640264) (lf 12819292327)) (node (lf 1794243) (lf 3457321) (lf 1794243) (lf 1794243))))))
set_option maxRecDepth 65536 in
private def p1465561 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9a2e4c37f074d 0x11221acc35906be 0x120421b435f88ee 0x112623b8474886f) (w 0x522e5c36d05e9 0x94c12a802100f2 0x173e240847e8b9b 0x10722e8c06b02e5)) (q (w 0x11ac1b345d388ee 0x11bc208436787b6 0x11ae08382f687b7 0x103a222c4470889) (w 0x120420d45d58ba6 0x5dc1aa816e8baf 0x1024220843082df 0x520bbc12503e6))) (q (q (w 0xf4c205435580f6 0x8fc12a440b824a 0x176e1b182e68bb3 0x8022eec2ad04a9) (w 0x103a155c29f0556 0x6ec09945df88ee 0x11fe2eb847e8377 0x17540e445d7838e)) (q (w 0x10d622384348bc3 0x492223c381074d 0x83410044098812 0x23c00a45e38506) (w 0x136c00a4097812e 0x79c2bd44d389a6 0x9a40c0855089b7 0xf6c23c45e5847e)))) (q (q (q (w 0xaae15585cc87b7 0x5bc2e6c3db0725 0x14841b880f106fa 0x6ac2a8818902f6) (w 0x20c1aa45e786e6 0x15fc03185e70a72 0x8342c382e904ae 0xa0c10082a90426)) (q (w 0x8fc15584c90516 0x179a041c0e70b06 0x17840b743558526 0x4ca2f3c0f102b2) (w 0x41408f811d0286 0x16140d185e70a42 0x161c1de8387073a 0x83c108857f06aa))) (q (q (w 0xdc4143820103b6 0x5403d80590a72 0x95412980630042 0x179415584c90106) (w 0x160c0f58579047e 0xbbc01a80e7039e 0x20e13f827b09b6 0x47e03f80770029)) (q (w 0x50e255818b0aa9 0xaac0ee8285055d 0x5ac1b8825704aa 0x25e056808f012e) (w 0xabe12b85e304a9 0xebc1c6411f823e 0xd56098812f050e 0x47e11f811f04d1))))) (q (q (q (q (w 0xe1e24f81850941 0xe760c5818f0a69 0x4bc04b4387870e 0x62c2ae8111023e) (w 0x12ba04bc23f01ce 0x8a4078834f063e 0x72416a816f02a6 0xf5c20e84430822)) (q (w 0x80423a847907aa 0xdf41c980630786 0xac415783af050e 0x125413483710526) (w 0xdd40d2818102f6 0x12cc25b84a10556 0x39c169823f012e 0x25e1c3816d0226))) (q (q (w 0x8a6254818b0aa5 0x129c1a7c18b0aa1 0x25c114827906fb 0xdc204bc035039e) (w 0x23c12a816b0736 0x23e11f811f015a 0x47e2a882790aa5 0x4440978131011e)) (q (w 0x44c073818b031e 0x179c0ed84ae811f 0xe6c031820104a6 0x9a41b882af050e) (w 0x12840d1818102f6 0x8fc1558495070e 0x129c25a82790952 0x25c1de808f0966)))) (q (q (q (w 0x23e01a80e7039e 0x25e25382790951 0x20c0a181e7011d 0x1282047c2f105de) (w 0x14720a1c49d020e 0x20c0a1818b0322 0x174c23a4083811e 0xfea0a1c1c5011f)) (q (w 0x11bc20f42ab88ee 0xe6e0e482af87fa 0xf5e0418273069d 0xdc2208c1590391) (w 0xf5c25344438716 0x20e041827504e6 0x6ac14985cd02e1 0x6dc0e343d786ea))) (q (q (w 0x160e01c848688ef 0xba4176813d0655 0xff623783fc8b9b 0x7842e6446588ca) (w 0xf461e983d08ba7 0xdc21e9c1a5070d 0x3c408a45e382ca 0xe141b845e585fa)) (q (w 0x17a61bf8392870b 0x5cc2eac5d50389 0xe261c481328bd7 0x7242f6c08f0721) (w 0x4622f7c1a506ea 0xc641c8439b8736 0xf341e580008be3 0x152c0c285628797)))))) (q (q (q (q (q (w 0x110e1228442879b 0x105a082c1050265 0x101409243d987b2 0x105e1ae82e2880b) (w 0x7ca2f9c2ff0b69 0x11a4233442f885e 0x17d6083856288cf 0x5d22f2c1590bc9)) (q (w 0x5aa2fbc37900da 0xc9c175405d80ba 0x17ee1b083a68bf3 0xf161e383c50001) (w 0x7221e3c1850ac1 0x11a41ff45fd883a 0xe26188838887ff 0x17de06e80e10bed))) (q (q (w 0x7aa1f3c46f07cd 0x8fc13445ff839e 0x180e0f082ec8c03 0x17ba302c1a50721) (w 0xd841c9460782b2 0x11d4305c1730c13 0xfa21eac3d5081e 0x59c1b843e988e2)) (q (w 0x2dc030440f8486 0x1054305406180f2 0x177205bc37508f6 0x17540b844158486) (w 0x6640cb837088f7 0x17560c585628333 0x7220cac195035d 0xc041cd460b82ae)))) (q (q (q (w 0x5640d285890076 0x4042e285c70a66 0x20c2d783bf0782 0x175425c439b8bea) (w 0x96a1cdc39b0bab 0xe6c1e645f583aa 0xf360c585568737 0x18361cd83bb0106)) (q (w 0x183e2cc82770af9 0x20c30684ad03ce 0x7aa306c39b0776 0x73c1da836904d2) (w 0x18341cd82f1006a 0xdc413181ea8c23 0x5fc0c08611075e 0xbbc01a81cf02f6))) (q (q (w 0xeec2ab860d0736 0x7220bfc0830736 0x6dc1d341eb8352 0xd8c1724263857a) (w 0x2c40598176857b 0x2ce17082f68163 0x9aa177c2c304cd 0x123a1cdc09f048e)) (q (w 0x11d201bc03b006e 0x88c19f42ab8556 0x11d617082f4875f 0xe42225c46f0895) (w 0x11a4226446f862a 0x11a619682f2889b 0x9b21e8c3d10001 0x6fc0dd460d858a))))) (q (q (q (q (w 0x5640ab84928377 0x6fe213842482af 0xbca11ac2350691 0xdfc131434985c2) (w 0x15840d484c484c7 0x98c0db85d6884b 0x5ae074816a84c7 0x922188c3110719)) (q (w 0x7340f1424983a2 0x7960e681e483c7 0xcfa088c0e70221 0xc2c195433f861a) (w 0x3fe07280fe8657 0xeba02ec19700b9 0xc1c18e4197861a 0xc6e183831a863b))) (q (q (w 0x762081c0df0205 0xc2419941cb8396 0x3d606e80f483b3 0x2131c37b04c5) (w 0xf240004333879e 0xe3620081248003 0x4921d7c4030249 0x10ac0f94125880e)) (q (w 0xf3e21681f28793 0x7ca200c43103e5 0x12041f741f38866 0x100e238845a87df) (w 0xf221c6c4710719 0x11cc1f943c988e2 0x6239800087e7 0xf3a1d7c473075d)))) (q (q (q (w 0x11b421e43cf88e6 0xfd623083f4880f 0x492213c46108a5 0x11041f1412588c2) (w 0xcce220833287c7 0xfb2200c4410801 0x7ec00a43ed8832 0x7460e8801483f7)) (q (w 0x520e6c1cd0029 0x15c400a441989ea 0x73e0e780148857 0x520e9c1d30029) (w 0x7fc00a41f783ee 0x10b628f801483ff 0x52218c56f0029 0x159c00a44338aca))) (q (q (w 0x11062ba8014887b 0x52229c5770029 0x15a400a445b8ae6 0x11b62a7801488c3) (w 0x52238c4a50029 0x14dc00a44738ad6 0x5626380148903 0x802009c0130401)) (q (w 0x24100449389ee 0x3e00782008013 0x172100c50d0925 0x36c20c405d81d2) (w 0x3a6285842a81b7 0x10b20e9c0eb03a5 0x1424218441989d6 0x10b627d84328857))))))) (q (q (q (q (q (q (w 0x1102218c4ff0879 0x1464229443d8a2a 0x114e288845a8883 0x11b222dc50308c1) (w 0x126c238446189e6 0x11c6283847288db 0x52239c4ef0901 0x176c0b84015897e)) (q (w 0x694268448181e2 0xd7c24044938346 0x1072240c3770bbe 0x68c14a81c907aa) (w 0x5c21eac07106f2 0x11e41ec844b057a 0xbf418a839108fa 0x11ba15ec37501e2))) (q (q (w 0xc5411a446f86e6 0x6dc2b1423582ba 0x6940d484c2894b 0x41e08382f4897f) (w 0xd74209844d05c9 0xddc17e82bd02e2 0xaf41b0831501e2 0xace1598446857b)) (q (w 0x8ae115822f03e5 0x452172c36904d5 0x73208ac0df01ba 0xdfc2374369808e) (w 0xf2422b831c888f 0x80c0e5431d860e 0x113601d81168397 0x73220bc4170721)))) (q (q (q (w 0x3c21544578046 0x115a215c0090026 0x117c0ec445781ca 0xcdc0f3822688bf) (w 0x89e16780490472 0x8e620084590635 0xb3e19c810b05e9 0x4c004800f08b5)) (q (w 0xabc08c431b8b3e 0xd5c1d442af838e 0x71c23f83578756 0x95c10681e48753) (w 0x50c2f443ab84aa 0x11660c285508287 0x83422dc00903c9 0x712237c25504ae))) (q (q (w 0x136c17c44c78bda 0x79c17c44db866e 0xcb41ab44eb866e 0x116613f845889eb) (w 0xed227bc3010be5 0x7a413543b58446 0x140e04781c889ff 0xbdc179814f0221)) (q (w 0x1ee03d82568a13 0xe8a286c24703a1 0x9fc2bd451986fe 0x14de0db83a88a3f) (w 0x5fc17a454f856e 0x159e1d082f30acb 0xa6402a8009039d 0xcc12982570542))))) (q (q (q (q (w 0x69418a84168ad3 0x20c17a441786ee 0xb84174456b85e6 0x15c611f826a8adf) (w 0x15aa2b9c10f0165 0x15de294857585c2 0x2942b8459f865a 0x175e17083708ae3)) (q (w 0x9522edc1a50579 0x3322f9c2530042 0x1c40b9421f843e 0x184e09e80fe8c23) (w 0x1856134822104d5 0x176230bc2a90bb1 0xa8412d4619855a 0x99c01982688c37))) (q (q (w 0xcfa30ec23f0067 0xbdc179810d044a 0xc4306826d0782 0x3fa306c1e905ee) (w 0x1f42ee461f8652 0xa9412a4621847e 0x189612182548c47 0xbb2313c1410655)) (q (w 0x177c0b9462985c2 0x17c60d385f08c57 0x9a2316c1a502e1 0x184c174462f848a) (w 0x94a309c36b05da 0x4ec07f42a38546 0x18ce0c5854c8c63 0x9b413481e90a19)))) (q (q (q (w 0x18d601180fe8a1b 0x1a6034807307a1 0x24007801308d9 0x5e40b540738966) (w 0x4bc0d7417980b2 0x38431641af824e 0x13d42ba44b381ba 0x62c27844f5836e)) (q (w 0x6942f084b28c5b 0x12ca2f0c4ed06ea 0x42c23a44b386ea 0x11d610781e28217) (w 0xad61bf82b50745 0x12ca31bc18509e1 0x18e631b84ed0bbe 0x18ee31b84b309d9))) (q (q (w 0x37e06e80df0899 0x1044226c3b90a1d 0xfec06f84f88c7b 0xf041a1850e81bf) (w 0x9d412f85050746 0xdfc1b3839101be 0x38c070863d0a2e 0x694241841d06ea)) (q (w 0x12cc1ec847d081a 0x13a431b84ed0c72 0x126206fc4f10312 0x37e06f80e38c5a) (w 0x38a12fc3350acd 0xcd631b84ed0bee 0x144a1a1c30109f1 0x13c206fc0df077e)))))) (q (q (q (q (q (w 0x17d21b3c4e90312 0x9d4282449980c6 0x178206fc0e301be 0x62427481590c6e) (w 0xedc28944e989e2 0x37c1bd851709d2 0x37c1bd8517089a 0xdfc23e839281bf)) (q (w 0x145c1ec81a5051e 0xee419a85130a0a 0x13b41bc83bd0782 0x7a42b843358c6e) (w 0x17cc03c80db089b 0x12f42f4828b0bb2 0xf641eb84f108fa 0xdd40d284b306fe))) (q (q (w 0xee428985050a2e 0x37407083bd0782 0x140419a84fd047e 0x36e31b84ed01be) (w 0x13e41df827f0a09 0x143a06ec63b0a26 0xffc08a80db02b2 0x143c1a180dd0826)) (q (w 0x36e071836701b6 0x17405c831106e1 0x18cc251405d8332 0x37e10a862681bb) (w 0xad2070c2fb0469 0x160c25340e386f6 0x16cc2154037806e 0x6661d68370822b)))) (q (q (q (w 0x14163809d0a19 0xae41d142158022 0x36c05842358702 0xad606d83c48163) (w 0xf42000c0db0001 0x36c1e542b981b6 0xcce06d8332866b 0x102a1a1c0db0811)) (q (w 0x36c202436781b6 0xe3606d838c8703 0x4921d1c0db075d 0x36c0bb412581b6) (w 0x1a606d806882ef 0x148206dc1b70389 0xd6c2fd43af84fe 0xe9c1a985eb078b))) (q (q (w 0xae21e5c1b7056e 0x19c06180c50056 0x312033c06f0176 0x2d4037c0c30056) (w 0x17642bd406980d2 0xf5e0c484c487a3 0x154a1e8c2ad07a1 0xf461eb83d10312)) (q (w 0xf441ebc1890ac1 0xfac09280ef075e 0x30c06380b50296 0x1ac13a827f0152) (w 0xadc0db806d00ca 0x13d2032c0630612 0x61c2b040a9856e 0x2a42db80f10a62))))) (q (q (q (q (w 0xef429740a9896e 0x61c0c88096830f 0xa04203842e830f 0x12821e8c233045e) (w 0x167c1ffc1890322 0x101615b81b706ae 0x30a203c3ff0aed 0xf92028c05100a6)) (q (w 0x14e03a80b507d2 0xe3407980ef0809 0x52c1d383830612 0xadc0db8357018e) (w 0x3cc0778406871b 0xcb4140822d0162 0x2c610e814b0612 0xf8421782310089))) (q (q (w 0x2c4130802d066a 0x2ec16a838d0872 0x31c0a5821d00a6 0x5c18483590186) (w 0xfbc0328051086e 0xe9c1c183570566 0xb60db82b70b92 0x2c607a83030231)) (q (w 0xb8a061c45107e2 0x30c079c0f1060a 0x117c09181450292 0x10bc1028231007a) (w 0xc2410c81cb0456 0x30e228842907ba 0x10bc07ac21d0189 0x30c16a82910176)))) (q (q (q (w 0x9cc04583350572 0xd4c15983570612 0xf9403a83a706ba 0x5c0db82b700a2) (w 0x19c07a81f28187 0x19e18482910176 0xc7415782e3080d 0xbc0ec8123028a)) (q (w 0x10bc1e7833508ba 0x7bc11681ed03e2 0x19c16a821907a2 0x10e403a80c30502) (w 0xd4c184832d07ca 0xe0c032801706ba 0xd5c2e482b3074e 0x19e0db82b700a2))) (q (q (w 0x48c0a280f30161 0xfcc21381d900eb 0x80c140843b087e 0xf441e48205045a) (w 0x14c05d82d50432 0xbc013802b018a 0x19c20182b50116 0xd741a98309005a)) (q (w 0xfbc0328051002e 0xe9c1c183570566 0xae0db82b70b92 0x31a016c0ef030d) (w 0x5240a58075004e 0xfac1fa8427024a 0x9e184806f016a 0xf7c0a4803d00e9)))))))) (q (q (q (q (q (q (q (w 0x41c083f708aa 0xb401383350666 0xadc11782050462 0xfb403440018612) (w 0xb5410c800103e6 0x9e4126824f00e2 0xc24054802b0496 0x19400b835d06a6)) (q (w 0x172415983a70706 0xadc1f7805106ae 0x111403280dd036e 0x108c1f7835f07fa) (w 0x71420d841d083e 0xe0c15985c906ae 0xf2c0db82b7074e 0xf141d3835308f6))) (q (q (w 0x312000c1b7056e 0x50c2b04017808a 0x131412a85dd0516 0x18c036806b0aa6) (w 0x6240c885eb0942 0x41a8856b06d6 0xadc1e28357065a 0xebc24e4027836e)) (q (w 0xb613f857e8057 0x62c01580f1095e 0x3c42ac402b8aea 0x11ec2ba802b0a3a) (w 0xcb40008351004e 0xadc0db8357078a 0x12140df81c48003 0xd1a000c1b70002)))) (q (q (q (w 0x3c23840278466 0xae2d480130012 0xbe123809f04d1 0x148201ec0f102e9) (w 0x146291804584fa 0x14e0a0813f0181 0x152a032c0e70209 0xe4c1b0837f02e6)) (q (w 0x4240f482f680cf 0x84c10582de80d3 0xde40d1861080df 0xc3c186856a80eb) (w 0x2a6232811a8117 0xbca058c0f10235 0xc3c18682f5006a 0x2ee18c8176816b))) (q (q (w 0x30e175863505d1 0x316187830b0256 0x31e187830d020d 0x46a077c03b055d) (w 0xc2c17540f38076 0x2d408840f5861e 0x15ac2d440b585ea 0x4c418680b4820b)) (q (w 0xefc08240b5861e 0x1572082c30f061a 0x2d2063c52d018e 0x31a05ac185031a) (w 0x2d42a281a5057a 0xf042de81050b7e 0xbd2045c08b0b52 0x3d405a80c5023a))))) (q (q (q (q (w 0xc3c186808b0b66 0x3c41bb81708117 0x59c04d8060816b 0x6cc1a140618486) (w 0x43c17b409b836a 0x31e00e8630818b 0x4ca07ac32701fd 0x22c2e941058116)) (q (w 0x46604585cc820f 0x22091c08b0375 0x22c00740098116 0x4e0458012801f) (w 0x116a092c08b08dd 0x22c2b4412b8116 0x19604580648263 0x1182045c00908e5))) (q (q (w 0x10f2099c0090026 0x3c045413f8026 0xc84175408b8026 0x4c20c414181ee) (w 0x1b425041458012 0x6941cb41498a6a 0x5d61b081708297 0x4fe004800f027d)) (q (w 0x61e256806d0a7d 0x151a0bac1750725 0x12220d9c4b500da 0x122a067c0cf01a2) (w 0x33e06784bb01ae 0x3460de81b90209 0x24009800f0029 0x516007814481af)))) (q (q (q (w 0x11ca099c00f0265 0x74c23541b580aa 0x6ee19883a48373 0xbd20dec0f70bf1) (w 0x23423041cb8672 0xbac0108474811b 0xc5c05d402185da 0xa6c15380128177)) (q (w 0x7b60f1811883b3 0x19608280650395 0x15f2046c0910119 0x2f2048c26f04e2) (w 0xcc41d440b98172 0x5940e5810483df 0x346068818306da 0xbb20e5c1d50c51))) (q (q (w 0xbda07ac2e901ea 0x3c21640318062 0xf120f8c0130012 0x68c2f3420388fe) (w 0x70609481c0840b 0x42a07ac1e301e9 0x80c2f5410b867a 0x17c14482488407)) (q (w 0x236049808c80bf 0x1812049c37b0469 0xdd40a5421986ea 0x2ee18380ba8297) (w 0x712048c3bf0121 0xcec2b342038406 0x1c4262421d85c2 0x7bc1a140718a6a)))))) (q (q (q (q (q (w 0xefc2be41ef8136 0xfe401481028457 0x6740d081470746 0x9d413b822a8053) (w 0xa7415481448207 0x67603c8414828f 0x784301801f04b5 0xa7415480d68343)) (q (w 0x55404d40d7855a 0xb8407c860282ab 0x74c0e7846a8457 0x7140aa81c8845b) (w 0xf61bb803c82ab 0x80400780130399 0x15fa0e2c1e103b6 0x8be27b858505fa))) (q (q (w 0xefc2568273094d 0x12640b741038206 0x59c0c142318902 0xa7412082528467) (w 0x9360d184c4846b 0x3c0e8808504b1 0x71410080130012 0x154042400f864a)) (q (w 0x55c01b811a8027 0x21603f8612806f 0x40a0abc2770959 0x12042fe4201879a) (w 0xd3c1398200849f 0x131a100c3bf0206 0x9fc2c04259834a 0x12c41dd82618b4e)))) (q (q (q (w 0xa062e0855b0316 0x156a144c23f04cd 0xcdc1a442918316 0xa2413e85908537) (w 0xa44258858103ce 0xa64095429d8b3a 0x3a42f981dd03c2 0x1804144861d0262)) (q (w 0x1602074c50b047e 0xbc074859104fa 0x156c2ce82910962 0x6dc12c40e9853a) (w 0x5640c4852a8257 0xf042dd81b70752 0xac416384e30612 0x156c2ce828101d2))) (q (q (w 0x9660ac854e81d3 0xa4425880e904c1 0x9861e085c281d3 0x21412942818b5a) (w 0x87c16f408584b6 0x15c1b4421f8592 0x32c0668255047a 0x714160824105be)) (q (w 0x15e0f081db043e 0xc4c06181270381 0x107422482e10432 0x158c1bf81b10386) (w 0x14742ed855902b2 0x34c02b80848197 0x3b40e5825080af 0xf6403a816f06ca))))) (q (q (q (q (w 0x17a405b847d086a 0xdd4262829500e2 0x232038c5db0ab2 0x15e042805703c2) (w 0x15c14585030bd1 0x13cc24980710aa6 0x176c2ac815906ea 0x15e28e85610abe)) (q (w 0x1fc03b860d08c1 0x154c14585d905c2 0x98c1ea81430aaa 0x32c02b84d9094a) (w 0x157c0ac85db0ab2 0xdd41dd83c10ac6 0x147426285610aae 0x124c0c7818b0322))) (q (q (w 0xc040134057873a 0xbcc01a811080e3 0x60417a403585ea 0xbac09d80c280eb) (w 0xe541a98396810b 0x29404f81cc811b 0x32e1508252816f 0x2042ec40cd838a)) (q (w 0x73c0e882668103 0x4460d1800081a7 0x1462000c1a50001 0x62c230413b8562) (w 0x1e00680070022 0x126a006c1a50385 0x13ec13f8007800e 0x50e1dd81968023)))) (q (q (q (w 0xbda0e0c0b305ea 0x39c1a082f50286 0x44283812d01d6 0x39e0ae81c88023) (w 0x1182040c2a50101 0x99a075c26b0132 0x440e881cf058a 0x45608c8114825b)) (q (w 0x264236827f03e1 0xac0e881cf04d6 0x7fc0fb81fb025a 0xea204cc4610022) (w 0x73c0e9815908d2 0x8b420c412d8022 0x6dc13382b1025a 0x440e881cf09a6))) (q (q (w 0x9aa04cc0990882 0x7440e780990146 0x3aa04cc4610022 0xcfa075c1d1039e) (w 0x4b617b82f3029e 0x10ca0a1c2a504a5 0x6e4230414f8022 0x14220aec011039e)) (q (w 0x5740e781d3030a 0x9c418d41b98022 0x7fc0fb81fb0132 0x4520e1c14f0022) (w 0x5421e81ab057a 0x74c1a081430546 0x7dc0fd81d1039a 0x6e4239801103fe))))))) (q (q (q (q (q (q (w 0x57420c81c30862 0x264139831a802b 0x7dc0fd80150056 0x560a7801103fe) (w 0xe42019c2bf0065 0x2ee1b380bb035a 0x6a4046808f0821 0x112430480b4811b)) (q (w 0x11240ba40b58bbe 0x79c14d41158bbe 0x576166862e829f 0x95a0bac23f04ad) (w 0x6b611f8023003e 0x7120dcc2130add 0x143413582830442 0x89413341c3847e))) (q (q (w 0x89413641c985e6 0xc428441cb8446 0x7360f382ee8063 0x74611f82bf04d1) (w 0x32602580c9009d 0x74e03581ab02dd 0x30203dc24300f5 0x18ba05ec0bd032a)) (q (w 0x9fc2ea4195857e 0x15941a441fb8b12 0x4c0e841ff85c2 0x91414c82550be6) (w 0x7460c485348027 0x22a10fc1db0c35 0x274069422d8532 0x14e204ec50d0142)))) (q (q (q (w 0xe7424f40a184fe 0x28c0c940a18142 0xefc29f40d3812a 0x7aa11ec5490142) (w 0x90e26184bf0bda 0x14e2128c0a30c01 0xc4c061425b84ee 0x17602f805c84c7)) (q (w 0xdc202fc0cd0115 0x15402c8269050e 0x70c02d8370819b 0x33412a8257050a) (w 0x6d202dc2e1047e 0x65401982550be6 0x8fc0e6805f0532 0x17e04a862e8067))) (q (q (w 0xf8c0708025002d 0xfbc2338099015e 0xcbc19880bf03de 0x67c20d842100f2) (w 0x90c1d4819b034e 0x146c0ac84c708ee 0xdcc29c837f0a86 0x8f40198541062a)) (q (w 0x94c10881d1036e 0x22c09284d70be6 0xafc16382d705b6 0xcc11f81cd0562) (w 0x151c1d0838f0786 0x1540fb4017847a 0x8fc2f985d903ca 0x94106822c804b))))) (q (q (q (q (w 0x99c30e86010262 0x13bc01981cd002e 0x8f41c783c3047e 0x1540e740178742) (w 0x96144861d0c02 0xf04019c0a10a7d 0xa7c05c4017802e 0x17cc01285d880ab)) (q (w 0x81c2004025847e 0xe441c982bb0136 0x11f40498519074a 0xdec20683d90b9e) (w 0x8841da408b86fe 0x10410b40938bfe 0x54229404183ba 0x2660f480c4812b))) (q (q (w 0xe12008c0110a21 0x7f419f40a1848a 0x24425540af8622 0x8dc02540918952) (w 0x71417440498092 0x2e430f86288173 0x512062c2e1038a 0x942066c2990542)) (q (w 0xb3402f40e1858e 0x4c60f381c880bf 0x4520a2c2e10381 0xdcc05a411586ea) (w 0x4ae1ba812a816b 0x31c05e81390181 0x37c02980bc8183 0xdd40d585d080a7)))) (q (q (q (w 0x1e603c8624817b 0x14c2063c2c70049 0xbfc058413987ae 0x66e0c585608163) (w 0x32e0e280cb027d 0x66c25b827d0b0d 0x2c40c2823c833f 0x56423b841f07fa)) (q (w 0x3842e384e704c2 0x165413b85a30776 0xec2b085b7033e 0x66c25b81390b0e) (w 0x66c13b84b68163 0xafc09f419f8b0e 0x50c01281db0586 0x4fe11f8515054a))) (q (q (w 0x2ac04386150195 0x4fc268801300d6 0x139c23b841f07ce 0xeec11f80e10b8e) (w 0xf1c2a4819f0b46 0x66c25b85870076 0x4e42b080b102b2 0x2c62ff812c8027)) (q (w 0x12dc009827d0b29 0xb4c14085870336 0x7d400181ec8027 0x32e170812d0a12) (w 0x6ea09cc2c70139 0x11242f880bb0136 0x55420d841d0b9e 0x6a41bf840103e6)))))) (q (q (q (q (q (w 0x127a04dc28d052e 0x14e205dc39d04b6 0x152c00b853b04fa 0x127c05d853d0776) (w 0x142200bc033073a 0xe242f140338126 0xca405c4093820a 0xe2c0a080648177)) (q (w 0x6ec11c413f85c2 0x17241d2821b02ee 0x55627f80948287 0x18ba0bbc103096d) (w 0x27c04a419b8596 0xa94267409f814a 0xf0413c8556814b 0x2b428683b1067e))) (q (q (w 0xba40f181f50326 0x3fc093813d006a 0xb842a88021003e 0x154a00fc55309e6) (w 0x2b62a8802184fa 0xb6416e85ff004a 0x354024804f025a 0x11f40df80e7091a)) (q (w 0x86426c81090242 0xf0c1bf812b028a 0x49c1ff84f30ac6 0xc4c0a080df0abe) (w 0x69407b82eb026e 0x5c17081bd0ac2 0x9fc2a84049831a 0x124073c3bb0aae)))) (q (q (q (w 0x76c195404987fe 0x3de170862905d6 0x1552073c0e707fd 0x11f401285f10116) (w 0x5bc2eb83d906aa 0x90412a806302f2 0x156c279854d0532 0x4bc19680ed0abe)) (q (w 0x2cc17082f5032e 0x6941ba83c3023a 0x15841bf818d002e 0x5ba084c0e70ac6) (w 0xc4c031821907b6 0x42409980b9043e 0x15841e181a506fe 0x39c2b1818d002e))) (q (q (w 0xbd4059822301da 0x3a084c2e1023a 0x67409980b90426 0x1554034801500b6) (w 0xbd411181090206 0x13cc170811d0166 0x8ac2af818d0322 0x5402c8370801f)) (q (w 0x1554034823f0bb2 0x3dc1cc839f0206 0xb84115800f05d6 0x3e2af80490322) (w 0x1661df827b0aad 0x18a4175820f0656 0x154c02483ff05c2 0x1641ff4069801e))))) (q (q (q (q (w 0x155202cc00f0aa6 0x17c426c808b0272 0xf6420e847d01b6 0x6941bf816f0bbe) (w 0xcb402c85610786 0x3b407c811d05ea 0x154c0a4837900d2 0x157c0738563001e)) (q (w 0x156c279854d05c2 0x3e0c680170322 0x7a42e780e30aa9 0x5a40b88461081a) (w 0x904059837102c2 0x8ac076811d027e 0xcdc2a982eb0172 0x15ac13d832d0696))) (q (q (w 0x15842ab8375034a 0xef41e080650ac6 0x5c024800f0772 0x13cc170818d07fe) (w 0x12607f80f6801f 0x3c02cc0a70325 0x1554137855280cb 0x2ee05d813280d3)) (q (w 0x6640b5800b0065 0xb8409480bb0482 0x682005c3b3075a 0x30c024832b0426) (w 0xf0c10e80690016 0x155c170856b001e 0x33c02a80b88017 0xa4c3058229098a)))) (q (q (q (w 0x4540df8063051e 0x1214241808b02de 0x38c09a80ed09b2 0x21406182eb0002) (w 0xee41a583370ac6 0x19425081a50016 0xb842ab856b065a 0x3c28e855b0a9a)) (q (w 0x158400b83750aaa 0x14c06082ea8017 0xce06c82a500fa 0xb8401a81970195) (w 0x2fa024c3bb0782 0x84c03782d100ba 0x37c19581f503f2 0x12409381af0186))) (q (q (w 0x64c02b80d90066 0x2c16983c10776 0x1542005c00f05c2 0x5b41c3855504ee) (w 0xc427f400b8016 0x1ec062403183d2 0x118402d8133038a 0x8fc018813109e6)) (q (w 0x180a018c2e1001e 0xc61708031035a 0xce0b6827d070d 0x2c2a880310aa6) (w 0xd2c2b585568093 0x66202ac2e10782 0x4a401a833f02d6 0x1541958049024e))))))))) (q (q (q (q (q (q (q (w 0xbac1078133048a 0x14240f380050c52 0x2c00782e10006 0x9c08a84628093) (w 0x155c0ac81a5051e 0xc42a98561028a 0x157c180801701da 0x3f407d80c300aa)) (q (w 0x2c2a8851d0092 0xc28482f1065a 0xd12013c00f05c2 0x12340ad80390152) (w 0x9c0a681510096 0x7400d80ed065a 0x14742af83010626 0x154195820b0aa2))) (q (q (w 0xb8400780fb0186 0x181a00dc04901fa 0x6c0ff801d86fe 0x30c18980550abe) (w 0x12407e80fb002e 0x1584007851d05c2 0x3404782188037 0x3bc1c3816d04c6)) (q (w 0xc040ac84d9094a 0xf04230855f042a 0x49c080810d06fe 0xbd42b381ff0aae) (w 0x1474170856b006a 0x3c00585510ac2 0x764029400d8036 0x49c02b80c301b2)))) (q (q (q (w 0x7a40cb82d308c2 0xb8406583c303ce 0xc400f800d0036 0x3600781930016) (w 0xeec007c11f0aad 0x3200dc00b0062 0xc42a9801b0066 0x3600585510682)) (q (w 0x342af83c1001d 0x47a005c00b0062 0x2c1df85570496 0x15541398550801b) (w 0x155c00685530062 0x161a005c00b077e 0x62c25b800d84fe 0x7e0c584a88037))) (q (q (w 0x5c404e835b0275 0x11f407183d90956 0xdd408a85e90906 0x9e0008497034a) (w 0x18c255808b02dd 0x90422b82550132 0x12a424a80b900c2 0x9c145828f0526)) (q (w 0x12c425c8001092e 0x5c0d2837501ba 0x8c07680e5030a 0xc42013c2e105d6) (w 0x175c1348031850e 0x2dc22b8167048e 0x9c13a851f0132 0x3940118129026a))))) (q (q (q (q (w 0xd2c17482eb0186 0xcdc00d81890316 0x15ac196818504be 0x103c2c5401b85c2) (w 0x26428f4027805e 0x7840dc402f85c2 0xce17081a1020e 0x108423380710af1)) (q (w 0x148c2c981590822 0x9c01780950066 0xeb41d88189065a 0x6c1e182e10ad6) (w 0x5c13d81a505a6 0x252013c275030a 0xbe170840f0066 0x25a006c0270019))) (q (q (w 0xb842b583ad005e 0x3400d82d30786 0x9cc255401b8316 0x3400d8099094e) (w 0x30a006c2e10316 0x42c049401b8656 0x4b40c081ca804f 0xb842b582f7006b)) (q (w 0x162412c84dc8073 0x9fc04b40498a42 0x2840be815d0092 0x30c19280f50012) (w 0xe40f38197024e 0x34170856b065a 0x24201cc1850312 0xedc01c40498a3e)))) (q (q (q (w 0xe600681030092 0xe425a827b0b25 0xe6005818b0016 0xe7c20781a10129) (w 0xcfc09380c30732 0x62404c823f0262 0x12aa024c2e1030a 0x12e00681030a3e)) (q (w 0x62c02583b70091 0x34170856b0072 0x2c00683bd0016 0x59c12385d6801b) (w 0xe6170809908ae 0x2c2024c18104d5 0x4f407f81f50006 0xb842b786290232))) (q (q (w 0x5bc1ed83908007 0x6cc0d2804b86fe 0x5c1ba85930b8a 0x694036804a80a7) (w 0xdd42bc85890097 0xe4415580f280ab 0x165c0d2815906fe 0xdd402a830104fa)) (q (w 0x12e202ac0170026 0x4c0298055003a 0x3b409e80ff035a 0x5c2b783130c52) (w 0x14ca00ec1850316 0x7424e85230096 0x62c1e1801306ea 0x6b40768313002e)))))) (q (q (q (q (q (w 0x6142b7813d01fe 0x9f42be401d8c52 0xefc256804b8b1a 0x3fc0d6818b00a7) (w 0x18a40c2856f027a 0xdbc132818280ab 0x42c049812302fe 0xb8402a801d0742)) (q (w 0x15bc314813d0022 0xec40c0826c803b 0xd417082f305ee 0xb8400e82f705e6) (w 0x65c093801a803b 0x99400481990142 0x5f40c080b303ce 0x1d404f818505c2))) (q (q (w 0x74170809f03be 0x2840ca83c2806b 0x15e0ef800880ab 0x30c09480530621) (w 0x78c123820f06e2 0x1540e28057012a 0x6140c5809902f6 0x159c17a8035003a)) (q (w 0x14e17082f303ce 0x49c17283ad032d 0xb8417580c30072 0x14dc26f4055830a) (w 0x18bc0ae85af0562 0x16ac0ac802b0336 0x49c0cb40578a4e 0xefc1dd801b025a)))) (q (q (q (w 0x72c02a820f00ae 0x7401a8053065a 0x2c006818505c2 0x10741b0862a803b) (w 0xdd40ac84110bde 0x140f64035834a 0x14e01783710492 0x2bc2b9817b03fa)) (q (w 0x4a40cb8145067e 0xb841df801b024e 0x40c1e14055830a 0x83c02a40578b32) (w 0x7d401781ec80ab 0x65c19f80af0ae6 0x30c01181270252 0x15c1df805505d6))) (q (q (w 0xbe0c2818b05c2 0xbc1dd860f0959 0x9c001402f8316 0x46401981f90492) (w 0x3fc002801105c2 0x18a40c2856f027a 0x40c1df85988007 0x4a41888052800b)) (q (w 0x17fc0fa81fd0036 0xbcc2b3810f02f6 0x14001802f05ea 0x740c282e10316) (w 0x1432001c00b001a 0x8c01c80b70062 0x4a419082e905d6 0xaa002c2e104be))))) (q (q (q (q (w 0x41418f81650886 0x6140a780050186 0x141c1de82e1059e 0x62c256860f0782) (w 0x3400580030782 0x1282001c00b0312 0x6242ab819104fe 0x82002c1890aa2)) (q (w 0x154413b8555047e 0x3613e85508017 0x2e0c4800b07fd 0x2f403186230989) (w 0x734099401b82e6 0x9dc15082990aaa 0xd8c17181d504a6 0x112c00685530036))) (q (q (w 0x86423e847907b2 0x15841bf8315034a 0xddc1dd83bf0ac6 0xbec0c683ff002e) (w 0x157c002800b0aa2 0x1600181890ab2 0x12942b1837f098d 0x9426c8425058a)) (q (w 0x9dc2aa80c70102 0x15641b98315071e 0xa9404684c48017 0xc5428e800b0516) (w 0x16422c85570ab2 0xc2af80050022 0xefc2ab400b8aa2 0x29c002819308b2)))) (q (q (q (w 0x1582005c00b0ac2 0x14742af85db0402 0x360018559000a 0x17c30b86150265) (w 0x179c26c806301a6 0xedc2ab85630222 0x131411f818f077e 0x176c2b08621049a)) (q (w 0x155400185590a3a 0x2c2508387001a 0x3a005c0050abe 0x14742ed8561077e) (w 0x157c00280a7070e 0x3600580030ab2 0x34250800b0159 0xeac03b80ea8017))) (q (q (w 0x62c005400d847e 0xe1c00285db093a 0x3c0c584ae801f 0x112007c00b0006) (w 0x36c299401b8bb6 0x38401284d5058a 0x149413b8520803b 0x4423e81bf003a)) (q (w 0x8615285db034a 0x8422383bb0a65 0x6c29185db034a 0x9dc2cd401b8bb6) (w 0x166a011c0e10043 0x2ac043808909fe 0x1384208841f07ce 0x95400a80630046))))))) (q (q (q (q (q (q (w 0xec15280790be6 0x8200ac1a50afe 0x562bf8015047e 0x542c7827d0afd) (w 0x14001801b0a52 0x5a00ac00f0016 0x2c00a801b830a 0x860c2800a802b)) (q (w 0x8fc00e81cd0199 0x6ac0df82770a4a 0x8fc13b8524803b 0x52c0ea828b04a6) (w 0x74227847d082e 0x1304290831505f6 0x3842cd401d8a52 0x6dc28c84e10576))) (q (q (w 0xa3404d8143065e 0x5cc033835b02c6 0xc5c2e785df0892 0xd420d841d0632) (w 0x16e40ac837f03d6 0xaf42b685b10776 0x5c1ba806b0356 0x962ed84cc8047)) (q (w 0xc00e80170046 0x3c002800b0022 0x460108017002a 0x176c0ac83d50b1d) (w 0x94260401d80a2 0x8400b8011003a 0x14001800f002a 0x3c1df8012801f)))) (q (q (q (w 0x9f40c584b4801f 0x74a008c5930b0a 0x17a4267847d07b2 0x560d2828b054a) (w 0x7607885df0461 0x16840c582770969 0xa2c05a4021847e 0x11c01f4023803a)) (q (w 0x824108804d009e 0x17cc27281e501aa 0xddc00a80db04a6 0x54c01b841d034a) (w 0x3c425a83fb01e6 0x14bc11785850b6a 0x161401083bb0b8a 0xefc00980110316))) (q (q (w 0x74c0524015802e 0x12d400a85df003a 0x440d2822f0316 0x5c07883bf0026) (w 0x3c0c2852f0b6a 0x3e00580050006 0x17cc008c09f02a9 0x1612009c2ad033a)) (q (w 0x16ac0c584b504fe 0x166a00ac00f0016 0x762ed857f04e6 0x7600e82750b45) (w 0x5c00e81030a3d 0x2c0c2818b002a 0x176c0bb401d8006 0xc00e84af0956))))) (q (q (q (q (w 0x61400b818b002a 0x9cc292401d8016 0x76002801d0a42 0x71c2f280290235) (w 0x3c420e83fb0822 0x129a010c15905fa 0x7540ba801f03ae 0x186404b402580c6)) (q (w 0x176c25b81a3092a 0x840128481095e 0x5c00e825d01d2 0xc25782fd030a) (w 0x2c0c5849d002a 0x1252012c063000a 0x8fc0094027840a 0x9401380970027))) (q (q (w 0x127425785db096e 0x62c00a80050006 0x740058185002e 0x2411282f8804b) (w 0x9ac13380110302 0x9ec2bc40098736 0xb2008c02504fe 0x9e00b81a30bce)) (q (w 0xaa406b81e70011 0xb9c0ea823504a6 0x177c1af803d06c6 0xddc07882fd0042) (w 0x540018027099a 0x9740748185002e 0x2c00e8011047e 0x9fc2644009804a)))) (q (q (q (w 0x61400b800900d6 0x1062004c0250016 0x80c2f981b10466 0x13fc1588083028e) (w 0x34c300826b0c2a 0x68c035811109aa 0x14a4260853306ee 0x5c00280030012)) (q (w 0x44009823f030a 0xedc0058025003a 0x15fc2ed85868013 0x9400483af04fe) (w 0x2c00a8185002e 0x12b2004c003000a 0x462be827d0316 0x61c0ea81750b19))) (q (q (w 0xbf42f3824f00c6 0x40c2cc8159002e 0x7600b85db0b5a 0x68c26580130095) (w 0x16b40818599003a 0x61425680170bb6 0x242d285270316 0x14005800f002a)) (q (w 0x6401f40058006 0x26021823b0192 0x180427f802b024a 0x28c0ae822701a2) (w 0x124426f81530202 0x182c06d80f3022e 0xec011841d07f6 0x44c078850705fe)))))) (q (q (q (q (w 0x16bc0c584ad047e 0xd0414081a50772 0x1694008858d077a 0x15f400285570006) (w 0x15f40c581568017 0x2e2ab800b0b32 0x155c00581890a4d 0x141e085570036)) (q (w 0x63c22c84a08017 0x4608f800a801f 0x32009c2730015 0x13fc30a812500fe) (w 0x426c80d300be 0x8fc1dc85630326 0xc0b680130aaa 0x44c279800b000a))) (q (q (w 0x3c00b400d8022 0x1472006c00b001a 0x2c13f800d07fe 0xef42b0400d8aa2) (w 0x122006c005001a 0x3e006800b0106 0x32008c1890019 0x9e400540138316)) (q (w 0x5413d84a6802b 0x10200ac00b0026 0x123c145842d069a 0x182c2f481670b96) (w 0x6c420e847d0306 0x5bc10185df07b2 0x494158832300c6 0x3440ae860103e2)))) (q (q (q (w 0x69407884dd0146 0x5c29084db0002 0x6140c4800f089a 0x13ec2bc8373047e) (w 0x14001857f0af6 0x5e00a800d0016 0x2200cc27f0015 0x1cc092848702be)) (q (w 0x574068860b0c02 0x8c24b841d0146 0x3c1c384eb0002 0xbfc226823f07a6) (w 0x1c257849d003e 0x3400580030032 0x600b8015000a 0x2c000827f0955))) (q (w 0x34008818b002e 0x4c13f84b68003 0xef400580010b0e 0x2c1398001800a) (w 0x4005827506fa 0x40fd800a8003 0x50772 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1465561 : (runProg 5 (evenMask 217) (s1465561,get4 s1465561 0) p1465561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h64 h100 h115 h116 h122 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) 124)
  have u92 := (R u124 (R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1465561 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R Z1904 u69 69) 101),Z3517,(R (R u1 Z18 1) u5 5)⟩,⟨Z504,(R (R u44 Z2247 44) u60 60),Z3881,Z504⟩,⟨Z936,Z2666,Z3997,Z936⟩,⟨(R u92 Z1375 92),(R u57 Z3117 57),(R Z4108 u100 100),(R u92 Z1375 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1995 101),Z3617,(R u65 Z70 65)⟩,⟨Z556,Z2366,(R Z3924 u27 27),Z556⟩,⟨(R u92 Z1023 92),Z2792,(R Z4022 u100 100),(R u92 Z1023 92)⟩,⟨(R u32 Z1511 32),Z3211,Z4129,(R u32 Z1511 32)⟩⟩,⟨⟨Z286,(R u121 Z2096 121),Z3756,Z286⟩,⟨Z723,Z2412,Z3943,Z723⟩,⟨(R u85 Z1112 85),Z2859,Z4042,(R u85 Z1112 85)⟩,⟨(R Z1601 u96 96),(R u128 (R u124 Z3307 124) 128),Z4160,(R Z1601 u96 96)⟩⟩,⟨⟨Z455,Z2196,Z3823,Z455⟩,⟨(R u21 (R u1 Z847 1) 21),(R u121 (R u115 Z2516 115) 121),Z3973,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1235,(R u57 Z2925 57),(R Z4063 u27 27),Z1235⟩,⟨Z1758,Z3385,Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 Z1932 101),Z3524,(R u65 Z23 65)⟩,⟨Z519,(R u101 Z2320 101),Z3896,Z519⟩,⟨(R u115 Z972 115),(R u37 (R u21 Z2716 21) 37),Z4002,(R u115 Z972 115)⟩,⟨(R u124 (R u92 Z1429 92) 124),(R u121 Z3144 121),(R Z4113 u100 100),(R u124 (R u92 Z1429 92) 124)⟩⟩,⟨⟨(R u1 Z91 1),Z2011,Z3632,(R u1 Z91 1)⟩,⟨(R u44 Z569 44),Z2372,Z3929,(R u44 Z569 44)⟩,⟨(R u85 Z1062 85),Z2798,Z4026,(R u85 Z1062 85)⟩,⟨(R u32 Z1516 32),(R Z3235 u64 64),Z4136,(R u32 Z1516 32)⟩⟩,⟨⟨Z335,Z2112,Z3776,Z335⟩,⟨Z759,Z2417,(R Z3949 u100 100),Z759⟩,⟨(R u21 Z1142 21),(R Z2885 u64 64),Z4048,(R u21 Z1142 21)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3319,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z469,(R (R Z2219 u108 108) u123 123),Z3830,Z469⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2588 u116 116) u122 122),Z3981,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u121 Z1280 121),(R u121 Z2940 121),Z4084,(R u121 Z1280 121)⟩,⟨(R u115 Z1811 115),Z3441,(R u115 Z1811 115),(R u115 Z1811 115)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1938 101),Z3566,(R u65 Z31 65)⟩,⟨Z543,Z2344,Z3909,Z543⟩,⟨Z983,(R u101 (R u85 Z2746 85) 101),Z4010,Z983⟩,⟨(R u124 (R u92 Z1440 92) 124),(R Z3180 u64 64),Z4118,(R u124 (R u92 Z1440 92) 124)⟩⟩,⟨⟨(R u65 Z128 65),Z2026,Z3668,(R u65 Z128 65)⟩,⟨Z621,Z2382,Z3934,Z621⟩,⟨(R u85 Z1068 85),Z2815,Z4032,(R u85 Z1068 85)⟩,⟨Z1553,(R u128 Z3245 128),Z4142,Z1553⟩⟩,⟨⟨(R u1 Z408 1),Z2142,Z3793,(R u1 Z408 1)⟩,⟨Z808,Z2434,Z3959,Z808⟩,⟨(R u85 Z1171 85),(R u57 Z2914 57),(R (R Z4053 u27 27) u100 100),(R u85 Z1171 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3327,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z478,(R u44 Z2225 44),Z3866,Z478⟩,⟨Z898,(R u115 Z2639 115),(R Z3985 u27 27),Z898⟩,⟨(R Z1310 u28 28),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4093,(R Z1310 u28 28)⟩,⟨(R u44 Z1836 44),Z3488,(R u44 Z1836 44),(R u44 Z1836 44)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 Z1961 37),Z3613,(R u65 Z63 65)⟩,⟨Z548,Z2356,Z3920,Z548⟩,⟨(R Z1014 u28 28),Z2768,Z4016,(R Z1014 u28 28)⟩,⟨(R u85 Z1493 85),(R u128 Z3186 128),Z4124,(R u85 Z1493 85)⟩⟩,⟨⟨Z160,Z2047,Z3725,Z160⟩,⟨Z648,Z2394,Z3939,Z648⟩,⟨(R u85 Z1107 85),(R u115 Z2839 115),(R Z4038 u100 100),(R u85 Z1107 85)⟩,⟨Z1591,(R u128 (R u124 Z3295 124) 128),Z4147,Z1591⟩⟩,⟨⟨(R u65 Z440 65),(R Z2168 u122 122),Z3816,(R u65 Z440 65)⟩,⟨Z816,(R u128 Z2469 128),(R Z3965 u27 27),Z816⟩,⟨(R u32 Z1200 32),(R u57 Z2921 57),(R Z4057 u27 27),(R u32 Z1200 32)⟩,⟨Z1734,Z3339,Z1734,Z1734⟩⟩,⟨⟨Z492,(R u44 Z2234 44),Z3876,Z492⟩,⟨Z925,(R (R (R u115 Z2645 115) u116 116) u123 123),(R Z3993 u100 100),Z925⟩,⟨(R u92 Z1317 92),(R u57 Z2956 57),(R Z4103 u100 100),(R u92 Z1317 92)⟩,⟨(R u101 Z1891 101),Z3500,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 Z1906 37),Z3519,(R u65 Z19 65)⟩,⟨Z505,(R u101 Z2304 101),Z3882,Z505⟩,⟨(R (R Z962 u27 27) u51 51),(R (R Z2668 u51 51) u60 60),Z3998,(R (R Z962 u27 27) u51 51)⟩,⟨(R Z1393 u123 123),(R u57 Z3118 57),(R Z4109 u100 100),(R Z1393 u123 123)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1996 101),Z3618,(R u65 Z71 65)⟩,⟨Z557,Z2367,Z3926,Z557⟩,⟨(R u21 Z1044 21),Z2795,Z4023,(R u21 Z1044 21)⟩,⟨(R u32 Z1512 32),(R Z3232 u64 64),Z4131,(R u32 Z1512 32)⟩⟩,⟨⟨Z289,(R u121 Z2100 121),Z3759,Z289⟩,⟨(R Z747 u16 16),Z2413,Z3944,(R Z747 u16 16)⟩,⟨Z1128,Z2860,Z4044,Z1128⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u128 (R Z3314 u96 96) 128),Z4163,(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩,⟨⟨Z459,Z2207,Z3827,Z459⟩,⟨(R u21 (R u1 Z849 1) 21),Z2562,Z3975,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u57 Z1242 57),(R u57 Z2927 57),(R Z4064 u27 27),(R u57 Z1242 57)⟩,⟨(R Z1760 u100 100),Z3388,(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1934 101),Z3525,(R u65 Z25 65)⟩,⟨Z530,Z2329,Z3897,Z530⟩,⟨(R u115 Z980 115),(R u101 (R u85 Z2736 85) 101),Z4007,(R u115 Z980 115)⟩,⟨(R u124 (R u92 Z1430 92) 124),(R u121 Z3150 121),Z4114,(R u124 (R u92 Z1430 92) 124)⟩⟩,⟨⟨(R u1 Z99 1),Z2019,Z3661,(R u1 Z99 1)⟩,⟨(R (R Z586 u16 16) u28 28),Z2373,Z3930,(R (R Z586 u16 16) u28 28)⟩,⟨(R u85 Z1064 85),Z2803,Z4028,(R u85 Z1064 85)⟩,⟨Z1519,(R Z3236 u64 64),Z4137,Z1519⟩⟩,⟨⟨Z402,Z2117,Z3778,Z402⟩,⟨Z773,Z2420,Z3952,Z773⟩,⟨(R u21 Z1145 21),(R u128 Z2887 128),Z4049,(R u21 Z1145 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3321,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z471,(R (R Z2220 u108 108) u123 123),Z3833,Z471⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2589 u116 116) u122 122),Z3982,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1282,(R u121 Z2942 121),Z4086,Z1282⟩,⟨(R Z1813 u100 100),Z3446,(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1939 101),Z3568,(R u65 Z32 65)⟩,⟨Z544,Z2345,Z3914,Z544⟩,⟨Z989,Z2753,Z4013,Z989⟩,⟨(R (R u92 Z1441 92) u96 96),(R Z3181 u64 64),Z4120,(R (R u92 Z1441 92) u96 96)⟩⟩,⟨⟨(R u65 Z129 65),Z2028,Z3670,(R u65 Z129 65)⟩,⟨Z622,Z2385,Z3935,Z622⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2829 u51 51),Z4033,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u32 Z1557 32),(R u128 Z3246 128),Z4143,(R u32 Z1557 32)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z2164 u108 108) u122 122),Z3797,(R u1 Z411 1)⟩,⟨Z810,Z2435,Z3962,Z810⟩,⟨Z1182,(R u57 Z2915 57),(R Z4054 u27 27),Z1182⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3328,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z479,(R u44 Z2228 44),Z3868,Z479⟩,⟨Z901,(R (R (R u115 Z2641 115) u116 116) u123 123),(R Z3986 u27 27),Z901⟩,⟨(R Z1311 u28 28),(R u57 Z2951 57),Z4096,(R Z1311 u28 28)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3489,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 Z1972 37),Z3614,(R u65 Z64 65)⟩,⟨Z550,Z2359,Z3921,Z550⟩,⟨(R Z1015 u28 28),Z2776,Z4017,(R Z1015 u28 28)⟩,⟨Z1500,(R u128 Z3187 128),Z4125,Z1500⟩⟩,⟨⟨Z161,Z2053,Z3726,Z161⟩,⟨Z678,Z2399,Z3940,Z678⟩,⟨(R u85 Z1108 85),(R u115 Z2849 115),Z4039,(R u85 Z1108 85)⟩,⟨Z1592,(R u128 (R u124 Z3296 124) 128),Z4154,Z1592⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2169 u108 108) u122 122),Z3818,(R u65 Z446 65)⟩,⟨Z830,(R u128 Z2471 128),Z3968,Z830⟩,⟨Z1201,(R u57 Z2922 57),(R Z4059 u27 27),Z1201⟩,⟨Z1755,Z3341,Z1755,Z1755⟩⟩,⟨⟨Z495,(R u44 Z2236 44),Z3878,Z495⟩,⟨Z928,Z2659,(R Z3994 u100 100),Z928⟩,⟨(R u92 Z1369 92),(R u57 Z3011 57),(R Z4104 u100 100),(R u92 Z1369 92)⟩,⟨(R u101 Z1894 101),Z3509,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u37 Z1908 37),Z3521,(R u65 Z21 65)⟩,⟨Z506,(R u101 Z2310 101),Z3886,Z506⟩,⟨(R u115 Z969 115),(R (R Z2672 u51 51) u60 60),Z3999,(R u115 Z969 115)⟩,⟨(R u124 (R u92 Z1424 92) 124),(R u121 Z3137 121),(R Z4110 u100 100),(R u124 (R u92 Z1424 92) 124)⟩⟩,⟨⟨Z88,(R u101 Z1998 101),Z3619,Z88⟩,⟨Z558,Z2368,Z3927,Z558⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2796,Z4024,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u32 Z1513 32),(R Z3233 u64 64),Z4133,(R u32 Z1513 32)⟩⟩,⟨⟨(R Z323 u5 5),(R u121 Z2102 121),Z3762,(R Z323 u5 5)⟩,⟨(R Z748 u16 16),Z2414,(R Z3945 u27 27),(R Z748 u16 16)⟩,⟨(R u21 Z1133 21),(R Z2881 u64 64),Z4045,(R u21 Z1133 21)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3317,Z4164,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z462,Z2211,Z3828,Z462⟩,⟨(R u85 (R u65 Z862 65) 85),Z2563,Z3977,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u121 Z1274 121),(R u57 Z2928 57),(R Z4080 u100 100),(R u121 Z1274 121)⟩,⟨(R Z1761 u100 100),Z3412,(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 Z1936 101),Z3563,(R u65 Z26 65)⟩,⟨Z539,Z2339,(R Z3902 u27 27),Z539⟩,⟨(R u115 Z981 115),(R u101 (R u85 Z2742 85) 101),Z4008,(R u115 Z981 115)⟩,⟨(R u124 (R u92 Z1435 92) 124),Z3155,Z4115,(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨(R u1 Z101 1),Z2022,Z3663,(R u1 Z101 1)⟩,⟨(R u92 Z594 92),Z2374,Z3931,(R u92 Z594 92)⟩,⟨(R u85 Z1065 85),Z2806,Z4029,(R u85 Z1065 85)⟩,⟨Z1520,(R u128 Z3239 128),Z4139,Z1520⟩⟩,⟨⟨Z403,(R u44 Z2130 44),Z3780,Z403⟩,⟨Z775,Z2421,Z3953,Z775⟩,⟨(R u85 Z1159 85),(R u128 Z2893 128),(R Z4051 u27 27),(R u85 Z1159 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3322,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z475,(R (R Z2221 u108 108) u123 123),Z3854,Z475⟩,⟨Z883,(R (R Z2591 u116 116) u122 122),Z3983,Z883⟩,⟨Z1288,(R u121 Z2943 121),Z4087,Z1288⟩,⟨(R u44 Z1829 44),Z3449,(R u44 Z1829 44),(R u44 Z1829 44)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1941 101),Z3569,(R (R u65 Z34 65) u69 69)⟩,⟨Z545,Z2348,Z3918,Z545⟩,⟨(R Z1011 u28 28),Z2764,Z4014,(R Z1011 u28 28)⟩,⟨(R u85 Z1481 85),(R Z3182 u64 64),Z4122,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z130 65),Z2030,Z3713,(R u65 Z130 65)⟩,⟨(R Z643 u5 5),Z2388,Z3936,(R Z643 u5 5)⟩,⟨Z1076,(R u115 Z2837 115),(R Z4034 u27 27),Z1076⟩,⟨(R u32 Z1562 32),(R Z3263 u123 123),Z4144,(R u32 Z1562 32)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2166 u108 108) u122 122),Z3799,(R u65 Z434 65)⟩,⟨Z812,(R (R Z2459 u16 16) u64 64),Z3963,Z812⟩,⟨(R u32 Z1197 32),(R u57 Z2918 57),(R Z4055 u27 27),(R u32 Z1197 32)⟩,⟨Z1712,Z3331,Z1712,Z1712⟩⟩,⟨⟨Z481,(R u44 Z2230 44),Z3874,Z481⟩,⟨Z906,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3990,Z906⟩,⟨(R Z1312 u28 28),(R u57 Z2953 57),Z4100,(R Z1312 u28 28)⟩,⟨(R u101 Z1889 101),Z3493,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u37 Z1974 37),Z3615,(R u65 Z67 65)⟩,⟨Z551,Z2361,Z3922,Z551⟩,⟨(R u92 Z1017 92),Z2777,(R Z4018 u27 27),(R u92 Z1017 92)⟩,⟨(R u32 Z1501 32),(R u128 Z3188 128),Z4127,(R u32 Z1501 32)⟩⟩,⟨⟨Z163,(R Z2060 u100 100),Z3727,Z163⟩,⟨Z719,Z2401,Z3941,Z719⟩,⟨(R u85 Z1109 85),(R u115 Z2850 115),Z4040,(R u85 Z1109 85)⟩,⟨Z1596,(R u128 (R u124 Z3301 124) 128),Z4155,Z1596⟩⟩,⟨⟨(R u65 Z449 65),Z2170,Z3820,(R u65 Z449 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u128 Z2475 128),(R Z3969 u100 100),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u32 Z1202 32),(R u57 Z2923 57),(R Z4060 u27 27),(R u32 Z1202 32)⟩,⟨Z1756,Z3351,Z1756,Z1756⟩⟩,⟨⟨Z498,(R u44 Z2238 44),Z3879,Z498⟩,⟨Z929,Z2660,Z3995,Z929⟩,⟨(R u92 Z1370 92),Z3105,(R Z4105 u100 100),(R u92 Z1370 92)⟩,⟨(R u101 Z1895 101),Z3510,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 Z1913 37),Z3522,(R u65 Z22 65)⟩,⟨Z512,(R u101 Z2316 101),Z3895,Z512⟩,⟨(R u115 Z971 115),(R u37 (R u21 Z2710 21) 37),Z4000,(R u115 Z971 115)⟩,⟨(R u92 Z1428 92),(R u121 Z3138 121),(R Z4112 u100 100),(R u92 Z1428 92)⟩⟩,⟨⟨(R u1 Z90 1),Z2009,Z3620,(R u1 Z90 1)⟩,⟨Z565,Z2370,(R Z3928 u100 100),Z565⟩,⟨(R u85 Z1060 85),Z2797,Z4025,(R u85 Z1060 85)⟩,⟨(R u32 Z1515 32),(R Z3234 u64 64),Z4135,(R u32 Z1515 32)⟩⟩,⟨⟨Z331,(R u121 Z2106 121),Z3763,Z331⟩,⟨(R Z749 u16 16),Z2415,Z3948,(R Z749 u16 16)⟩,⟨(R u21 Z1140 21),(R Z2884 u64 64),Z4046,(R u21 Z1140 21)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3318,Z4167,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z465,(R (R Z2217 u108 108) u123 123),Z3829,Z465⟩,⟨(R u85 (R u65 Z868 65) 85),Z2565,Z3979,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u121 Z1277 121),(R u57 Z2929 57),Z4082,(R u121 Z1277 121)⟩,⟨(R u115 Z1808 115),Z3434,(R u115 Z1808 115),(R u115 Z1808 115)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z1937 101),Z3564,(R u65 Z27 65)⟩,⟨Z542,Z2341,(R Z3906 u100 100),Z542⟩,⟨(R u115 Z982 115),(R u101 (R u85 Z2745 85) 101),Z4009,(R u115 Z982 115)⟩,⟨(R u124 (R u92 Z1436 92) 124),Z3158,Z4116,(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨(R u1 Z102 1),Z2025,Z3665,(R u1 Z102 1)⟩,⟨Z618,Z2379,Z3932,Z618⟩,⟨(R u85 Z1066 85),Z2814,Z4030,(R u85 Z1066 85)⟩,⟨(R Z1548 u96 96),(R u128 Z3240 128),Z4140,(R Z1548 u96 96)⟩⟩,⟨⟨Z405,(R u44 Z2132 44),Z3783,Z405⟩,⟨Z804,Z2426,Z3957,Z804⟩,⟨(R u85 Z1168 85),(R Z2908 u116 116),(R Z4052 u27 27),(R u85 Z1168 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3325,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z476,(R u44 Z2224 44),Z3861,Z476⟩,⟨Z894,(R u115 Z2636 115),Z3984,Z894⟩,⟨(R Z1309 u28 28),(R u121 Z2944 121),Z4088,(R Z1309 u28 28)⟩,⟨(R u44 Z1835 44),Z3460,(R u44 Z1835 44),(R u44 Z1835 44)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1957,Z3570,(R u1 Z43 1)⟩,⟨Z547,Z2349,Z3919,Z547⟩,⟨(R Z1013 u28 28),Z2767,Z4015,(R Z1013 u28 28)⟩,⟨(R u85 Z1490 85),(R Z3184 u64 64),Z4123,(R u85 Z1490 85)⟩⟩,⟨⟨Z158,Z2046,Z3716,Z158⟩,⟨Z645,Z2392,Z3938,Z645⟩,⟨(R u85 Z1106 85),(R u115 Z2838 115),Z4037,(R u85 Z1106 85)⟩,⟨(R u32 Z1563 32),(R u128 (R u124 Z3291 124) 128),Z4146,(R u32 Z1563 32)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2167 u108 108) u122 122),Z3810,(R u65 Z437 65)⟩,⟨Z814,(R u128 Z2464 128),Z3964,Z814⟩,⟨(R u32 Z1199 32),(R u57 Z2919 57),(R Z4056 u27 27),(R u32 Z1199 32)⟩,⟨Z1726,Z3333,Z1726,Z1726⟩⟩,⟨⟨Z489,(R u44 Z2232 44),Z3875,Z489⟩,⟨Z922,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3992,Z922⟩,⟨(R Z1314 u28 28),(R u57 Z2955 57),Z4102,(R Z1314 u28 28)⟩,⟨(R u101 Z1890 101),Z3495,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1988 101),Z3616,(R u65 Z69 65)⟩,⟨Z554,Z2362,Z3923,Z554⟩,⟨(R u92 Z1020 92),Z2791,Z4021,(R u92 Z1020 92)⟩,⟨(R u32 Z1504 32),(R u128 Z3198 128),Z4128,(R u32 Z1504 32)⟩⟩,⟨⟨(R Z191 u100 100),(R u121 Z2093 121),Z3729,(R Z191 u100 100)⟩,⟨Z721,Z2409,Z3942,Z721⟩,⟨(R u85 Z1111 85),Z2856,Z4041,(R u85 Z1111 85)⟩,⟨Z1597,(R u128 (R u124 Z3302 124) 128),Z4159,Z1597⟩⟩,⟨⟨(R u65 Z450 65),(R u44 Z2171 44),Z3821,(R u65 Z450 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2483 u108 108),Z3972,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1224,(R u57 Z2924 57),(R Z4061 u27 27),Z1224⟩,⟨Z1757,Z3352,Z1757,Z1757⟩⟩,⟨⟨Z500,(R u44 Z2241 44),Z3880,Z500⟩,⟨Z930,Z2663,Z3996,Z930⟩,⟨(R u92 Z1372 92),(R u57 Z3106 57),(R Z4106 u100 100),(R u92 Z1372 92)⟩,⟨(R u101 Z1898 101),Z3512,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1465561 ok1465561)
