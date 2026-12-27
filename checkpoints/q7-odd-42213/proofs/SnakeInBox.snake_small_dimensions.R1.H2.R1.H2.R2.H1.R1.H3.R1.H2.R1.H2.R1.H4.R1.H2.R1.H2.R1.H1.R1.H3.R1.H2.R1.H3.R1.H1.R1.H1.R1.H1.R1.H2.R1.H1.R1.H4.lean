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
private def s1465863 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 990910679573217428) (lf 17248936159)) (node (lf 96217938927759) (lf 846777897163571348) (lf 123709890977949) (lf 3375413)) (node (lf 118207768879251) (lf 105015642808479) (lf 129757741613220) (lf 3375485)) (node (lf 811043) (lf 1053962173398220994) (lf 1153054011731607728) (lf 131951999451166))) (node (node (node (lf 4630814725) (lf 125358687682646) (lf 4630814725) (lf 4630814725)) (lf 4228243471) (lf 119311441649815) (lf 3162371)) (node (lf 10403094675) (lf 101717107974313) (lf 53332690034775) (lf 3342661)) (node (lf 7896026205551489900678) (lf 1859779) (lf 1925347) (lf 117657408552976)) (node (lf 99517145063557) (lf 15906480269) (lf 111830139851395718072385586) (lf 15033720928))) (node (node (node (lf 11208302727) (lf 16912449643) (lf 11208302727) (lf 11208302727)) (lf 7583703085) (lf 1777879) (lf 3408135)) (node (lf 46730922074117) (lf 16845889723) (lf 14967038111) (lf 3408215)) (node (lf 87421711769747) (lf 8412670172895966150788) (lf 139104127590573) (lf 125354526933016)) (node (lf 12282306727) (lf 62128917192781) (lf 2097336) (lf 123156577386536))) (node (node (lf 9731907717) (lf 12148170899) (lf 16846151899) (lf 3211559)) (node (lf 99516339626117) (lf 139100906021021) (lf 1859683) (lf 3309933)) (node (lf 10551960982613777399830) (lf 14564335813) (lf 1974385) (lf 15771861020)) (node (lf 101716168319113) (lf 14430150867) (lf 68726792364093) (lf 138550545711156)))) (node (node (node (node (lf 1597573) (lf 16107044931) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 1761367) (lf 140754267521246)) (node (lf 1187857) (lf 101717107957927) (lf 123709890928797) (lf 3506485)) (node (lf 118207768879239) (lf 860289795624386718) (lf 15973761222) (lf 3473789)) (node (lf 1859747) (lf 7315529805) (lf 958547) (lf 12080021539))) (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (lf 11879702671) (lf 972895731106496662) (lf 3252619)) (node (lf 12013756563) (lf 12416639145) (lf 53332689936415) (lf 3244363)) (node (lf 10330573011789929414664) (lf 11953868503918561476612) (lf 62129722662989) (lf 85772107743256)) (node (lf 125906229502117) (lf 7449747535) (lf 1859795) (lf 1335403))) (node (node (lf 13356032135) (lf 7583703057) (lf 1777877) (lf 3375385)) (node (lf 86321931657363) (lf 1548349) (lf 53332690051153) (lf 3375457)) (node (lf 120407060603027) (lf 1695943) (lf 9298240007368015970476) (lf 138548666662936)) (node (lf 6715398561535624495238) (lf 15101206735) (lf 2056315) (lf 131952670539816))) (node (node (lf 10268844169) (lf 1482805) (lf 1810525) (lf 3408169)) (node (lf 6641530511650192507012) (lf 139100905906333) (lf 57731139018789) (lf 3342703)) (node (lf 8191210140627843104918) (lf 972891882010476680) (lf 13577312605488510992464) (lf 10940039198)) (node (lf 828759099802173576) (lf 14430134419) (lf 14020088513050138345532) (lf 14362787926)))) (node (node (node (node (lf 1335443) (lf 117661971955796) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 103367511432038939215151126) (lf 137454927200446)) (node (lf 7674638247921714299016) (lf 105015642841255) (lf 139103053717661) (lf 3408193)) (node (lf 118209782145171) (lf 21475344432) (lf 62129454227497) (lf 83572547584016)) (node (lf 55528894308389) (lf 7315628109) (lf 974931) (lf 1597475))) (node (node (node (lf 7231862348606289805445) (lf 131956428636256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 48934106603545) (lf 3326211)) (node (lf 15944596496403) (lf 12416622745) (lf 123710025195735) (lf 3178833)) (node (lf 101715094462613) (lf 13758931077) (lf 68726792429645) (lf 92369177608216)) (node (lf 8412490009117514285188) (lf 14966989007) (lf 8389566565) (lf 16912449571))) (node (node (lf 22541666164743) (lf 1080961229026328744) (lf 1777817) (lf 3490073)) (node (lf 117108525670547) (lf 4094074925) (lf 1585320401323098192) (lf 3490145)) (node (lf 10478164998020038557708) (lf 14430101703) (lf 1648378493627121710) (lf 92369446043676)) (node (lf 10920688686960707141640) (lf 16174948557) (lf 16980599003) (lf 13087703092))) (node (node (lf 1155085) (lf 11363716799950764785684) (lf 53332555767885) (lf 3162411)) (node (lf 17044108140563) (lf 1135011022027194524) (lf 107598678058756990325784612) (lf 3482023)) (node (lf 123705863954589) (lf 118761216049288) (lf 13577312604388730732592) (lf 10603749406)) (node (lf 1417379) (lf 102762974726248130400632900) (lf 1153060609606910172) (lf 1925302)))) (node (node (node (node (lf 872488965) (lf 15772319828) (lf 872488965) (lf 872488965)) (lf 8707709976289488437388) (lf 119311441748167) (lf 2105569)) (node (lf 1204243) (lf 855785096552530070) (lf 9298167940976811344028) (lf 3522881)) (node (lf 6715326495144419672198) (lf 680003) (lf 876643) (lf 92368640737296)) (node (lf 88253503491431971867082756) (lf 14832738501) (lf 1007667) (lf 14228414548))) (node (node (node (lf 2617434119) (lf 131956697071716) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 14564384981) (lf 3514795)) (node (lf 15944596496389) (lf 4228358203) (lf 15101321375) (lf 3473749)) (node (lf 7969822190145161576584) (lf 125908377247941) (lf 139104396091597) (lf 13087473688)) (node (lf 1324083581831888902) (lf 16040845519) (lf 7852564533) (lf 11274838056))) (node (node (lf 9740061023700435124228) (lf 3557187603) (lf 14967087323) (lf 3490077)) (node (lf 117108525703317) (lf 8389107741) (lf 123709890961617) (lf 3424613)) (node (lf 8117414157133615939724) (lf 14564253893) (lf 16175194319) (lf 116558702215196)) (node (lf 10920940892388331913224) (lf 5839167571) (lf 16846119099) (lf 125356405981236))) (node (node (lf 95118293082253) (lf 103916265447589) (lf 68725987057693) (lf 3309867)) (node (lf 47830433718279) (lf 1432179320012783646) (lf 129757741859012) (lf 3252619)) (node (lf 1335331) (lf 1794253) (lf 141303419347121) (lf 123155906297886)) (node (lf 1532079) (lf 102762974726248130400518164) (lf 1153060608667254972) (lf 14228676692))))) (node (node (node (node (node (lf 1106053) (lf 15301640259) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 972894631594852500) (lf 17248936127)) (node (lf 113810124972175) (lf 828761849185206420) (lf 121510733455517) (lf 3391797)) (node (lf 87421443301511) (lf 12819292335) (lf 16040878279) (lf 3391869)) (node (lf 1351843) (lf 1679437) (lf 1153054011597390000) (lf 138549069316126))) (node (node (node (lf 10000343173) (lf 14362173526) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 122609976631495) (lf 3187075)) (node (lf 14161191059) (lf 101717107974297) (lf 53332690034719) (lf 3342663)) (node (lf 1253401) (lf 1613893) (lf 2056427) (lf 123154966773776)) (node (lf 125906229469349) (lf 1695823) (lf 2056419) (lf 15301640227))) (node (node (node (lf 13355786375) (lf 16913358972) (lf 13355786375) (lf 13355786375)) (lf 3288670225) (lf 14564384921) (lf 3178761)) (node (lf 46732801155093) (lf 12550824091) (lf 14966972575) (lf 3277149)) (node (lf 102815008792731) (lf 1630279) (lf 130307497500845) (lf 10201423896)) (node (lf 11342766215) (lf 53331750395921) (lf 17181638840) (lf 125355600674856))) (node (node (lf 92919001325701) (lf 12550856883) (lf 14967070875) (lf 3227943)) (node (lf 117108525670533) (lf 103915996946589) (lf 1876195) (lf 3211631)) (node (lf 122608365609119) (lf 14564237449) (lf 62129722695761) (lf 131951865233436)) (node (lf 6789194545579406164104) (lf 14698586323) (lf 14020088513050675347548) (lf 1491011)))) (node (node (node (node (lf 1204359) (lf 16107724912) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 52232641372183) (lf 140754267521214)) (node (lf 44533509398537) (lf 101717107957911) (lf 123709890863261) (lf 3522869)) (node (lf 118209782161559) (lf 175926021685296) (lf 15973761190) (lf 3506557)) (node (lf 1351717) (lf 6241755205) (lf 958515) (lf 12080930868))) (node (node (node (lf 11074183301) (lf 125359358771296) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 999917878962077846) (lf 3260675)) (node (lf 14161240211) (lf 12416639129) (lf 52232641437727) (lf 3260747)) (node (lf 1261056275853262856) (lf 11953940561512599404548) (lf 62129722662957) (lf 86871619387416)) (node (lf 125905692565637) (lf 7449731143) (lf 1859763) (lf 1925283))) (node (node (lf 7305658333200028598407) (lf 97318524493969) (lf 14564368537) (lf 3408153)) (node (lf 99516071190675) (lf 4094124085) (lf 1585320401457348696) (lf 3408225)) (node (lf 1286173) (lf 1761479) (lf 9298226494919463764140) (lf 86871887822876)) (node (lf 1384489) (lf 16174948559) (lf 8389615707) (lf 138549740404776))) (node (node (lf 11342585993) (lf 33538661834789) (lf 53332555817045) (lf 3424553)) (node (lf 7822122132367603810436) (lf 1135011022429913260) (lf 59930162274341) (lf 3408241)) (node (lf 8191210140077751713934) (lf 114362498449544) (lf 13577312605488510992432) (lf 92369580261406)) (node (lf 828759099802157192) (lf 14698569875) (lf 14020088509751603462204) (lf 15033876576)))) (node (node (node (node (lf 1597587) (lf 123159530176596) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 103367511405016791359471638) (lf 2105597)) (node (lf 7674638256168252850316) (lf 100617327796375) (lf 139103053652125) (lf 3440961)) (node (lf 100615985488007) (lf 21475328048) (lf 197919140249640) (lf 86871082516496)) (node (lf 55528088969221) (lf 14027432133) (lf 974899) (lf 1335363))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 53332287348761) (lf 3350935)) (node (lf 29138736029715) (lf 12416524441) (lf 15101321435) (lf 3375445)) (node (lf 119307280507029) (lf 15369674949) (lf 68726792429613) (lf 98966247473176)) (node (lf 8412526037914533249156) (lf 16040730831) (lf 8389566549) (lf 16912769148))) (node (node (lf 22541666164741) (lf 1080961229026328720) (lf 1794139) (lf 3522841)) (node (lf 117110136283283) (lf 4094074909) (lf 141302345490653) (lf 3514795)) (node (lf 6936696433977169445004) (lf 13893165191) (lf 1974511) (lf 98966515908636)) (node (lf 10920940892388331929636) (lf 14027432081) (lf 16980598971) (lf 116560312827956))) (node (node (lf 9887797112474236461060) (lf 11363716796102272647188) (lf 68725987057749) (lf 3195179)) (node (lf 47830433718291) (lf 1564735) (lf 107598678076771388835266596) (lf 3506545)) (node (lf 88521357598865) (lf 12175328519692063703106) (lf 141303419363565) (lf 13087522846)) (node (lf 1532077) (lf 102762089264516544363790356) (lf 1153060609606910140) (lf 16107618416)))) (node (node (node (node (lf 2483101701) (lf 131955623329876) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 119311441748119) (lf 17249050865)) (node (lf 1812127763) (lf 828762948696850582) (lf 9298167940976811278492) (lf 3547567)) (node (lf 7895918115861830975622) (lf 1614019) (lf 1007723) (lf 98965710602256)) (node (lf 99517413531813) (lf 15906480325) (lf 811091) (lf 14362001443))) (node (node (node (lf 4764917767) (lf 138553766936676) (lf 4764917767) (lf 4764917767)) (lf 7583703087) (lf 119311441764505) (lf 3547567)) (node (lf 29139004497941) (lf 12819341499) (lf 14967070935) (lf 3490133)) (node (lf 7969822190145161560200) (lf 117111747289221) (lf 139104396091565) (lf 116558433779736)) (node (lf 100617059377319) (lf 1712209) (lf 7852433461) (lf 13087604776))) (node (node (lf 9731907719) (lf 11289668610479358230546) (lf 14832853203) (lf 3522847)) (node (lf 99516071190661) (lf 68723570810909) (lf 141302345474257) (lf 3457381)) (node (lf 8117414155484147122316) (lf 13356277897) (lf 16175194287) (lf 117658213859356)) (node (lf 101716168335525) (lf 6107603027) (lf 2072701) (lf 12080472116))) (node (node (lf 112710479126669) (lf 101716973625493) (lf 68725718556749) (lf 3326251)) (node (lf 10256777031044682629126) (lf 105015911309471) (lf 129757741858980) (lf 3449251)) (node (lf 303139) (lf 1695939) (lf 1153054011731837136) (lf 125354929586206)) (node (lf 1925295) (lf 117112149942421) (lf 17249034479) (lf 14362001475))))) (node (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 990909030104334484) (lf 17248805055)) (node (lf 927837190414786694) (lf 846776247694688404) (lf 139103053766813) (lf 3424565)) (node (lf 100615985504407) (lf 12819292319) (lf 15235342503) (lf 3416479)) (node (lf 1368227) (lf 5436448837) (lf 974965) (lf 11274616867))) (node (node (node (lf 11074084997) (lf 15772336214) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 999917878962176198) (lf 3219847)) (node (lf 10403111059) (lf 12416639157) (lf 53332690001999) (lf 3162443)) (node (lf 13745439023113) (lf 55531042086981) (lf 1941613) (lf 131951059927056)) (node (lf 125905424130181) (lf 5436465223) (lf 2056403) (lf 15302156388))) (node (node (node (lf 11208417415) (lf 138554572243056) (lf 11208417415) (lf 11208417415)) (lf 7583703081) (lf 14564384921) (lf 3178765)) (node (lf 46732801187861) (lf 16845856923) (lf 8265145767599913156766) (lf 3211615)) (node (lf 120407194837147) (lf 1468216364241534982) (lf 139104127393965) (lf 15771828248)) (node (lf 12282355879) (lf 62128917192721) (lf 1769656) (lf 11275165736))) (node (node (lf 10268778629) (lf 12282388627) (lf 14698569883) (lf 3309863)) (node (lf 117110136348821) (lf 139100905971885) (lf 1876069) (lf 3285391)) (node (lf 122608365592731) (lf 14564335753) (lf 62129722499121) (lf 138548935098396)) (node (lf 828759099802173604) (lf 14295916691) (lf 14020088513050675347516) (lf 1597622)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 103367511432038939215151174) (lf 140754267390142)) (node (lf 97317584773263) (lf 105015777091751) (lf 139103053717709) (lf 3277119)) (node (lf 100615985488019) (lf 21475344444) (lf 15168225446) (lf 3539325)) (node (lf 29140078370853) (lf 7315497029) (lf 1007735) (lf 1490979))) (node (node (node (lf 13221666949) (lf 15033262176) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 1777753) (lf 3293443)) (node (lf 7748434236364146507923) (lf 101716973658265) (lf 12913153249393756454942) (lf 3293515)) (node (lf 1261056275853246472) (lf 14295867589) (lf 68727060930637) (lf 10200834072)) (node (lf 125906229436549) (lf 7449862223) (lf 1728691) (lf 16107044899))) (node (node (lf 1122313) (lf 132503030849681) (lf 1843417) (lf 3424537)) (node (lf 117108257235091) (lf 8389107771) (lf 1585320401457348688) (lf 3440993)) (node (lf 10478164998020038606868) (lf 14430036103) (lf 1957999) (lf 10469269532)) (node (lf 26940786647049) (lf 14027448465) (lf 8389615675) (lf 12215287860))) (node (node (lf 11342651529) (lf 11363464594523139899412) (lf 68725987057755) (lf 3457321)) (node (lf 7822230218758660702340) (lf 1135011022429913244) (lf 107598678076773038304280644) (lf 3441009)) (node (lf 88521357631641) (lf 118760544960648) (lf 13577312605488510795824) (lf 98966650126366)) (node (lf 10994736881380318609442) (lf 8043744303020015894674) (lf 141304224768221) (lf 15302312036)))) (node (node (node (node (lf 873787397950718084) (lf 125358553464916) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 103367511432038939215052822) (lf 17249050865)) (node (lf 7674638256168252850312) (lf 105015642742935) (lf 9298167940976811344076) (lf 3473729)) (node (lf 118208171532423) (lf 565315) (lf 893035) (lf 9663963152)) (node (lf 55528894341157) (lf 14832771277) (lf 1007715) (lf 1597603))) (node (node (node (lf 2617319431) (lf 15301697636) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 53332287332377) (lf 3416479)) (node (lf 46730922074131) (lf 833265998702641304) (lf 123710025162959) (lf 3391829)) (node (lf 7969714099905612644488) (lf 14295801989) (lf 110016824868412175078228012) (lf 12215058456)) (node (lf 1368103) (lf 14966972615) (lf 8389566517) (lf 98967321215016))) (node (node (lf 22541666230281) (lf 1466419) (lf 6376104027) (lf 3162395)) (node (lf 86321931657349) (lf 8389107765) (lf 141302345490641) (lf 3539297)) (node (lf 8117288054694580748428) (lf 14430036103) (lf 16175194319) (lf 12215091228)) (node (lf 10920940888539839889416) (lf 16174948497) (lf 2056411) (lf 117659824472116))) (node (node (lf 9887797121270329483268) (lf 11363716799950764670996) (lf 53332555767837) (lf 3244331)) (node (lf 17044108140551) (lf 4228341791) (lf 107598678076773038304034852) (lf 3539313)) (node (lf 88521223381137) (lf 1695949) (lf 141303419363537) (lf 116558836432926)) (node (lf 1925293) (lf 102762974726248130400632852) (lf 1153060609606779068) (lf 16912924796)))) (node (node (node (node (lf 4630585349) (lf 138552693194836) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 122610110881991) (lf 17249050849)) (node (lf 5570224147) (lf 855785096552431766) (lf 9298167940976408625308) (lf 3178821)) (node (lf 7896026205551489900690) (lf 1630403) (lf 1941739) (lf 12214992912)) (node (lf 95119098552453) (lf 13758931085) (lf 811059) (lf 14362632278))) (node (node (node (lf 79187223900077411688054791) (lf 16107044971) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288703017) (lf 15101272279) (lf 3358983)) (node (lf 46731190542357) (lf 16845873339) (lf 14967070879) (lf 3539285)) (node (lf 1269787) (lf 125907840311429) (lf 132507057627309) (lf 117657945423896)) (node (lf 11745435815) (lf 62128917192783) (lf 17248755897) (lf 116559507521576))) (node (node (lf 10268778631) (lf 12282405043) (lf 16846135515) (lf 3178789)) (node (lf 117108257235077) (lf 103916399665309) (lf 9445746397716005191840) (lf 3539301)) (node (lf 8117414157133615890572) (lf 14564335815) (lf 1958095) (lf 123155772080156)) (node (lf 101716705222823) (lf 5704933395) (lf 68727732019261) (lf 15772057652))) (node (node (lf 112711552835717) (lf 103915996881045) (lf 68725718556701) (lf 3457325)) (node (lf 87421443301523) (lf 12819325111) (lf 125909249589412) (lf 3187075)) (node (lf 319523) (lf 1794255) (lf 1153054011731837104) (lf 10604077086)) (node (lf 1532067) (lf 121510330671253) (lf 17249034463) (lf 14362894422))))) (node (node (node (node (node (lf 1335429) (lf 1597547) (lf 1335429) (lf 1335429)) (lf 90673421238059478307602444) (lf 990910679573102740) (lf 16846282943)) (node (lf 927837191354310790) (lf 846777897163456660) (lf 139103322218709) (lf 3473717)) (node (lf 100615582834823) (lf 12819226783) (lf 16040648871) (lf 3441021)) (node (lf 1466531) (lf 6241787981) (lf 1007733) (lf 11275624488))) (node (node (node (lf 13221568645) (lf 131955757547606) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 999917878962176150) (lf 3227907)) (node (lf 14161207443) (lf 101717107875993) (lf 53332690001951) (lf 3195211)) (node (lf 1261056275853262868) (lf 55531042021381) (lf 68727060930661) (lf 138548129792016)) (node (lf 99517413499013) (lf 6376005711) (lf 2056371) (lf 1925155))) (node (node (lf 13355901063) (lf 62125695639569) (lf 15101272277) (lf 3277079)) (node (lf 46732801122309) (lf 9224227824150620029082) (lf 1843297) (lf 3318163)) (node (lf 102814874558611) (lf 14430101703) (lf 8855504637150434525356) (lf 131951596797976)) (node (lf 12282290311) (lf 12396644407632502292496) (lf 17181638840) (lf 15771959336))) (node (node (lf 11342520453) (lf 6863008549520194945170) (lf 9224371956933029675162) (lf 3375401)) (node (lf 117110136283269) (lf 139100905971869) (lf 59930430971973) (lf 3309935)) (node (lf 122606218043535) (lf 118761216065732) (lf 62129454063665) (lf 10603487262)) (node (lf 828755251310133384) (lf 14698602707) (lf 14020088513050675216444) (lf 14228570196)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 103366625961301253300994070) (lf 140753462083774)) (node (lf 7674566190327676371080) (lf 101717107859607) (lf 121510330736797) (lf 3375425)) (node (lf 118208171532435) (lf 175926021685296) (lf 15973531814) (lf 3383707)) (node (lf 55528357437477) (lf 5167947789) (lf 974947) (lf 1491107))) (node (node (node (lf 13221798021) (lf 15772418144) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 53332287348821) (lf 3318163)) (node (lf 1220629) (lf 12416622761) (lf 12913148743045081579550) (lf 3342667)) (node (lf 84122774184073) (lf 15369609413) (lf 68727060930605) (lf 10939990040)) (node (lf 6641602578041397330052) (lf 14027448519) (lf 137454121795762) (lf 16107462768))) (node (node (lf 13745036271623) (lf 132503030833297) (lf 15101272217) (lf 3473689)) (node (lf 99516339626131) (lf 68723570860085) (lf 1585320401457315920) (lf 3473761)) (node (lf 10478164998020038606860) (lf 1630343) (lf 62129856700463) (lf 10940022812)) (node (lf 57727649128457) (lf 15101206733) (lf 2072827) (lf 12080144436))) (node (node (lf 6198790635083801870468) (lf 11363716799950764785700) (lf 68725718605909) (lf 3522857)) (node (lf 1237015) (lf 1135011022429847708) (lf 107598678076773038304280612) (lf 3457393)) (node (lf 88521357631633) (lf 118761216065672) (lf 13577312605488242360368) (lf 12215107614)) (node (lf 1433773) (lf 1744981) (lf 141304224653533) (lf 1491051)))) (node (node (node (node (lf 1089541) (lf 14227955796) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 122610110882003) (lf 2105585)) (node (lf 7674638256168252833928) (lf 855785096552530086) (lf 8265136760400524181660) (lf 3506497)) (node (lf 118209782145159) (lf 581699) (lf 909419) (lf 10939924496)) (node (lf 55528894275589) (lf 15906513101) (lf 1007699) (lf 14227767331))) (node (node (node (lf 4764803079) (lf 15772450916) (lf 4764803079) (lf 4764803079)) (lf 3288719401) (lf 14564384981) (lf 3449251)) (node (lf 46732801122323) (lf 1531963) (lf 15101321431) (lf 3424597)) (node (lf 7969822190145161576596) (lf 15369543813) (lf 139104396091621) (lf 10201096216)) (node (lf 25841275035655) (lf 16040714439) (lf 7852564565) (lf 12215189544))) (node (node (lf 9739988966106397196292) (lf 3959857203) (lf 6376087579) (lf 3391773)) (node (lf 99516339658901) (lf 8389107757) (lf 141302345490593) (lf 3391845)) (node (lf 8117414157133615939732) (lf 14027382981) (lf 16175194287) (lf 13087506460)) (node (lf 10920940892388331929608) (lf 8855446076609906966672) (lf 2056379) (lf 123157382692916))) (node (node (lf 86321394720901) (lf 101716973740197) (lf 68725987057741) (lf 3260715)) (node (lf 47830836387863) (lf 4228243487) (lf 130307497435301) (lf 3359091)) (node (lf 123705863938193) (lf 1679555) (lf 141303419363505) (lf 117658348077086)) (node (lf 1433763) (lf 102762974708232082422267924) (lf 1139548160517701820) (lf 14227767363)))) (node (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 122610110881943) (lf 17248952545)) (node (lf 10134659219) (lf 855784546461073558) (lf 1826911) (lf 3227973)) (node (lf 7896026202252887867526) (lf 1728707) (lf 1958123) (lf 13087408144)) (node (lf 125905692598437) (lf 15906611405) (lf 679987) (lf 15033172003))) (node (node (node (lf 10134560903) (lf 16108052592) (lf 10134560903) (lf 10134560903)) (lf 62125695672361) (lf 15101272279) (lf 3383707)) (node (lf 29138736029701) (lf 12819325107) (lf 14967038159) (lf 3359063)) (node (lf 10404369013426501148690) (lf 125908377182341) (lf 139104127590605) (lf 123155503644696)) (node (lf 100616656707719) (lf 62127843434513) (lf 2097368) (lf 117659019165736))) (node (node (lf 11342520455) (lf 12550840499) (lf 14967070931) (lf 3227941)) (node (lf 117110136316053) (lf 139100906021045) (lf 9445746396616225063072) (lf 3228009)) (node (lf 1302559) (lf 14564253833) (lf 1958063) (lf 125354795368476)) (node (lf 101716168335497) (lf 6107619411) (lf 68727731888189) (lf 131953475846196))) (node (node (lf 87420906365063) (lf 846777897163571364) (lf 105181121517887267174711324) (lf 3309875)) (node (lf 100615582834835) (lf 12819325087) (lf 1062975421309026468) (lf 3219847)) (node (lf 417827) (lf 1794243) (lf 1085498367919390896) (lf 15771877406)) (node (lf 1053944579064430754) (lf 990910679573217476) (lf 17249034431) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132c1e084a106e5 0x1bec366484789a2 0xb8c14346cd8c9a 0xa620d3c0e1034e) (w 0x684143484984ba 0xf64208484b81c2 0x83c1088152909b 0x178c2cb83f0909f)) (q (w 0x174032801490a3 0x215638286d690a7 0x164420748578dd6 0x18fc35f840f882a) (w 0x216609584158c92 0x216e2538433081d 0x1afa42ec4bf0849 0x1c14381485f8e1e))) (q (q (w 0x178c431c6cb10c3 0x14c00048658996 0x16ac285486780a2 0x21ae42f864890d3) (w 0x21b62c9859f0821 0x100401680d10029 0xcd4201486f87fe 0x1baa439c0e710e3)) (q (w 0x3dc42d487590c2 0x21de22487d290b7 0x21e622884490e75 0x21ee228844d0e7d) (w 0x1aca32bc7050cad 0x1a4243ec6bf0e1e 0x1bfc353487f8e0a 0x220e2e785f49103)))) (q (q (q (w 0x1682442c70f0d91 0x16fa2d0c63f0dee 0x221e41986f78c26 0xa72444c6fb0d09) (w 0x22360e0888b860a 0x1ad2447c3050531 0x224e36588918e0a 0x1034442c8850d7d)) (q (w 0x225e0e0850c912b 0x1a5c44cc6d30da1 0x1a0a44ec4cf1137 0x9b4185889f90fe) (w 0x228e1a584289143 0x1b2a452c6fb0d6d 0x173c2f948a78e0a 0x13041a6842a9153))) (q (q (w 0x22b6387868e9157 0x162c349888904e9 0x1d62185c8a10616 0x101a450c75301be) (w 0x162c13648af865a 0x18e432c426d84ea 0x22c619987d884eb 0xdcc33c86c70d59)) (q (w 0x98414048b383da 0x22de0698014916b 0xfce1f9858907f1 0x19ee0f686330cf5) (w 0x17d245cc59d09e1 0xbcc18848bb85ce 0x35c06c87d2917b 0x123c1c040d99142))))) (q (q (q (q (w 0xe4c1b748a18906 0x8240ff48bf86da 0x230e38286829183 0x1aec462c6d30d11) (w 0x1ae2464c273118f 0x10a2465c6db0de2 0x70428748cd869a 0x23461738280919f)) (q (w 0x1d02469c2fd03fd 0x227c18948d58a4e 0x236636986ba91af 0x170246dc6130b81) (w 0x6140f348dd855e 0x12141c048df8306 0x238e2cf83f691c3 0xe02472c67903d9))) (q (q (w 0x52473c4590732 0x52474c1090202 0x5423b9c7690ee6 0xa6c3c748eb88f2) (w 0x2342476c185030e 0x3fc00a48d184ba 0x222438348ef820e 0xb6c2f382711113)) (q (w 0x23c62da80bb08f2 0x179a437c8a110dd 0x39c45b48899112 0x91446b826c9143) (w 0x7043f448b78322 0x185c45b882691e7 0xe02479c8f30f7e 0x100c20383e3073e)))) (q (q (q (w 0x76c10981af0056 0x208419984f909fa 0x1f5405d82d311e6 0x16fc2e28825030a) (w 0xdc4012828491e7 0x101c246839505de 0xf941c08015065a 0x16ba47ac5ad07c6)) (q (w 0x541c0826108ba 0x100c2008335065a 0x7e4450c8a111ea 0xabc15281c903de) (w 0x20940c2814b11e6 0x38c20348f38b8a 0x54247832d11eb 0x21bc1f183e50702))) (q (q (w 0x2044479875b11ef 0x10d41a4834b104a 0x14140248185063a 0x123c45748f3885a) (w 0x23e61f18381115f 0xcb41b88395080d 0xf8c1f2838110a6 0x116422e861091f7)) (q (w 0x100c200832d0702 0x5247dc31d11f6 0x23ec066c0dd019a 0x227c13840dd863a) (w 0x23f615587e891f7 0x171247fc617104d 0x23cc39e842d11fa 0x149c47f48f38696)))))) (q (q (q (q (q (w 0x117424d48fd8bd6 0x100c200886f0676 0x100c47384008677 0xf8421380cd819a) (w 0x4c419d88e88937 0xa9439a413187c2 0xac43e6433b8e66 0xcee19d88e78556)) (q (w 0x23a639d82ab0fcd 0x522f6c5ed0b5d 0x1d02480c0d50192 0x240e292852709f6) (w 0x1cc4482c1c10e69 0x21fe43f8702920f 0x10b42df4909861a 0x1a0c38286689217))) (q (q (w 0x914288826f03a6 0x35409d490d8322 0x3fc4778853121f 0x4dc064885291df) (w 0x152209bc8ef0272 0x23a42e248538736 0x10bc219842d11df 0xd2406e491191e6)) (q (w 0x8b42838049030a 0xacc06ec1c903f6 0x171402481850556 0x19c2489c42d1222) (w 0x23ec18946718dfa 0x1cd247dc249015e 0x245647984331226 0x1d0448bc33309f9)))) (q (q (q (w 0xe0248cc18b0322 0x914189491b87c6 0x1a4430b8747123b 0x247e13786830c6a) (w 0x13e42d7853f1235 0x1d243a085d30666 0x246e3a285b50b72 0xe0400a839b11e9)) (q (w 0x12441f183e50bee 0x1d2439485d310de 0x1d1416482d505a6 0x245c45b87409243) (w 0x1d1c20380af0056 0x248e196861b091a 0x1d40f686710c89 0x53c11b8243047a))) (q (q (w 0x18e434886590626 0x1c0c385813d0c6a 0x11e417885e7058e 0x23d20a7c2b70296) (w 0x1d240a78729091e 0xf9400a80171246 0x9a43a1872d0b4a 0x16ba0a7c32d0706)) (q (w 0x246c2df814f0bae 0x16ba0a7c42d1242 0xe041f182f18bb2 0x248448f8599029e) (w 0x1cc40ff89191236 0x245415481c50512 0x14140248185063a 0x10b448885c50b7e))))) (q (q (q (q (w 0x10cc48983490e8a 0x17542d7414f91e6 0x1d22338c3e30bb3 0x11a4246826d1112) (w 0x222620183ff015e 0x185c3a088b70e8d 0x23d6057802b122e 0x864334823503a1)) (q (w 0x1c0c02680250c6a 0xe542f382ed06e2 0x101c234848f073e 0x248c03e874911ea) (w 0x166444483e5002a 0x7cc134842d123e 0x13e203ec32d1232 0x16e43a487410a82))) (q (q (w 0xe04196807d0b6a 0x72c0e482890ce2 0x17142df81b5030a 0x1f60f78745085a) (w 0x1c4420388fb0e8d 0xdc41e9839507a2 0x1f44834219865a 0x17dc2a2838080fb)) (q (w 0x21bc24885a507c6 0xb5416987490e52 0xc740a7807d0592 0x10b42828049030a) (w 0x244c1a487451222 0x1cd203ec8f30866 0x171403e814f851a 0x23cc2198913085a)))) (q (q (q (w 0x21bc07288f880fb 0x7240f781f91142 0x171403e833a85db 0x1f64798433085a) (w 0x185c3a0890d0e8d 0x16d410c8025122e 0x112416989230e92 0x21be24f86108433)) (q (w 0x1c0431f86bf081a 0x8642c985990bce 0x248c3a485b508f2 0xaa4146873105a6) (w 0x17140da87330e6a 0xbb2450c4490b7e 0x17140c282af054a 0x169445042ed8892))) (q (q (w 0x162c2cc859f1112 0xb4c19681b50432 0x1cd415487311232 0x1ccc22485c50b7e) (w 0x1d242da88888433 0xffc2d7848d0b92 0x246410c801507ca 0xaa4144873105a6)) (q (w 0xd0c18e832d0e6a 0x11242e28049030a 0xa2439a42198e66 0xe041f185d50b5e) (w 0x23dc39482ed0432 0xd24224873d0b8a 0x1240c2831d0696 0x1d1403e85050a0e))))))) (q (q (q (q (q (q (w 0x62c341826c8433 0xa2415a448d8c6a 0x222616983128b17 0x1822450c14f0c1d) (w 0x1be431348f38b9e 0x23e6000867511eb 0x152246ac4f911a9 0x23ee27c84fd0426)) (q (w 0x1524106821303d5 0xb9617281fe920f 0x1bb4488c6fb0cd5 0xb9616f82e48ddb) (w 0x23d435449138502 0xa6247ac3730002 0x245613285af0bfe 0x1aa248cc33f11f5))) (q (q (w 0x974141491b8df2 0x248629f84f8923f 0xb8617082e903fd 0x18c2470c49311c1) (w 0x15e442946318c66 0x13ec0f584fd041a 0x13b22bcc2af0346 0x1ad436b83f10b36)) (q (w 0x33c00a46338c6a 0x97414080e10daf 0xb64399833b0e52 0x16ba429c2c905aa) (w 0xc8c27c492384c6 0x1b2c265492587e2 0x235629288d4924f 0x23542f588530e69)))) (q (q (q (w 0x1acc38083f10646 0x11cc2d983d9063a 0x1c0c31a89269253 0x214c496c5e71257) (w 0x1afc206858d0e6a 0xf6418e89290c7e 0x24be23985b30686 0x15ac2a88223061d)) (q (w 0x1a74371832b0a22 0x1a9435386230c4a 0x17541c0838306e6 0xc143988611048a) (w 0x1d140c281c110a6 0x235439a87370e86 0xfc41fa8323003e 0x18dc34886eb0d6e))) (q (q (w 0xc7438187070c6a 0x1f428285070092 0x16cc3a383d90692 0x86439d874908e6) (w 0x129c39584a1094a 0xa1a312c34b0e7a 0xabc0cd81a70dae 0x8b417f81c903fe)) (q (w 0x214c30887330e52 0x172416482d505b2 0x1d140c285e30bd6 0x16bc13b858a834f) (w 0xe040ed83eb0baa 0xbc19785c5002a 0x149c46a874106b2 0x1cac31281a71206))))) (q (q (q (q (w 0x16cc239892f094e 0x1240c2831d0e92 0x141c1a487450a0a 0x1cec1a5873d0e8e) (w 0x22d20d3c07d0432 0x212c00a8277819e 0x189606788d08b17 0x14443a1c19103a5)) (q (w 0x234613181fe916b 0x132a0d3c613034d 0x235635f863f0d92 0x185c0d34903881a) (w 0x24be23984ca834f 0x1cd4399833b1091 0x24ce27e87409263 0x24c413788b50316))) (q (q (w 0x1a1435b83f10646 0x1c1c31a86370cd2 0x1cc42f382450e06 0x3bc39a81c110a6) (w 0x1034207858d0b26 0x24a4302863f0d7e 0x61418e86130e92 0x127c2828049036a)) (q (w 0xd2c39e83d9034e 0x86439d86170e8e 0x17120d3c34300fa 0x184c3a448538676) (w 0x24a2498c5b31253 0x1cec49881a708e6 0x3141fa41a78432 0x7fa494c5bb08ea)))) (q (q (q (w 0x17442e983810a8a 0x238417085f90bea 0x229e45386828a8b 0x2282431c86309a1) (w 0x1cf42df85c1083a 0x64449948a187b2 0x10342c9826f0316 0x18fc31b86bf0d0a)) (q (w 0x179c1ac87010e0e 0x127c20e85c90e7a 0xad4146860f0c16 0x9a4398834305aa) (w 0x1f428289050676 0x86439d88a108e6 0x69c2e085bf0a0e 0x238644d830c9143))) (q (q (w 0x53c30549058996 0x22820a7c5cf0b82 0x69c0a787490b66 0x53e28382190e76) (w 0x69e2e082af0f99 0x1240c2822d0392 0x228644984ca8433 0xf643f4493188e6)) (q (w 0x11cc2d9893107ea 0x16fa498c0c3093e 0x1f410c8931083a 0x18dc38385e28433) (w 0x1fa2498c3f50d6e 0x9c2499c593081a 0x1afc344893305aa 0x1acc35d863f0c72)))))) (q (q (q (q (q (w 0x24ce06185b307ea 0xb5426588a704e1 0x167c06184730b66 0x1fca453c4731266) (w 0x13e4499c7ed0a4e 0x18d438185e30a4a 0x8942c084cb0d96 0xd7445381a70392)) (q (w 0x17242df841d06b2 0xd0c24f82190c16 0x14142838049030a 0x11cc2d9814f00fa) (w 0xb5448485e6834f 0x9c444f830c8433 0x16cc10c87cc914f 0x17040e482af08e6))) (q (q (w 0x183c2e482f3045a 0x1240c281a70c12 0xb543ec41a78a0e 0x179c292852709f2) (w 0xf641fa42198bc6 0x16cc49582189213 0x14f42bd492b88e6 0x24d616a892c8a7b)) (q (w 0xd74495853d0fbe 0xe042df81ff06b2 0x148c2e485d50bae 0x183c305849f076a) (w 0x61418e828d054a 0x15ea29ec4730b66 0x216a495c581041a 0x14f42e0493791aa)))) (q (q (q (w 0x141428381a7038a 0x10e42df41a780fa 0x149427c88148a7b 0x1c0c33585e5116a) (w 0x1a4434986350c6e 0x9142da82d50626 0x1ef430588770b92 0x1f9c0e0828d054a)) (q (w 0x16fc2e0844906b2 0x19ae2838505036a 0x152a49cc2450621 0x206a49dc57b1256) (w 0x24f6224835d0b02 0x7740e4493f8b7e 0x170449e81dd844a 0x24f602481850b7e))) (q (q (w 0x11241ae857b1035 0x7fc2df893f041a 0x24fe30585230bae 0x71449f828d0b81) (w 0x19ac2838185127a 0x175c0ff41a7834e 0x24f643f85e48cd7 0x24fe16a85b50626)) (q (w 0x7fa4a0c4490fcd 0x7044a049439256 0x251e0e087e6928b 0x1d4a329c63b0ca5) (w 0x22943834949817a 0x179c2cb83f49297 0x18dc31c87070d76 0x24a6c6850d12))))) (q (q (q (q (w 0x25324a7c6290c4e 0x1adc1fa494d8b66 0x9c4383859f0c6e 0x25462d9894d0bce) (w 0x254e31a864b0259 0xfd24aac39f09f1 0x1a0c35a82730b3e 0x256616a895092af)) (q (w 0xbc24adc0550255 0x30c4ac42f187ce 0x2576077812692b3 0xa624afc38d0bc5) (w 0x25860c281c511a2 0x19ba4b1c25d04fd 0x98400a466f8c76 0x7fa4b2c2811096))) (q (q (w 0x50c0ac4967837a 0x1a2e31d868a92d3 0x247a47cc8f903d9 0x2534138496b854a) (w 0x30c4b6c599129b 0x16cc3da895905aa 0x256416a896c92df 0x25324acc0c30b66)) (q (w 0x11cc4ac496d8b66 0x53c03e895892e3 0x19d40f6497388e6 0x16342c889308ceb) (w 0x165c2f149758b66 0x16cc359870107ea 0x16642cf893092ef 0x165427649798b66)))) (q (q (q (w 0x25f6354837292f7 0xb7617182dd03fd 0x21fc2f542e392ca 0x25fe2cb85e692cb) (w 0x18d435a870307e2 0x1bbe37886ee9303 0x13442b889838d9e 0x261e1168610930b)) (q (w 0x21124c4c6131075 0x119a4c5c6130c2e 0x26362ea84bd028a 0x192a4c7c1c10fe9) (w 0x4b44c8c6830e0a 0x22d612288b49327 0x1a0c35a88e304e5 0x215433449958b76))) (q (q (w 0x26660158280932f 0x9ca4cdc20f0501 0x5a24cec5bb0186 0x2522046c16b011a) (w 0x2a4133416b8186 0x99e15289628153 0x21224a4c6930621 0x150427d499f854a)) (q (w 0x13f419183f69343 0x2696448864a9347 0x269e31186210001 0xfd22c5c2af0b15) (w 0x192c2db86350d6a 0x11d427e812d1076 0x2bc16e876506b2 0xa944b582670b8a)))))))) (q (q (q (q (q (q (q (w 0x1f42828185038a 0x20a41ec8843029e 0xc4a4d4c7f50696 0xfd435a86350d22) (w 0x13f423a883b0b6e 0xb2416e83590eca 0x25ac13385c5015e 0x7343fa81c5054a)) (q (w 0x1f428281850f96 0x263c0c583d91086 0xd2c414818b1352 0xa0416e87649353) (w 0x26ae42180af017a 0x99c140802b0dad 0x1b5e12e82a505ba 0x54051809f1229))) (q (q (w 0x245613382810056 0xa942e0825d0a0a 0x26b618e81850092 0x914288866903a5) (w 0xfd435a898b0c6a 0x16ba4d7c3d90b6e 0xaec15e899f014e 0x6b40d4801503fe)) (q (w 0x26b44d7883b09fa 0x26ac36b876508ea 0x1f2c2e085c506b2 0x7040e282a504ba) (w 0x1240da8185063a 0x20a40a7807d0a0a 0x1fd44d488430696 0x26ae378866c9353)))) (q (q (q (w 0x4b40e889ad8c9e 0x1aa4314862710ce 0xd241c0838306e6 0x183c2ea898b048a) (w 0x127c25284a10c22 0xc74209840d01e6 0x1f428381b50686 0x20343d888431082)) (q (w 0xf542eb8942935f 0x22d44c588450c16 0x1884311869d0656 0x3cc23887270002) (w 0xfdc028805500a6 0x1aec096812707ea 0x18d431c864b0cd2 0x164c4ce86830d12))) (q (q (w 0xf6440687b11086 0x25a24a1c0c30b76 0x15ec0ff854b0742 0xf541b885bd1256) (w 0xcac27288b5108a 0x5bc31086230d3a 0x1d9400087270f06 0x15407980f70592)) (q (w 0xc8c00e804d00a2 0x9b4494846908e2 0x255c4ca812d024e 0x192433386810d66) (w 0x1afc360863f0c6a 0xa343e58943135e 0x6143fa81c1038a 0x210c03e8507036a))))) (q (q (q (q (w 0x16ec1ec880d0f62 0x11840b4401d8186 0xfac0a4816f0b5e 0xb4c1c080150eca) (w 0x1c9c1898349066e 0x4b43c18055039a 0x1afc325869110b6 0x1acc35a863f0c6a)) (q (w 0x13ec191839b07ee 0x1f2c0c8883b09fa 0x704147828d0512 0x6141a1831d0fea) (w 0x210c03e85050092 0x62c06185bb07b2 0x20a44d487e1003a 0x262a00ec14f0696))) (q (q (w 0x188c34e832b116a 0x14c07980010c42 0x4b409383f700a2 0xf6432486670d66) (w 0x52623880c30b76 0x62c0c884fd1075 0xc144a189ae82d3 0x6d40c2885b0f06)) (q (w 0x1f2c0e283d90a0e 0x1f406187f50382 0x5244ab41cd8686 0x1afc360863f0c6a) (w 0x7043e58169039a 0x17042e283590fea 0x1f842dd80c3003a 0x1f428281b51352)))) (q (q (q (w 0x1ec41a58829029e 0x158c268401d901a 0x19a436581d30293 0x1edc35a82450c6a) (w 0xc8c0c581a307e2 0x149449984f909f6 0x5a63f984730b66 0x1edc2de81bd05c5)) (q (w 0x4ac026805106e2 0x18a4313800101f2 0x2f442387550d52 0xef405780b50182) (w 0xfc41dd832307ea 0x192c36586b709a2 0x1c0c38386350c6e 0x1fc43f183d9030a))) (q (q (w 0x240a0e6c7ef0f1a 0x7241168611093e 0x16342e487550b16 0x17ac2f182c905b2) (w 0x1f343f98169039a 0x141c0248185063a 0xf6423985b30a0a 0x185c1a181b500fa)) (q (w 0x974152891482d3 0x3bc179899e839b 0x192c3488127061a 0xb8e1fa86b50c6a) (w 0x7fa230c4a7126d 0x267c44782fd0efe 0x19aa2b1c25d054a 0x117c1f6458b8a46)))))) (q (q (q (q (q (w 0x162c2d78611014e 0x25ac1078563052a 0x73416482e3015e 0xb8e1f7818504ba) (w 0x179c26585c910dd 0x18d431c87030da2 0x158e18986910d2e 0x1634310c3230431)) (q (w 0x1ad4381840d07e2 0x1b2c31f86350d7e 0x11cc2d984cb0d92 0x18841f8462387b2) (w 0x18862d986b50e06 0x864293832f0fb1 0x3e401e42198bc6 0x2d4060800110ce))) (q (q (w 0x1c1c31b86b707ea 0x1a4418882210432 0x7b431086350c82 0x18a431786270cf2) (w 0xe0c1b986a90d5a 0x18442e485d50702 0x188c24f84a50942 0xd242b182d7059a)) (q (w 0x1db43da8245060a 0x1f6c3c487dd0fbe 0x7040e282e30f9e 0x6d418e861702d2) (w 0x16cc28285070092 0xd0c239846107b2 0x2694093416980fa 0x5fc4ce421987ea)))) (q (q (q (w 0x25c40b442e382f6 0x127c493416980fa 0x5a43f446218c6a 0x53c1a5801d034e) (w 0xbcc16c830c8c47 0x1a4409380ef133e 0xb642f346278c96 0x1ad438183f50b2e)) (q (w 0x1b5c3ad86270c6a 0x61418e8623038a 0x11cc2d9807d0092 0x5a44b987d5104a) (w 0x53c1a5801d034e 0x6140e286d68c47 0x14942cb89248c4f 0x23f42f585e71042))) (q (q (w 0x18a638186b50b66 0x2f43ad86270fd1 0x20944b987d50c46 0x53c024831d02d2) (w 0x7600e81a70696 0x1a4c0b4c6fb0c99 0xc44317c1270c47 0x193605781268c83)) (q (w 0x18ee1fa863b0d79 0x1a62333c6130039 0x173c305463b8c76 0x11d445089288cd7) (w 0xabc3aa87cd0cf3 0x8b424f81c90a8a 0xf642e7860b0c12 0x61418e87e90fe2))))) (q (q (q (q (w 0x170403e85070092 0xd2c00e86670692 0x7760c281dc8a8b 0x1514354c28d0cd5) (w 0x7433385c10a0e 0x151607b876e803b 0x16fc00e81c51281 0x199c35481c88ccf)) (q (w 0x141c2e08049030a 0x1aa645686be8ccf 0x16fc00e89450ccd 0x1b5e19784f88ccf) (w 0x1002333c6130ccd 0xdc23bfc0af08d2 0xd2417648478776 0xbb62828049063a))) (q (q (w 0x6140e4825d1225 0x21be22485c490cf 0x21ba450c1c9054a 0xcfc27e48ad855e) (w 0x244e0fd82ec91fb 0x228248ac6230255 0x1240c288ad1226 0x16142c484129143)) (q (w 0xc14447856301de 0x1afc23c82a504ba 0xb64189868f0c7e 0x11e423087750fce) (w 0x22b630b881a88c3 0x2042230c461048a 0xd0c23089138696 0x53c0d3807d0a0e)))) (q (q (q (w 0x199c00e88a1103a 0x11844a387bc88c3 0x1f9a230c01d1142 0xc7423087590c4e) (w 0x7445088190092 0xe041f585d888c3 0x141418e8349065e 0x54132801d1032)) (q (w 0x205427c84fb005e 0x61418e85250a4e 0x199c40e87e70092 0x17922ecc01d0a0a) (w 0x91449f48a185aa 0x1f9c0e087bd124b 0x11843e98667103a 0x18422ecc5d9003a))) (q (q (w 0x10343ba849f060a 0x1a3c31f86bf10b6 0x172416a82450626 0x141c2ec858d0b2e) (w 0x20743f381c10f7a 0x1f4c1a1807d0cce 0x22b40a7801d08c2 0x199c00e881d034e)) (q (w 0x23da00ec01d1226 0x1240c2831d0892 0x17662cc85e6834f 0xbcc453463f84e2) (w 0x17542d7861104aa 0x1a4418648ad87c6 0x1a0c308863505e6 0x16d447882710b92))))))) (q (q (q (q (q (q (w 0x1c7247bc0bb05aa 0x8d41dd80710122 0x1344475804d0116 0x1b2c32c812d0626) (w 0x18d431c864b0d22 0x1c623c87030e16 0x9c447b86210d05 0x11e405d82d50b6a)) (q (w 0x191437e86548117 0xf0422b8075027e 0x23ac0a6801b0482 0xc4c26884cb04da) (w 0x1964044815f025a 0x192c34886cb0d0a 0x18e41178085010e 0x1c2c03886350c6e))) (q (q (w 0x95c2f387030e0e 0x11e4045859904b2 0x6e16a85b50176 0xd2400d81a70ea9) (w 0x1fd43f886170fe6 0x53c03e85070092 0x9c200dc01d0cce 0x1c62c28651118a)) (q (w 0x20ec348848d122d 0x262c12288b70626 0x69c3b282d30176 0x53c00e85050692) (w 0x6c0e087cb1086 0x1344a940758cce 0x2bc2f383710e06 0xffc2018469072a)))) (q (q (q (w 0x2162e485a5065a 0xe02043c6cb099d 0xc7422480850baa 0xd2429182d50b6a) (w 0x1d40a7801d00fa 0xf9413285ae810b 0x3440a080ac8113 0x6e00d87cc8117)) (q (w 0x6a048c4490b7d 0x6e00e809108c2 0x16c41ff89550fb1 0x9141c08563065a) (w 0x18443ef85a50baa 0x1f74224849f0c2e 0x91430b87de827f 0x1b4436986970626))) (q (q (w 0x11e416c813f0996 0x1f743da81a70ea6 0x1f42838505063a 0xaa41a4809108c2) (w 0x11242e2801b051a 0x1a2431f413f803a 0xe0222bc5b50e16 0x127c1b8832d115a)) (q (w 0x1344265804d0776 0x1b4c32886d1025a 0xc7405d847908ae 0x16d403e85070a0a) (w 0x11241a482d5029e 0x1d8a0a7c13f003a 0x123630b8563048a 0xf443af88b70ec5))))) (q (q (q (q (w 0x8c0158371122e 0x12342348407015e 0x541f183350702 0x2143a880890b5e) (w 0xc740c281a7029e 0xaa403e85070a0a 0x16d400d828d0512 0x1241a4809105aa)) (q (w 0x4fc00e84490b8a 0x158c122883e810b 0x38c3b0414f8c2e 0x53c2348479080e) (w 0x1f1c0448015066a 0x16d416a80850a46 0x141418e8185027e 0x124048807d0a0e))) (q (q (w 0x171400d828d0552 0x1f8200dc01d0892 0x74048801b00ea 0x214a00dc66708c2) (w 0x134200ec1230896 0x239c00d40759136 0x4fe22885c4810b 0x53e15584450b89)) (q (w 0x4fa230c44b0b89 0x188600d848d8556 0x6c31ac4510ded 0x2532310c6210fea) (w 0x18de2da82db018a 0x103a31cc5b51269 0x149c2f1463f91aa 0x196615984608cab)))) (q (q (q (w 0x126e18e83510935 0xb1616282c30b5d 0x115a333c2b3027d 0x31422bc6bb0da6) (w 0x163444a46839252 0x129c31c86858996 0x11cc03e834307b2 0x159418946398c42)) (q (w 0xaac09b45658bd6 0x1d6c3f48175026f 0x1bec35b83f9018a 0xdc419185650e0e) (w 0xf14228872100d2 0x1a4436584d10776 0x209c16a86290e0a 0x141418e81850c72))) (q (q (w 0x185c2da801b00fa 0x1b121fcc62108e6 0x12be25783731102 0xc8c35b83f107b6) (w 0x1a438383710df6 0xf1422887210aca 0x13441dd83a70782 0x208c3fd84730996)) (q (w 0x18a438286910d96 0x11cc2da882705aa 0x72417e86108acb 0x18a60c281f90bae) (w 0x18e62e282ab0e39 0x1144159806d0275 0x4de22881368d6f 0x118c3a5890102ad)))))) (q (q (q (q (q (w 0x175430884bd08b2 0xbac04a83d30702 0x7ec112822f045a 0x1a40c281ef03f2) (w 0x4dc35b81c8844b 0x12418e81851202 0x4ec15581c8845f 0x4ee22881850d6e)) (q (w 0x4ec057845707e9 0xc741a48069044a 0x6c03e85070092 0x11cc2da82690bb6) (w 0x11cc03e86830c42 0x1d2a09dc3d90c42 0x4ec0b981750d06 0x1884239801b00fa))) (q (q (w 0x185c1fc856507b2 0xb54282807d0036 0x90c189413b8c42 0x8bc24f898682e7) (w 0x16343b1840d02da 0x1afc2f389290b92 0x1c14387870b0d6a 0x1b4436586c90da6)) (q (w 0xf6423985b50686 0x184418287f2844b 0x16d438585e70b92 0x4dc3f9422f85aa) (w 0x1aec494876302da 0x132c24f822f0da6 0xc740c28781044a 0x4de16a83d908e6)))) (q (q (q (w 0x1b4426883c50c71 0x92438e422588e6 0x8be1798305061e 0x8bc18782490e25) (w 0x240c24f861105e6 0x1c2c2f385c90b1a 0x4dc11286d30d2e 0xd0c16a813b08a2)) (q (w 0xf6423985b50a0e 0x188430b83f90aca 0x4de282807d0036 0x23a209dc13f0035) (w 0xaac15985bd01ba 0x48c02481850276 0x1c2206ec1370036 0x166433685e50de2))) (q (q (w 0xb542da890d116a 0x48c47741378a4e 0x8b42b1413b888a 0xacc3db81c9048a) (w 0x11140c285c50556 0xaac2e2422588e6 0x53c11287f2845f 0x185c02482d50b6a)) (q (w 0x3340988610844b 0x7240fd822d0936 0x11841f082ab0566 0x141c024831d030a) (w 0x111431085db098e 0x4ea066c3510036 0x141c06e80cd044a 0x1f6310801b00fa))))) (q (q (q (q (w 0x1712066c2b10b89 0x1f404240dd91ce 0x216385865480fb 0x1f600d807d027d) (w 0x1702098c20f05dd 0x112c2df413b8566 0xbae22885be844b 0x1faa00dc01b00fa)) (q (w 0xc3e2df807d889a 0x1ccc3e984310fa9 0x115e22685be87f3 0x13e224dc01b061d) (w 0x20c409b882b0a86 0x24ac3e087d71066 0xe041ae8359089a 0x17542c583b50b7e))) (q (q (w 0x19ac305860f0a46 0x7040e2828d054a 0xc740c281b50936 0x170400d85070a0a) (w 0x126e15285c0876b 0x148e27e839b09f5 0x74a2b1c323080d 0x12343f545658cde)) (q (w 0xed430c801b0c1f 0xe042a186d68c43 0x18a430881ff0baa 0x1414024831d030a) (w 0xed430c882f0a0e 0x7141a481cb0036 0x18e601283708c53 0x150c4b081af0b7a)))) (q (q (q (w 0xcbc27e84f9072e 0x3dc3bc84bd0702 0x141418e8185103e 0x188439f81cb105e) (w 0x4dc41586290692 0x20c430988330fae 0xed430c81b50c2e 0x16ba336c0ef0036)) (q (w 0x107421185c50512 0x141431485fd0cda 0x20cc3eb81371056 0x6d430b88310c26) (w 0x107600d83b50c32 0x16bc07b8419103d 0xa442e284198ef2 0x10742ff828d060a))) (q (q (w 0x1864310873f0a0a 0x1062148c01b076a 0x267c2e2888f0bfe 0x3bc14882a504ba) (w 0x1864310873f0a0a 0x204a148c01b076a 0x2ec061875d034e 0xc4a0d3c01b105e)) (q (w 0xb540d384198c5e 0x20c412286131066 0x1864310873f0c2e 0xa441a4801b076a) (w 0xbb405e8812834f 0x7343ae82c90832 0x6140d387d70c4e 0x20bc2828049063a))))))))) (q (q (q (q (q (q (q (q (w 0x1cfc30b8831048a 0x6c1da86190c42 0x18e400a41a78522 0x13f427c8089072e) (w 0xe04218832f1026 0x16bc211845f103e 0x4dc41586290bfa 0xa94144828d0fae)) (q (w 0xc740c281b50b8a 0x185c41885050092 0x1cfc3098833105e 0x6c1da86190c42) (w 0x1fac0d3842d0692 0x4de00d83b50c32 0x1faa0d3c2d90625 0x6c09b87c10382))) (q (q (w 0x18da09bc3b50c32 0x167427741cd88fa 0x1712176c2730523 0x3408d43b58872) (w 0x2f43aa441d8022 0x20604080948847 0x143204ac47d07e9 0xc08d445f89c6)) (q (w 0x12d42124505800a 0x9744cc82668bff 0xf9c25884248c43 0x189e1f484288963) (w 0x21f41fa46298222 0x12e4306462f909a 0x18e622685c48c6f 0x19b602380490535)))) (q (q (q (w 0x1b62341c4e30a15 0x232c27646b58df6 0x1aee032890e8d6f 0x1b6a35fc5270bc9) (w 0xaec09846d18de2 0xa5a098c2830502 0x50c16346d7838a 0x1b6e29b85f28db3)) (q (w 0x143237dc2271181 0x37c20147038086 0x178c43a85708e0b 0x1d2e2d1860a8e27) (w 0x2382c3e10e09 0x71c14d46318c62 0x214e18188d28ec3 0xa5a43ac1ad0505))) (q (q (w 0xc0c305887d8462 0x8b414d48818b9e 0xa0a44ac25d1092 0x1a6c34c48ad9336) (w 0x230642988488d33 0x220612e888105c9 0x2e090800b0239 0xa5a08ec3030dad)) (q (w 0xc0436b4121808a 0x231627185088daf 0x196a317c3d90c5d 0xb643aa465b8d36) (w 0x246c34f469b8fea 0x223a34fc32b06e6 0x1832465c25d020a 0x234e2c581ff05fe))))) (q (q (q (q (w 0xd021f6c31f07d9 0x6140e443418636 0x151e28e85468393 0x152a2a4c51d0a91) (w 0x60c0d8454b8a3a 0x6be0c181ae8363 0x2a20d9c1830365 0xa8c46540a98586)) (q (w 0xb0e21d87048547 0x14d221dc1830df5 0x5f40dc45358a2a 0x96e0bf825a8373) (w 0xd12195c3150655 0x5ec0cc4345862e 0xca618a83288333 0x22aa28bc5170aa1))) (q (q (w 0xa943104551822a 0x1bee15485c48c43 0x252382c4410b89 0x147448340958b66) (w 0x232e2d989309157 0x2316c62d0001 0x18f401e40018c56 0x18ae33981ec807b)) (q (w 0x81a0f6c67703d9 0x19fc12d42078cfa 0x18f6352837284b7 0xdca339c6a706e5) (w 0x1ab41b946778d56 0xdce35783728cfb 0x81a01ec70f0079 0x1b4c32842078de2)))) (q (q (q (w 0x18f637e863c8ca3 0x19ca315c6ff0c55 0x1be432f46738dfe 0x198e37c86628cbf) (w 0x233fc6f90dbd 0x1b940f640018dca 0x19de372867683db 0x19f2316c6c70c59)) (q (w 0xdec00a467d8d8e 0xc7e18f801486f7 0x5218dc31b0029 0x201c00a46a58f22) (w 0xc7618e80148d4f 0x52190c3210029 0xdfc00a437786ee 0x1aae3dd801486ff))) (q (q (w 0x52356c8050029 0x203c00a46af8ff2 0x1b4e40580148d8f 0x5236fc7fd0029) (w 0x1ce400a46e58fca 0x1be640080148de3 0x5237ec7d10029 0x1d5c00a46ff8e3e)) (q (w 0x4e0098380802b 0xe02387c7950701 0x3c1c040098012 0xe063d5870e801f) (w 0x1a92054c1870151 0x1ea435346a582f2 0xc860c483208d4f 0x1ab2355c7870d55)))))) (q (q (q (q (q (w 0x1e6435746ad8f4a 0x1b1e3d986c68d5f 0x1b7a369c7af0da5 0x1e3c37246df8f3a) (w 0x1bc639786f08dcb 0x1bf237cc7a10df1 0x1c5c37f46fd8f16 0x563a780148dff)) (q (w 0x13d2176c19105d9 0x22e4137470f8322 0xb543b247178322 0x95c47c471f85a6) (w 0x215438b473984b2 0x9ba38bc5b91186 0x1c1c34586b50522 0x144429385e50e1a))) (q (q (w 0x1afa148c5b50322 0x4c414b46bf8b62 0x151c10a85f48eaf 0x22b417782808f23) (w 0xa623cac5a70bae 0xb643a947ab90a6 0x1e442f847bb85aa 0x41c07f86fc8f23)) (q (w 0x1f960e0850a8fa3 0xf140ec86ed0ae1 0x13ba123c24700aa 0x1fe634386ed8da2) (w 0x1444148826f0b2a 0x166429381910b72 0x1a7419442918522 0x13bc276863d0326)))) (q (q (q (w 0x172c2398477077a 0x1afc2f585710b2a 0x1a5442a88610dde 0x16c428883130d22) (w 0x178a194c2450a4e 0x215443084ef0b2a 0xf6c47a46958b62 0x88c33d43dd87ba)) (q (w 0x1bbc1b983110ad6 0x1af435c85cb0d32 0x20061e089848ffb 0xae445948058a52) (w 0xc441ed818f043a 0xfd40ec81d70626 0x5a444889ab0d26 0x16dc096864b0c9e))) (q (q (w 0x1441d388f48573 0x134404d801907b6 0x5441fa812d0996 0x22440b48899029a) (w 0x1a4434986970cae 0x2f440283130832 0xb9c3ad824508ea 0x144441187fb0f36)) (q (w 0x20a200cc5b70592 0x208c3fd80190652 0x1ff42d040198592 0x14c02883dd07ea) (w 0x25dc4bc89750572 0x149c2d882450a22 0x224447182708137 0x16644b6414d9186))))) (q (q (q (q (w 0x173c30643db92a2 0xef41e083728caf 0x2e605c812c8ffb 0x1b62403c4a30995) (w 0x5ec0e946d984be 0x194c37a480b82fa 0xfa408780ac901f 0x506067814104c2)) (q (w 0x607d80010c8d 0x75c06080b50072 0x202c329812d0256 0x1b8429a40398cde) (w 0x11ac40340fb8cfa 0x2d407881268a6b 0x1b862a6856e8c8f 0x2012041c0830125))) (q (q (w 0xe7c2fa409388e2 0x21761a3885c900f 0x22e603b8061012d 0x4aa46ac3c109a1) (w 0x1e8a471c05101ea 0x23a60bd818109de 0x10dc475c34b0849 0x11cc26848ef87c2)) (q (w 0x149c239869491ef 0x240e28d85e29203 0x2332483c4370801 0x17342f34115822a) (w 0xc6418a83f0921b 0xf8421b8426921f 0x246e18286569227 0x240a493c51909dd)))) (q (q (q (w 0x8042f549038a2a 0x2436166890c8403 0x14c41c2897b0bc5 0x14c060812c8a63) (w 0xf601e86489263 0xe461c5839109e9 0x1b0c05a80b108fd 0x2c64be8677129e)) (q (w 0x142223fc3e1120d 0xc143c146778696 0x241e27084ee8d87 0x1792493c515124d) (w 0xbc18d493592f6 0x250e23f87e6926f 0x251616682f50619 0x27605a809d07e9))) (q (q (w 0x24009800f0d59 0x8061018200928f 0x80e0c9805303b1 0x25361f084371145) (w 0x1d543f380e51285 0x4b44d681d89287 0x254e2a9850e92a3 0x10161f080e50809)) (q (w 0xc7249bc183126d 0xe2442849558026 0x191c47a4851870a 0x23d6498853511c6) (w 0x24c4471864711f1 0x8dc34c8653128a 0xe9c4594957847a 0x132c29a890d10a2))))))) (q (q (q (q (q (q (w 0x1af436a870d09a2 0x11cc11e823712ae 0xbdc16b88f8874f 0x251449888e30c8e) (w 0x1a6432983110626 0x23e623984cb0daa 0x3bc26586cd0255 0x255e2128429093e)) (q (w 0x258611b823d11c9 0x4c004800f0dbd 0x21fc4a24825904a 0xbdc45984af121a) (w 0x1a4c189831105ae 0x23d625788f502d2 0x10a217cc68d05f1 0xc32346c34d022e))) (q (q (w 0x4b24b4c1690d26 0x194c49846238c46 0x142411881fe92db 0x14ec2d185d30a1a) (w 0x23e22fcc5f90bea 0x154c47943a7874e 0x258c31081b091f3 0x155c2874971854a)) (q (w 0x25e6311831092e7 0x7fc172853b0be5 0x191c498894e92f7 0x168c285464791c6) (w 0x185c2a9860911c7 0x18242d18508930f 0x185c4c385530036 0x24f649e830c930f)))) (q (q (q (w 0x132a4cac89107ed 0x184c454489b9136 0x266e4d6812a9333 0x184c32b49a583ae) (w 0xf0e1e184d09353 0x9fa4d6c4790995 0x133a4d7c1870306 0x149c31949b18d9a)) (q (w 0x25524d9c5b708e6 0xca24aac347069a 0xa943b749b585b2 0x4c007831a936f) (w 0x394241848f0806 0x1d543f889430f1e 0x1b4a4a1c3e107de 0x26e641f8013001e))) (q (q (w 0x1104439885d1285 0x194c323494387c2 0x12a447a897d0daa 0x91440283a70946) (w 0x10d42db84730a22 0x1fcc3f187ef0f1a 0x184c3f387ed0fea 0x26dc15286171286)) (q (w 0x1f8c3f789b4874f 0x128e3f687f50fe6 0xd2c47786010a1d 0x185c30984a291eb) (w 0x21ca1d3c3a7054a 0xcc41b8487387c2 0x12544dac3d31287 0x54c0ae814510e6))))) (q (q (q (q (w 0x1b9403080e100ee 0x1d54164816f0282 0x1fbc38e84a30652 0x1fb43fa87f30fc6) (w 0x25941894141898e 0x5020a2c2d70a5e 0x110430b85510c26 0x25520a0c3a7054a)) (q (w 0x244c2148463065a 0x34c08780ad0806 0x2b643983e104c2 0x21cc05681150dc9) (w 0x2b63c787f107c2 0xdb2087c05b06dd 0x72208ac8bf0682 0x57628685090462))) (q (q (w 0x26d2118c1691291 0xf541b7446380c2 0x9c1b344a380b6 0xd041b3452f86de) (w 0x2b622080ac8aa3 0x143400180410229 0x72c4ab85a902ba 0x1f9c23984350882)) (q (w 0x15430d87f50696 0x11ac1d684ae822b 0x1bd426784d10ade 0xf1401c80930daa) (w 0x10d408a87f30a22 0x1f8c3f787e70486 0x57c0a080550fda 0xe615283a7015a)))) (q (q (q (w 0x109419085fd0b5d 0x34c20140938c52 0x132c44983f4815b 0x110401c85c4822b) (w 0x50640389988073 0xe622080390b7d 0xe9e2ad83070c15 0xeb6152888112e1)) (q (w 0x12be07282dd0501 0x26c1ee85951195 0x201416680af077a 0xca41408985028a) (w 0x6423982450a4e 0x21bc30b8811104e 0x208c3fd879b0936 0x14c2d882a504ba))) (q (q (w 0x23fc24d409b80a2 0xef415c45fd8a22 0xa044c28805015e 0x6423982450a4e) (w 0x21bc30b8811104e 0x208c3fd879b0936 0x17f404d82a504ba 0xe43f488211052)) (q (w 0x26e309849a8033 0x6601c80190fd2 0xeb42f9821304cd 0xa9430985cf1102) (w 0xeb621685c48573 0xe43f482a50032 0xe630b85be8033 0x16ba2fec61b0121)))))) (q (q (q (q (q (w 0x197c0cc480588b6 0x201e25d84248cbf 0x1424439c1370a15 0x12741bc84989103) (w 0x127619981b08933 0x170a449c0d70501 0x18642e148ff8c3a 0x255e1f685ae9293)) (q (w 0x14024b2c44f11fd 0x10438149718a4a 0x252622789488e07 0x26d626588850821) (w 0xc7a4dbc3c50ae1 0xf144c249bb80ba 0xcd424e49bd8492 0x269c34e832a893b))) (q (q (w 0x218e43185ea8d3b 0x22b40d849bf878a 0x214c33541b18506 0x142400d850a9383) (w 0x271630d85c09387 0x17024e3c4e309f5 0x138c27c49c98c2e 0x24be21a892e9397)) (q (w 0x101a43ec23310f9 0x117a24ec449093a 0x19b633689cd838e 0x48612e8121133d) (w 0x270a4e7c1130ec1 0xd2c1b349d189c6 0x1adc1fb49d38882 0xb5c100831293ab)))) (q (q (q (w 0x275e27185ae8403 0x10024ecc2d50521 0x49a4edc3ff005a 0x16cc48749dd8ca6) (w 0x129c4da490f88e6 0x38c19a840693bf 0x278e1a4850893c3 0x154c30449e58aba)) (q (w 0x279e10981ae8c13 0x15424f4c34b06d9 0x157c33545518a5e 0x159436e49eb860e) (w 0x27b615885c08acb 0x100a4f7c68b0db9 0xc424f8c4010732 0xd2c45f49f38486))) (q (q (w 0x27de30c85be93eb 0x109a4fcc6990db9 0xf8421c8425008e 0x17762ee84ec93f7) (w 0x3a4fec1c30a19 0x10a421583b107ce 0x114220836f117e 0x150c0d748bf8082)) (q (w 0x28060b884dc93ff 0x1522501c3e50801 0x138c27e4a05842e 0x28264618270940f) (w 0x16fa505c3e711d5 0xb5413744db89b6 0x283e1f488a2941b 0xd2c0ae88bf0a19))))) (q (q (q (q (w 0x2562508c4e3117f 0x186c2df4a13886a 0x173c17386da942b 0x28661e58580942f) (w 0x140250dc33306cd 0xd241b74a1d8316 0x288625384ca943f 0x109a511c1c303cd)) (q (w 0x70414d4a2587ce 0x13f44f384f8944f 0x7040f349e78b52 0x28ae11787e29453) (w 0x138c516c1a509f9 0x28ae2288a2a945f 0xffa518c6130b85 0xaac2304487890e))) (q (q (w 0x28ce12a827088c3 0x6ba51ac6630371 0xc1414f42118422 0x28e61508280946f) (w 0x247e15081a3123d 0xc3251dc06703cd 0x4c3574a3d85aa 0x206640c800f0012)) (q (w 0x1aba36cc2ff0db1 0xd0251fc0cb01b6 0x6ba1fec02d07fa 0x138c44b4a41805e) (w 0x260623989809487 0x2400780130de1 0xf3c00747458e8a 0xaec0ff43c98792)))) (q (q (q (w 0x29162fa85f1042a 0x26e641f80091371 0x78a523c48f0906 0x9c2524c02b0046) (w 0xf9c40347398e72 0x13fe2a184fe900f 0x28360bd817f1419 0x11442e282ab0f19)) (q (w 0xb5446b8a0c9497 0x2832526c7890b6a 0x1c143cd4a0d8b6a 0x29460e08296949f) (w 0x1884140809f0d49 0x48414b81bb05ca 0x9743d38179133e 0x23fc3cf4a53854a))) (q (q (w 0x1a9406d887491ff 0x36e12e810701fe 0x9fc429819b0571 0x5e43d3830305ca) (w 0x1a9243ac2a504ba 0xb9431086250cda 0x9740bc87a70606 0x3aa312c2a510ea)) (q (w 0x19b643789d70146 0x32c06d87610d49 0x7fc16086250cda 0xa0413f88750352) (w 0x5e418182e50c42 0x32e152825d0f4e 0x1064216843511fd 0x39c1648797048a)))))))) (q (q (q (q (q (q (q (w 0x2bc04f86a50c42 0x294c3c280ef0242 0x36c39689c50f5a 0x36e15280cb133e) (w 0x1e9c06d81c510cd 0x294c12e82970242 0x5e415c82a50196 0x32e0658a530f4e)) (q (w 0xfd423986390f3d 0xf64093864b1122 0x16cc08b879b0862 0x39407087970d4a) (w 0x3bc06587b1054a 0x49a06dc09f015e 0x18643cf462592d2 0x3bc2e186250866))) (q (q (w 0x36c3a682d9015e 0x48417980cb0f62 0x1d8608b879b054a 0xbcc3b0842d0c49) (w 0x2bc07782a50242 0x1ec406d874d05b2 0x82c52447618196 0x21844bf809490cf)) (q (w 0xb64093864b1122 0x293a43ac47d0b66 0x1e5c43a88ff8862 0x1d343b086a501ce) (w 0xa94057809f01b6 0x36e07780cb0f62 0x202a3b0c2a50c71 0x244444c85eb0292)))) (q (q (q (w 0x1a44349869710c2 0x7043c282450626 0x185c42987ad052e 0x21bc3cb85b308e6) (w 0xeb43b0879f0936 0x36c14088ad0592 0xa9412e87a702f2 0x293a06dc0cb0f62)) (q (w 0x21d4447876701ee 0x2bc3a687b111fe 0x267c12e82dd0262 0x36c44a87a70196) (w 0x1a920a4c179054a 0x34c0738761838e 0xb7409881490f2e 0x225406587a702f2))) (q (q (w 0x267c152825d0536 0x90c4bc40d381b6 0x33c3b040e780aa 0x34c14086210536) (w 0x19b406d82a504ba 0x5e40d481ff0582 0x188413f81230f4e 0x225412e80d30502)) (q (w 0x34e06d899f054a 0x144418889f911d1 0x1e8c2d882450a4e 0x52430b87ac8293) (w 0x32c3d885c101a6 0xa6c0e0878505e6 0x36c4cf82a504ba 0x32c228872c8197))))) (q (q (q (q (w 0x79a065c2a50b8a 0x1a0a069c1a10046 0x15409640db838a 0xb0629b89c68293) (w 0x2682336c61d08ad 0x16a448b46838352 0x21d62a9866a8ec3 0x1e3233bc4e30ced)) (q (w 0x11cc48440cb8196 0x23fe0de897291d3 0x32c3c488c31419 0x32c50687889213) (w 0x15662ac8a1892d3 0x25ce0e1834f0a19 0x1eb44bcc4490071 0x242416a8691123a))) (q (q (w 0x1e143cb80cb0f12 0x13e2484c78d0552 0x21bc3cb497f872e 0x154c44049099212) (w 0x27e61a18a42938f 0x1e7c506c61908ad 0x1a2446c83f508e6 0x30c1ec85b505c6)) (q (w 0x1cb421880cb0f12 0x2352484c9091496 0xaa42e048d588e2 0xf540b780809433) (w 0x9143b387150f5a 0x3dc0268055046a 0x49c096831305c2 0x11343cf89290e9a)))) (q (q (q (w 0x30c1ec87a702f2 0x1a4434488d90ca2 0x32c3c482e31186 0xfd423485f50592) (w 0x1a242d088d90b92 0x1cb406182e30d02 0x5fc2e085bf0556 0x1e142dd83d90302)) (q (w 0x24243d8878d1432 0x1cb2040c0cb0f12 0x32c3c482e31496 0x1ec430980808303) (w 0xaac4b240819212 0x10c43cf872d0f1a 0x20448487b1085e 0x17d4248874c8103))) (q (q (w 0x1e5a38ac2c905a6 0x1e32040c0810122 0x1d9e3c2874d8df6 0x2022b1c0af0ac5) (w 0x20648487b10c26 0x1c5606587150f11 0x25a2484c3b109bd 0x1e8c35f870d0d16)) (q (w 0xb544e487ad0b1a 0x2042e086130f62 0x28ea4b2c0cb0f12 0x99402386a5034a) (w 0x7045218297053a 0x25944e886030f1a 0x1e7e2e086390f3e 0x1e1412288d712d1)))))) (q (q (q (q (q (w 0x184c3d882d50f3e 0x1e244e487ad0b82 0x32c526479f8196 0x1e7c1548785048a) (w 0x235c13749658f1a 0x32c3c4817b02fe 0xaa43c282450b0a 0x5fe040878d0f3e)) (q (w 0x10c417188c707e9 0x17d43cb84690186 0x184c0bf82c90e2a 0x1e244b287b10b9e) (w 0x1cb42c885850196 0x2043c6879f0556 0x254c1ae892a8103 0x168c305828d10a6))) (q (q (w 0x185c2a980391102 0x1e9c0bc80810f5a 0x1e6a040c78d0f3e 0x16fc0bcc0810882) (w 0x2bc201417f8c2e 0x20429e879a85c7 0x16164b487b10c26 0x202c0bf82450f59)) (q (w 0x16162c286871356 0x284422fc28f08bd 0xed43d1894d0696 0x1e9c0e585850a22) (w 0x5fc3d680810f36 0x1e6c21c874c876b 0xed61da87850102 0x18a41b683370d49)))) (q (q (q (w 0x1341a58a11139a 0x22d40bc81d10f46 0x1e9c0be81cb048a 0x1e6c065878902f6) (w 0x26ac0bf87ad0102 0x1e6c22087670d0e 0x6043cb40818102 0x283a040c081076a)) (q (w 0x28ac39b40cb8202 0x5ee1d08a0482f3 0x4820bec39907f9 0x185443a4121854a) (w 0x37e06f8a3e82ff 0x27d2065c4430195 0x185450b41818882 0xff62dc870e876b))) (q (q (w 0x5022c2c5cf0f29 0x16ec0a641418b9e 0x3ee28a80fa829b 0xbb2319c5b70c65) (w 0x16c449a42ed8b72 0x14c62d885308d4b 0x512387c5b310a1 0x184c0a041458482)) (q (w 0xe1e1c385308283 0x189a298c47b0e1d 0x11c41b94627813e 0x65c139470f88d6) (w 0x1a76040869c8e2b 0xfd4396c8c704d9 0x17c42f984690592 0x174424288ba8e6f))))) (q (q (q (q (w 0x1d361b0857a8ba3 0x13c23b3c2a50b85 0x1e162dc827313de 0x21323c4c3050c19) (w 0x2523c6c12710d6 0x16642cf85e71296 0x20dc4a347958b66 0x1e6e15688928f2f)) (q (w 0x12b633986c50959 0x224423d895f07e1 0x87c28b46c590c2 0x1e7e2af850e843f) (w 0x18423d1c5fb0b5d 0x221420747a78abe 0x1ec648484dc8f5b 0xbb2405c61311e5))) (q (q (w 0x97451c485190aa 0x21d616b85e690d7 0x13bc1c6852b1165 0x12c2278c08109e2) (w 0x1a8c1a244b18696 0x1e442a085f0868b 0x1a8e07b812a8a57 0xf72442c081134d)) (q (w 0x20431843dd8102 0x224e040894e8c63 0x2392316c0810c59 0x20433d48c78102) (w 0x19d604086748cf7 0x7b2315c0810c55 0x20400041ed8102 0x22ce04088b28003)))) (q (q (q (w 0x191a46bc08112c1 0x20405846478102 0x20604087388163 0x1fd239cc61b1431) (w 0xacc39a48e5891a 0x242627187e491e7 0x25341a5828f0a1d 0x20840c887be851f)) (q (w 0xa3e1478704926b 0x164321c8850c85 0x251e22086fa80b3 0x253e250846b0229) (w 0x4c004800f0df1 0xf442bd495f905e 0x12143a245398a72 0x444213457b8926))) (q (q (w 0x644139496187d2 0x8c1ca836892cb 0x8e19689f113b6 0xda60f4802503c9) (w 0x1e324b3c18512cd 0xa844b1496981ee 0x1294250897c92c7 0xa640dd88d0934f)) (q (w 0x1842468c2a9053a 0x147c4e149ef90a6 0x12428449f58a42 0x126290851f0a16) (w 0xd122b2c56509dd 0x290427c43458c62 0x14740fa8a0589f6 0x28418e41f58a42))))))) (q (q (q (q (q (q (w 0x32418e40a1805a 0x3260ba813501aa 0x356290851f0fc9 0x4d615381050539) (w 0x79a153c25d052d 0xbba031c0630342 0x9fe13f828301ae 0x110e221806906dd)) (q (w 0x1f9617980ef053d 0x178a02bc64300ad 0x18da321c5cb08de 0x10bc2654637860a) (w 0x11cc5094a0f88e6 0x148428e84fa9427 0x270c22b882e8a3b 0x72250bc51f0a42))) (q (q (w 0x20ba024c50b0092 0x147c02441c99386 0x22ca024c52103f6 0x18740e441fb843a) (w 0x72650b85210a3e 0x20ba06ac0d50fe1 0x1fc62e289f5089a 0x12206ac0d50f8d)) (q (w 0x1263f882a5055e 0x1f7416a829101a9 0x20fc0e488430092 0x285c4fa882f0c3e) (w 0x7d40ed850a81ab 0x35441b851d0092 0x126290851f0fe2 0xc4a06ac89b0625)))) (q (q (q (w 0x16e413741c98c46 0x43404541db8322 0x1ff2045c3e504ca 0x7d626584cf08da) (w 0x11b607980f90c61 0x179228ec0531125 0x1b1228fc5cd059e 0xd6c280452187b2)) (q (w 0xf0e23b83c28c47 0x4a2362c3bd0e1d 0x15c2387c05101f2 0x6e23e3c5310a5a) (w 0x86e0ea81d90436 0x17923eec1b50a19 0x18b412d47f18b9a 0xb440ca826c84b7))) (q (q (w 0x1fc616687f0832b 0x1432417ca350ce9 0x14642d04837838e 0xeac2b445198a36) (w 0xb4413643a5874a 0x1fc025418d831a 0x16862a988c48097 0x20fe11f82390ce9)) (q (w 0x210e23d846f12f9 0x226e17a82f70ce9 0xfd41fb838b0d39 0x285e48d872a93eb) (w 0xa5a014c0290421 0x142a108c187030a 0x28e62718a2b8aa6 0x6ba51fc5a309f1))))) (q (q (q (q (w 0x1240ff4a418a82 0x2466024891883ff 0xb822bcc0490af1 0x12416e42e18092) (w 0x23ee02488fa85bb 0x10ea49dc0491275 0x124429443b8092 0xb9602482e490a7)) (q (w 0x2302469c04911a5 0x1243d548c18092 0x2602480088f57 0x4a007c049001d) (w 0x1242fc40138092 0x25ee024897a8bf3 0xae2257c049095d 0x1244aa42b98092))) (q (q (w 0x29160248a4492ab 0x270245fc049117d 0x12450849c18092 0xf2602483c89423) (w 0x27ba468c04911a1 0x1244b349ef8092 0x1e9451c87ae8093 0x8e42b84967830a)) (q (w 0x1bf228bc5690a2e 0x44c14e45698012 0x292612285709473 0x27ba417c21d105d) (w 0x4c37249ef90fa 0x4c3634a4b8012 0x17ac1028198949b 0x66643085271202)))) (q (q (q (w 0x816009800f0ad1 0x15a600480130d55 0x7fa1d3c3a711a5 0x30c39a4901860e) (w 0x30c3b64a4f8f9a 0xb542f54a538e56 0x295e2cc826e94ab 0x2936004800f1499)) (q (w 0x296616582d1118d 0x296e39f80c30fad 0xa0a52bca570bcd 0x27ba52ec1870306) (w 0x30c3ef49ef8b9e 0x3143994a5f8e8e 0x1d020b5c16b0e52 0x1e9a530c7d90186))) (q (q (w 0x8d437047a7860e 0xdac1b4850f0776 0x27bc17246e18382 0x9744358a5d115a) (w 0x27be29384f490d7 0x49a531c1a3140d 0x11542568a6581ee 0x258a22ac47b08e6)) (q (w 0xbec0ff44ad8346 0xee426242fb8602 0x258a533c6570cd6 0x3c00a49638336) (w 0x1cd2534c0090026 0x62c27744238846 0x29b61cb836a94d7 0x29be25e84c312bd)))))) (q (w 0x20aa010c02113e9 0xfc0f149f59486 0x15a6007856894e3 0x289a525c00f1495) (w 0x6fc51c4a7384ba 0x4d60e08134837f 0x28e608681130df1 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25994340227052891329839108),(4,119860593524869),(5,963870386419859607),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,8412530502476195242009),(13,13356032097),(14,14295441460),(16,3791284591385592259339281074227652128648871942),(17,7969952822025636069509),(20,98967322140813),(28,1974488),(30,84929621543246900267909127),(36,102266125492391),(37,59847953106111429574983815),(43,19948161548430509430849540),(44,19948751844240868136501252),(49,6789217063577542926469),(56,10367606130769331109908),(58,1445708812874612816),(62,14564114528),(64,419247152002633912475140212974032112369668),(65,62871780364728738858016908),(66,129359674934286682879205468),(67,1873550777609027664),(68,1126024165952250003),(69,959367336615452819),(70,67102393548584484380786833),(72,2097365),(73,5213114123222961911843819634081924),(74,102763306749625409193877524),(77,16980041909),(78,841834288957424684238159142931),(80,7342691439533838475398),(84,100067639189659),(86,7969952822025031950483),(88,168797668150216573936684183442075429158916),(92,10330573013989153898501),(100,4381493223491685054086858595696774),(101,14429659283),(102,14496997529),(105,6789217063577542893701),(106,3579091739248066789424),(108,689132662241525788),(109,130857253134511),(110,14496768052),(111,815235655193903188),(115,3246906202691444310033),(125,307042076661112988414421516332),(135,972891882010058887),(138,287231409033736143941413781524),(142,101167352135855),(144,104465887043719),(152,76169374120719644240347284),(154,855784545857036441),(155,1630375),(157,17181253785),(159,1507481),(160,16980222140),(162,563013732679778349),(164,10330573020586223763473),(166,126033763704625420093005844),(167,14429905049),(174,1017922379652071558),(180,3449113),(181,810733705034899477),(185,175925887311889),(188,548888),(189,138554573168781),(190,125359158239381),(191,16980517054),(192,14430085256),(198,1387137825308483604),(202,1387164214124453908),(204,38093642501896102335240120449146486779623965523972),(211,175930249445405),(215,810742502202318980),(216,68915560935102388437680260),(217,1026919682362613892),(220,161631296610310),(223,7010591510957722427527),(228,3246897199340480266248),(230,4612082381927397867549),(237,11363649245956354228265),(238,833265998501306502),(246,1806001728584532012),(250,8276094665860639745236720700555330),(253,2150158270771006118244577152696359),(255,102266259734690),(256,14020966716627279904813),(257,89464348029139843910148101),(258,981897982156111924),(259,128452353101016640017170444),(264,104465954168995),(268,287229897655069168270477279252),(269,89471357805394803795492870),(271,201218077605927),(274,17181614233),(279,14497013913),(280,18858098736),(291,279807093712985176152765308945),(301,19949416080169151068422148),(307,103366375415972),(310,1387141674136010772),(314,3514653),(315,846777897163399315),(319,623978001639660807331530440857),(327,130856313856183),(328,4612194980714644938793),(337,100617461948569),(339,855785096552554662),(348,9335079422629535613090),(352,139104396026020),(353,968391031027835033),(354,124258908332187),(366,851279847053607069),(368,1139514621251829917),(369,972894631594852373),(370,1139514621721690274),(373,2097305),(374,881506399244266231986032812052),(376,1017933926738911410),(380,1801474489457164318),(381,860288145685758111),(389,2287666510257906286612),(391,17181360224),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(404,309519165886913842518499491881),(405,1459221259950268420),(413,12415565848),(416,1026937276964839556),(418,2878011867357325082628),(436,828759099802173573),(441,15053020595190753755202),(443,923326993851793540),(445,932334193106534532),(447,986377388634980484),(448,119860593524899),(451,114861087508177387602452557),(456,107598678058756989990314020),(466,13577312604388730724423),(467,77380476912862689488027807),(470,1507417),(474,1139543212245295261),(481,12987070831177165807633),(484,123709689569415),(493,37782326460230224746815508),(494,262468981064678267941168398340),(502,981902380739747986),(505,12544200349672429617172),(508,7896161325634938413108),(510,107598382910851808959569961),(514,8117535783463230546077),(519,12617996333166656798742),(522,10367493556174091501590),(524,3246897199340480282644),(526,963859941059395735),(529,819740904289640469),(541,105015844151461),(545,968388282382753937),(554,3122274486591945712392661355368775684781711380),(555,2097377),(559,1031433178735632535),(560,14295687321),(561,118761014304901),(566,15089828501747556081668),(575,120960709206164),(579,9335065929974743187652),(582,1499289),(588,1135030266232471708),(589,17181368501),(590,8117526753722108256404),(593,1085486270740832391),(598,1031427681043259561),(599,64382089111547529435299997),(600,123709756735703),(621,123709890953425),(632,32519705027659348935003224510071125509804759826468),(639,8449626711987856973988),(642,963857191877664901),(651,911234489795985227493329715241),(652,15237542093418975084594),(654,119988322751631005075972102),(655,14020088509751603191861),(656,1032479776197398126353835532365),(657,125909249663140),(661,77380587633869427217891501),(663,118761216065669),(664,114860497212358231730036813),(666,12986944727089064615967),(668,1153060609002946765),(670,17181630677),(674,819741999438700567),(675,1080994217999302828),(676,1135039063399170220),(677,1135037413527748780),(680,8412688191693260423366),(684,140753663287472),(689,990910679572062229),(690,2353026940507877404979661744947236),(692,981897982156013608),(700,77682782100701645718757512),(701,9335047910074916995096),(706,1130504673687732372),(709,138000387637410),(720,16175112390),(744,1153060607526084765),(748,14020088509750529458227),(750,7220847341088565082198787138027581),(758,9482765988852080984242),(764,77380587593326033978753186),(766,16980517077),(767,8302007728900404797638),(772,140754267545822),(775,15033639008),(784,103366375415941),(785,1062975419496824969),(786,3246906213136804790292),(787,972895730300788883),(788,972895730301067411),(789,1769972931565568044),(790,1823994134176776196),(791,2393611563733162676467502080507924),(792,1842008532686258180),(793,1032474637598514425730978979908),(794,2072729),(795,1153058958661312671),(796,1843384),(797,97020577083078641820778516),(798,14352044320389790793794),(799,29319919527920164951080982),(800,3246906206539735023636),(801,14020088509751603454037),(803,983009019246974761539977076761),(806,1261089815185793046),(808,3514649),(809,3547417),(810,114852565098911132782731356),(811,140754468716734),(812,14295572633),(813,3547423),(815,14646949005897947717636),(817,3252519),(819,1384601),(821,140754468847806),(822,2072801),(823,3547433),(824,124259512524978),(825,14499618272979467206722),(826,1783483730447679532),(827,15973785815),(828,29319919509904116838473757),(829,1842030525603495980),(830,14942340130748496445506),(831,3252585),(833,1139536614974202029),(834,304562569583731467790135738438),(837,3547445),(838,972895731106373767),(842,126035128867289459990429732),(844,3547457),(845,138550680191037),(846,30225949706249592599789572),(847,262473514794756239832709087236),(849,10330573045875393896456),(850,940942028867007175288410374204),(851,80273342496875),(852,2810177),(853,756685010740740136),(854,1026900988382969956),(855,954843394345042004),(858,3449189),(859,103065206253218178899132484),(861,7969822190145430036613),(863,14020088513050473963580),(865,1135012121739755550),(866,1010193228122421061515146305602),(867,1134987379439861884),(870,2892057),(872,3481957),(873,1080944183911415920),(875,828762948696924319),(876,9224218816401206665373),(877,9445872513900143747260),(879,963850593599782998),(880,61148504208535765924159921121582260328),(882,100065357119620),(886,128452648465125391567962148),(887,3481969),(888,684627416702812184),(891,2072792),(892,1008886589873487968),(893,14497013929),(894,810728206269186100),(895,657604719426961424),(897,15167725703),(898,1761464),(903,84628054391816724358004743),(905,2535603292889062655211326757535792),(906,93091568209844249846513669),(907,126034354072493372836585513),(911,138548934582325),(918,1535760461839237140),(923,348491185633594428224532265017248030425108),(924,139104395649193),(929,89464348029142593159110694),(930,981897982155882520),(933,140753462124734),(934,9445818464107209892037),(939,623977397139857511869121265812),(944,125908377297060),(947,140751985369269),(953,711649014467035166),(959,972894631594008597),(962,257522057164172478927826354196),(964,1153058958459986079),(966,292182262275129505533183311892),(968,77380587633869427754893516),(970,309512818362206001125778497556),(971,1026940575633997924),(973,6936791021115223023769),(975,13288988838),(977,1157556511042060466),(979,137453853073567),(981,6789226075725002719382),(982,13023824702788266934294),(984,9445746396616225054880),(989,98966516506685),(995,63145794568354657593000975448725364784),(1000,6752319063033396625460),(1006,15168225319),(1010,824256599484260375),(1016,1711436585663037499),(1020,93393799696301145501483044),(1022,123314603042287727034376258),(1024,279807093712985204193801904176),(1026,1126024166489415858),(1027,120411020517574),(1029,16980492510),(1031,3023129),(1036,981901280825409620),(1042,981902380337037398),(1047,3910993502291739598854),(1051,124258102993031),(1055,14610330271413866733609),(1057,119688268305299409180672066),(1059,118760410251345),(1060,855785096552554646),(1061,6936804533563372576901),(1062,103367511432038939215175702),(1063,6383316631413488566420),(1064,1032535084037082625523725967380),(1065,105015642783906),(1066,3416421),(1067,3023205),(1068,28413003779752410652786696),(1069,12618009843414641926169),(1070,118761685926095),(1071,3383639),(1072,3416445),(1073,309520072655047512639406735420),(1074,309521886338974382107604516952),(1075,57128534157826009028796549),(1076,15973376166),(1077,76472749273756971239284884),(1078,12617996333166656643094),(1079,1745080),(1080,972894631594459269),(1081,15973761223),(1082,14020088513050675216429),(1083,119309091897396),(1084,14563311640),(1085,14563409944),(1086,1076461478293684399),(1087,3121473),(1088,1949922),(1089,140754468700348),(1090,1751936540138848260),(1091,123159798841440),(1092,175925417607197),(1093,828762947891486870),(1094,828762948092813462),(1095,828762948696793238),(1096,3416405),(1097,1787965337157812228),(1098,828762948898250902),(1099,124258102993065),(1100,3514721),(1101,1783483730783207455),(1102,1445708813008830544),(1103,2629941),(1104,14020088513050675347509),(1105,118761685926038),(1106,3449173),(1107,4279923881266418958356),(1108,140754468831420),(1109,76171182140342292813521032),(1110,828761849185280148),(1111,972894631258988692),(1112,959375034605666356),(1113,262470492037476332793191841836),(1114,10920981453922841731110),(1115,4169419057209629024276),(1116,7674638256169058181253),(1117,9445872513898734067869),(1118,21476401200),(1119,124259243835560),(1120,6789226077374270161046),(1121,3416373),(1122,15973785798),(1123,1819512527466643500),(1124,12581201904967103053844),(1125,309521886043754414385807376404),(1126,972895731106103431),(1127,130855172759721),(1128,7010587001310781128854),(1129,9445732860525622345887),(1130,12987016787981637427277),(1131,1819512527466668073),(1132,3514709),(1133,2072760),(1134,17181352105),(1135,101166412488840),(1136,23689936956),(1137,16846274726),(1138,16912687228),(1139,12416393268),(1140,841837009926003066741935742996),(1141,122060287959250),(1142,12349366422),(1143,14899929301),(1144,37783433305389451108917273),(1145,101717040767000),(1146,141301674320038),(1147,12987070831177165873232),(1148,140754468872414),(1149,9298240002969432588484),(1150,1031448573777313925),(1151,132504440135849),(1152,860289794953199775),(1153,1711436585663029340),(1154,3579091739248066805820),(1155,107602773289988398068310052),(1156,130857253134505),(1157,2097241),(1158,1711436585662906427),(1159,12544348973408136634435),(1160,3449129),(1161,122060220833942),(1162,1445703860575453192),(1163,125909249728676),(1164,76171182104325592368906373),(1165,1153060607727427743),(1166,175929444237353),(1167,1031424932129874068),(1168,1139536614974398660),(1169,1126024165750956215),(1170,4612235519711582265385),(1171,13134604256868827963428),(1172,102762273731957281459183645),(1173,1153054011731607725),(1174,309521886338924840862301749308),(1175,12987070831177568526361),(1176,10330573044776553357317),(1177,1080989267109322861),(1178,8412679160296561352741),(1179,108312969494662),(1180,175929444253737),(1181,77380550699847784177729740),(1182,4612235521360849780796),(1183,563017030878797872),(1184,14564114516),(1185,972891882479747205),(1186,175930249535519),(1187,14429905065),(1188,15101001881),(1189,3121493),(1190,14430150806),(1191,287231408923037664550891175956),(1192,257518126310462717474587705352),(1193,16174858406),(1194,8043748802220791185540),(1195,75566202636138020875944082),(1196,4612100397977322299417),(1197,10330573020586223779857),(1198,1261090914697420820),(1199,1008926177124515936),(1200,999917878961954963),(1201,846777347407716521),(1202,93091568209844249846685716),(1203,10939662436),(1204,292182262275129505533585989652),(1205,100617461989524),(1206,15975276731331676151813),(1207,445709193639261111366344572953),(1208,125907236061293),(1209,15167987847),(1210,37783322674486047780020244),(1211,124523971592764575579807764),(1212,1974485),(1213,633901773896662832675353378978),(1214,14610298737421724516418),(1215,1031448573509214404),(1216,1032479775975951629076266516540),(1217,3023201),(1218,279807093712985204193801928752),(1219,16175054945),(1220,141302546006116),(1221,17247993968),(1222,990912328638914717),(1223,138549807865980),(1224,2531609),(1225,1391660665046990856),(1226,126034796735813694035361812),(1227,2924841),(1228,16980476092),(1229,1337617469518561288),(1230,11363577184513824161817),(1231,104465887043734),(1232,1139536614974136484),(1233,6896586310089920511056635331493908),(1234,257518126310462718574099349512),(1235,119687567288493311217205314),(1236,16980361406),(1237,3481897),(1238,12987070831177568550941),(1239,103366442524835),(1240,1265564827914010704),(1241,8458074323888559693652228924153924),(1242,292183169190877665041144496150),(1243,111225344855152483302244369),(1244,1080983771162443888),(1245,7785255666367503343748),(1246,34156139369260889183813649),(1247,2535588436701712348950125752057873),(1248,9445872507299181199522),(1249,15973761121),(1250,16980517048),(1251,1974498),(1252,1974456),(1253,15839568068),(1254,125907370434695),(1255,828762948696793223),(1256,15973785697),(1257,14430109892),(1258,19275996696640531701773557191911440404),(1259,137454323122354),(1260,563012082606710825),(1261,990910679573217413),(1262,1950107018840948756),(1263,292183169117072673797705031702),(1264,990910679572783237),(1265,15973761231),(1266,1851599),(1267,8449559153044570308740),(1268,118761685811336),(1269,140754468331679),(1270,17181352089),(1271,881451091183207301929778053156),(1272,972894631594926228),(1273,175926021529617),(1274,8265033158364754640992),(1275,1843416),(1276,125906363686983),(1277,122060220833927),(1278,124258102878343),(1279,71637304344289428509073540),(1280,77379554490089514531545245),(1281,990910679572709523),(1282,8707894651362471149736),(1283,15369535652),(1284,15385107008019447037972),(1285,122060489294039),(1286,225),(1287,12987070831177568542805),(1288,125908511277224),(1289,563003285439946777),(1290,16980517080),(1291,77380587507737297005297688),(1292,17181368489),(1293,1031443076219535558),(1294,129757741613093),(1295,118761216139400),(1296,12986944727638820446239),(1297,828755251175686279),(1298,999919528296767638),(1299,828762948696875158),(1300,828762948092854408),(1301,16175087782),(1302,1031448572636504197),(1303,125907236102277),(1304,16980312248),(1305,11364000557514084491284),(1306,218256145440774),(1307,824256599485046934),(1308,8264965591174996852832),(1309,828755251310133381),(1310,175930249560117),(1311,138004548853956),(1312,76473302878739515617616004),(1313,125907370434729),(1314,77380587633858430155210914),(1315,8855432568010047725680),(1316,13577312604388730732585),(1317,119860593524918),(1318,1135026966690889852),(1319,819754098429173781),(1320,855785096552530089),(1321,6641539518845151330325),(1322,14020088509751603462197),(1323,940927521757207821935511511076),(1324,1819512527668027438),(1325,8264952076524132671509),(1326,101167217795220),(1327,8855247886883912065045),(1328,8412526029114077519893),(1329,125907236200617),(1330,10330573045875393896468),(1331,77380587516763741875585182),(1332,981897982155915292),(1333,107600485893723258083909730),(1334,1067465824917815432),(1335,1008928925768999008),(1336,55617081717386495296462983),(1337,828762948898201750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1465863,get4 s1465863 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1465863 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29d605a80c10c61 0x1b8253bc9f90825 0x1bc41a186e180ce 0x29e6077810d0826) (w 0x1e2a3abc25d0ead 0x1d5a53dc18312d6 0xc0c14b47578382 0xa0453ec2dd0376)) (q (w 0x5ec0184a7f84ba 0x1db41828a508063 0x8ac10481fe9503 0xa4c033836903ce) (w 0x8ae13286fd04c6 0x2232149c9830add 0x2a042d386110456 0x129c3b68305037e))) (q (q (w 0x29ec31c8a7f0fae 0x82c4294369893e 0x1d5a0f1c29703c6 0x15be24f80af10d6) (w 0x4d23abc94902d5 0x1f5c253876d060a 0xda42b7816b0eae 0x2f439f4135815e)) (q (w 0x214c528456f8eba 0x1d5e057825d115a 0x225a435c9c90fbd 0x1f62207c40f0686) (w 0x163432a840f09c6 0x218423983d9136a 0x283c364885f0d96 0x6643e3869c881f)))) (q (q (q (w 0x51433a865d0476 0x103c07c8893110a 0x218437783f1121a 0x283c36586cf1122) (w 0x184c3ef87e108e6 0x2d406085c10c2e 0x18e43eb86670e66 0x1d5c3e781cb07b2)) (q (w 0x4d60578a7b026a 0xc0417d82dd12c5 0x1e6c53d8a7c8333 0x46a180c25d01ae) (w 0xa5c0cc822714e2 0x66612e82dd0376 0x66232eca7b14fd 0x162a3abc0cf04fa))) (q (q (w 0xc7c14b85af0376 0x6ee08982fb0642 0x6ec08d88530241 0x10243ab82670336) (w 0x6ee07080cf04ba 0x6ec20e83050421 0x66c46041bb8812 0xa6c0c282dd04ce)) (q (w 0xc0432e81bb112a 0xd7c28741bb84ba 0x10ec43e85c503d2 0x84609882bb05ca) (w 0xa5614a886705f5 0x9741408211052d 0x84653d81c112d6 0x9f412e812f03c5))))) (q (q (q (q (w 0x3ac14a811a825f 0x214a08dc09f025e 0xa5c08d82670336 0x10241f781c104ba) (w 0x3aa08dc1bb0422 0x4be04f8003020e 0x3ac17781331461 0x7c400381fd135e)) (q (w 0x84404f812f0236 0x4c208dc1bb07de 0x7aa097c28105ca 0x4c628085c506c6) (w 0x28ea08dc11b14e5 0x103c3f0419d833a 0x18e43ef86130fae 0x46c1b489c91432))) (q (q (w 0xac51d41bb81de 0x3b62e2813301da 0x6ec04f811b07de 0x3b604f80ec8377) (w 0x28620ddc1c10375 0xa7443481e38c06 0x6ee0e081bb0536 0x274414b81bf0455)) (q (w 0x1db43ec83051116 0x26b42f584a70a4e 0x224446c86cb0e16 0x1f8423a87bb012a) (w 0x18e43ef86130fae 0x1d4c4e481c11432 0x1e2c09a83d90376 0x1eca04ac3ad0236)))) (q (q (q (w 0x68c256819905ce 0x3ac0e080d28237 0x3ae4c4849a81a7 0x27c099811b01a5) (w 0x34e075891f0b8a 0xbbc10582150261 0x12b415d82e505ba 0xa6c0c280eb0346)) (q (w 0x974069899f112a 0x16dc2d9840907de 0x3ae0cf89a081a7 0x1f8408dc6131431) (w 0xaa404a85b301a6 0x34e2ab850a812b 0x4c60ff858b0db1 0x6f43d3855f11c5))) (q (q (w 0x3f607e86e48267 0x13f427d839b0a91 0x66644989a6826b 0x26620d1c6990de9) (w 0x27520ddc1410a8e 0x17c51141eb8b6e 0x8ae1a0836a8423 0x1cd213ec61311b9)) (q (w 0x7fa14ac667012a 0xa04143825f0336 0x6f40f4428785ba 0x2bc21182870496) (w 0xb5c32f424b8f1e 0x23542f58327134e 0x1c2c0f584ef125e 0x23642ca86d10d96)))))) (q (q (q (q (q (w 0xfd446586b91122 0x26f438e806b0496 0x11cc30b87f31266 0x1fd43f685c10b66) (w 0x1fac3f181cb07b2 0x2543338639052a 0x16cc239821883d7 0x7ae13e81ea8497)) (q (w 0x138c53183630af1 0x7ac2e288dd052b 0x1b94067875483d7 0xeb413e81ea8537) (w 0x1204245801283d7 0xc0635b83f085df 0xc0446c85950109 0x21629385b307e2))) (q (q (w 0xabc04a81eb0f99 0x8c6118812a83d7 0xb82180c0390fbd 0x7ac3e643418abe) (w 0x223c3c04095812a 0x11520f5c0ef01ee 0x1944209884d074a 0x1a1c344885f0dde)) (q (w 0x1c321b1c2710d02 0x16641b1436993ba 0x16ec1ec83691142 0x2544ac80c305aa) (w 0xda6236837286c7 0x25c21d6c2a911e5 0xcdc280440f8646 0x69419b8031034a)))) (q (q (q (w 0x3f608180fc8063 0x129c4ef858d1259 0x149c5358a288207 0x10762f387070d6a) (w 0x289c14e860310d1 0x2644093429d8382 0x20c4293836288ab 0x3bc30c87ff0c2e)) (q (w 0x1c3435f88308903 0x1634138868b0c2e 0x22343bc448b8b26 0x20c4293836301ee) (w 0x1ffc15484810c2e 0x16ec30c82d50916 0x20ac39f87eb012a 0x25430c826914b6))) (q (q (w 0x1bbc53c43638cce 0xc8c380870910be 0x1d1c293808514aa 0x277c39586170226) (w 0x25450985bb01de 0xa7415483d908e6 0x25450987350552 0x1ac4de8710810b)) (q (w 0xaa43a3841d0a4e 0x16342c787350c2e 0x11cc5098741010a 0x16ec16a866706c6) (w 0x1b843634085812a 0x43408983230686 0x1e0c4c583f70826 0x129c448885f0dde))))) (q (q (q (q (w 0x1e3432586490c9e 0xf6406180ef024e 0x199c3a480950b76 0xaa430c80851066) (w 0x2143fa82a9053a 0x8d44db872686c7 0x13ac51481e500d6 0x1bbc4ce83f70316)) (q (w 0x192c32788c31122 0xaa414e80ef024e 0x164c4c587f50382 0x199c3a480c306c6) (w 0xf6404288331076 0x21630c80950b76 0x1be211ac40f14a9 0xa5c1af82650062))) (q (q (w 0xa7402380ed0c06 0x27244fa81c11212 0x186404a826907de 0x21437d82a909ca) (w 0x218411a89808063 0x29dc3b986c1034a 0x40c082810701fe 0x16ec16a847301de)) (q (w 0x19c51440ed87b2 0x43408986f1034a 0x284c15480ed0e56 0xb5423980ef0206) (w 0x1bc2076c3d90b76 0x43408984e3145a 0xfc419186670e56 0x16342f38707114a)))) (q (q (q (w 0xf64077810301da 0x284c23982d50b76 0x3fe154829c81db 0x254042803101da) (w 0xc430c87ea8063 0x284c333873481db 0xc604a803101da 0x3b608681130d8d)) (q (w 0x104c0c585931339 0x290c271834309fa 0x224442f83f70646 0x49c32586491186) (w 0x30c2dd83d901de 0xaa43338749053a 0x2160188085012a 0x1fd2081c3231329))) (q (q (w 0x1cfa018c031010a 0xc4218842f0cce 0x11bc45940318c32 0x224c44d408588f6) (w 0x72612481c8820f 0x22cc13884ab10d9 0xbdc12088c310be 0x1064325864905ea)) (q (w 0x8d607b81270c4a 0x272214ec0311431 0x127c43642f58552 0xc450c87f486c7) (w 0x107625c8a00881f 0x1cd221dc2fd0875 0xc6018813b8276 0x2540188a130fd5))))))) (q (q (q (q (q (q (w 0x25a2018c29d141a 0xc4207429d894e 0x60c0c281e48063 0x225c1af81e8881f) (w 0x92418844818382 0x12ae1e2889d0917 0x1c54256c8d50331 0x1af4448868b0d96)) (q (w 0x150445444b98b76 0x12144298a668a8f 0x155e45485f50a82 0x16ac13180d303fd) (w 0x9b2069c2fb053e 0x230c448814d0042 0xcbc51f85f08043 0x16ec01042fb8a7e))) (q (q (w 0x15e623a82188043 0x17e22f3c6130061 0x293a2fcc8ff05c2 0x21ec2df465d9432) (w 0xc3e50c830e8cbf 0x4ee2f38a190275 0x1a0650c88f90fe5 0x1ade25e84c31495)) (q (w 0x217c2fc834310b5 0x864324875508d2 0x1dbc07b8a650af2 0x1fcc2a985390d6e) (w 0x28643c783d90d02 0x8ec13584f08a73 0xc44186859d04ae 0x3e434c86d10972)))) (q (q (q (w 0x86435e86b901e6 0xbcc522846907ea 0x1f8c24f84a50cae 0x14e44a785cf0f1e) (w 0x30c18783d91432 0x16ec01885e70276 0xb842fa426b812a 0x45425cc75508d2)) (q (w 0x1e3c1ec826b0cf2 0x30c1878a190b9e 0x16ec01885e70276 0x3dc312426b812a) (w 0x19ac3b782c905e6 0x7bc2af89eb0376 0x14e42b084e504d6 0x4ec061830f1432))) (q (q (w 0x2542dd80310bce 0x45423482fa84d7 0x1e3c469849f0d6e 0x19e425c821889e3) (w 0x13c43b780f7094e 0x2744271855f01d6 0x1e3c2e7826b0fda 0x30c18783d91432)) (q (w 0x2542dd80310bce 0x157440540318276 0x1d5209dc4c3012b 0x62c4d1426b9432) (w 0x23241fa44b98b46 0x179e09f873089e3 0x173c30583b90cad 0x764331883e8bf3))))) (q (q (q (q (w 0x1b44176460b8436 0xbb635e86b90d16 0x234a331c4590409 0x195c18382e50a8e) (w 0x151e2aa850e860f 0xe00180410455 0xd12020c4510e61 0x290427e422b864e)) (q (w 0x6b427e468189f2 0x11428646bf866e 0x1b6603688de808b 0x28ba370c55f0a15) (w 0x26441364711866e 0x151e1a485468e2b 0x1260ff80490dc1 0x1702370c32f1241))) (q (q (w 0x2702395c2eb056a 0x1d5e4cc85530a76 0x27023d3c4850be9 0x1f1e2a989c30312) (w 0x1e2c42dc5531381 0x266429d87c690cf 0x1f1c3d087568f8f 0x7fa3abc4570e56)) (q (w 0x5fc4f5853b05fe 0x28dc3b447c79332 0x3bc42d8187030a 0x1a243288a65024e) (w 0x219c0c880c304da 0x82c2a9857c90b7 0x216e164885b0a76 0x254a433c35d0b01)))) (q (q (q (w 0x21a6495828d06ba 0x222e2a9817f1382 0x16fc395885b0e5e 0x15f242dc2eb0b82) (w 0x1caa105c53b0416 0x1e942e085bf1116 0xd122bec75710b6 0x186c2be47578076)) (q (w 0x216e2aa89e28afb 0x452446c4510569 0x16fa44ac5bb0186 0xad446d488d911a) (w 0xd841048582913b 0x138c4e58a0509f6 0x14dc30d83618b7e 0x222a2bec57d0b07))) (q (q (w 0x186c2df85c10f0e 0xd82445c61b0e56 0x15f444543618a6e 0xbfe17f89008afb) (w 0x1e5c445c51105d9 0x2306405855d1372 0x2304464c5251331 0xf64206849f1183)) (q (w 0x8aa359c6b310be 0x9644dc84f30746 0xbb427885110b3a 0xfd435c86d10322) (w 0x1d02115c3170b76 0x8ac41582eb112a 0x18bc01d89990a4a 0xfd435988c1093e)))))) (q (q (q (q (q (w 0x1d1201dc5bb07b2 0x24e452f422b85d6 0x21ec44344f385d6 0x10343ab884c8b3b) (w 0x127c279868f10be 0x17e42ae82f31016 0xe8e1d1817907b2 0x15a206c2eb14c1)) (q (w 0x15e45a81d9006a 0x8aa317c2eb0e8d 0x30c06380b70746 0x64448e88388d1f) (w 0xb2434c868b04da 0x1a3c1fa803b0d7a 0x170a01dc5bb07b2 0x85c0a945c38556))) (q (q (w 0x1214249803a82a7 0x270201dc57d08d2 0x1fb43d283418682 0xb24174826d0322) (w 0xa744f587808d1f 0x22dc3d7862f05c2 0x1de2359c8830592 0x16741708a6513d6)) (q (w 0x1a2432886b30f42 0x1a3e2ed88830d1e 0xa7417089eb0ef5 0xbac2e787410bea) (w 0xa7634787a51056 0x8618980210d21 0xa7601d857d0539 0x552347c6eb0ad5)))) (q (q (q (w 0x202c262816502c6 0x6244ab41638cd6 0x157c1708011030e 0x1e441bc83a102c6) (w 0xe8c2e785f50be2 0x30c057840907de 0xec14e80b7018e 0xa34287403b8afa)) (q (w 0x17e41a485c102c7 0x6443f687970aba 0x11a4242849309e2 0xd043f941658b76) (w 0x17c214ec2e90f5e 0x144427785250b9e 0x9cc34386d1053a 0xe8e2dd81911106))) (q (q (w 0x17d4174c2e90681 0x1e943f685cf09e3 0x164c1ec81650746 0x244402b41658b1e) (w 0x127c25584f30d26 0x15742fc880b05e6 0x30c0bc80b7018e 0x15e2888191048a)) (q (w 0x2de24284930455 0xb2429287f904dd 0x15c05b85f50be2 0x10340c885110b9e) (w 0x18bc2ce80c30b76 0x164c2c781650186 0xee2be85db0076 0x14444cc852505d9))))) (q (q (q (q (w 0x9b416482d30ec6 0x15e35e868b0322 0x20e43af82451111 0x15e35e869900ae) (w 0x2de41889290ec5 0x11a444182c9116d 0x15c05b85bb07ea 0x24a43af40b787b2)) (q (w 0xf6402b80b71056 0x5aa02bc03b0afa 0x115c01d805705d6 0x15a424f80948077) (w 0x11a42428493022a 0x1cac3c385cf09e2 0x1daa02bc5bb07b2 0x25624f84a71236))) (q (q (w 0x1d4423a81150f6e 0x15e2dd83d900ae 0x15e02b84570f81 0x15c06182eb0e61) (w 0x8a4128403b8076 0x254202bc097011e 0x18b452c40b780aa 0x596307873e818f)) (q (w 0x1cda01dc6130075 0xbec29f8399143a 0x130c4dc41798b76 0x17d2114c91b097a) (w 0x8643b18469053a 0x8a43c080f70af2 0x20c43a382b502f2 0x236c2df845708a2)))) (q (q (q (w 0x8a62dd83d90b9e 0xc4c18a814d0d21 0x173c2fa82c90042 0x13941ec80f901e6) (w 0x17d425c899c8043 0x192c16488c31122 0x1e3409384190b26 0x11a42dd83d90042)) (q (w 0x12b2010c3d9112a 0x3cc32986cb1262 0x86435e889101f2 0x11a40a6c3d907ea) (w 0x1dc43b4877d148a 0x26a415a8303060a 0x48c2dd85cf11b6 0x91401084a7093e))) (q (q (w 0x14ac1a087288043 0x45423484750bea 0x16fc228872f113a 0x16ec1ec85cf02f2) (w 0x2272115c2290042 0x127c2df8451142e 0x8a4010822b094e 0x8a6537891a8043)) (q (w 0x214c13883631351 0x11a42fa852b0592 0x192410c88c310be 0x1de453280f70c96) (w 0x5e422b82290f42 0xf6446d85cf056a 0x8432f81230b76 0x15b2010c03b0afa)))))))) (q (q (q (q (q (q (q (w 0x184c01042298446 0x150442985f88043 0x173c2fa85f30af6 0x1cbc52782e90e5e) (w 0x8ae2df845102d6 0x17c2128c5cf0aad 0x8aa137c53f0926 0x184c010803b0186)) (q (w 0x1dac25e85688043 0x214c11a89a90bf2 0x11c42fa852b0592 0x1ee43c387c508d2) (w 0xf644a786130b9e 0x8ae06187c90b76 0x5e411580951129 0x1043e080c30f6e))) (q (q (w 0x173c30985bf08ae 0xec2be83d90042 0x129c48d876c8043 0x11b4362403b893e) (w 0x49c49884cb099e 0x1a4c34b81691132 0x50433185f48083 0xbcc16489a90bf2)) (q (w 0x2562e783110626 0xad404a803b0081 0x236c2df84510e66 0x1f7c12287cf0fb6) (w 0xee01087b50afa 0xec020c4570fad 0x144095403b8042 0x1ff4058846d02f3)))) (q (q (q (w 0x132c267846b077a 0x1a5c0b4889911aa 0x1ccc04a80c10d26 0x1f6c2ed85bf08a2) (w 0x2563ef82450f9e 0x1db448d82eb1139 0xec04a849f094e 0x104010857d0f6a)) (q (w 0x1f4409c40218042 0x8201dc1750d76 0x164c50440218c26 0x16ec4b48a650c96) (w 0x2562af80da8083 0xd417b8a351135 0xc4445a81d905a2 0x91434c866f0626))) (q (q (w 0xfb2058c5110322 0xb1c055c0ab08ca 0x12c209cc2631246 0x41407e422b887a) (w 0x18e156806281fb 0x2882082c31907b9 0xc5434e42358866 0xab618b8344853b)) (q (w 0x4c2163c5b113dd 0x16d4450413185ba 0xbb62da8a5485d7 0xa1a17bc5b10ca9) (w 0x11f43ca428794ba 0xc0e18a869e85f7 0x1f1a18ac5b30a41 0x10c43c643178c26))))) (q (q (q (q (w 0xd061ef894e8633 0x92a097ca5d025d 0x10cc4ef424b886a 0xd062178340868b) (w 0x4521a2c0f70689 0x26c010414d829a 0x151c00181dc86c7 0x13141e583490ab2)) (q (w 0x271c3048189062e 0x11640a086130b9e 0x184c2e786090bea 0x89c43389528007) (w 0x62400182e5045a 0xe42a989c702fe 0xfbc3f980038c26 0x184c46d84570812))) (q (q (w 0x1fbc2db814c83bb 0x5363f183d90fda 0x22ec23487eb0e6a 0x8b615886130b9e) (w 0x1d042db863b0621 0x1fac12283d9029a 0x125c22c865705e6 0xfbc0a085f508d2)) (q (w 0xb920a6c6130b9e 0x3dc3b7878f13d6 0xc5e39a82c90832 0x184c158822d029a) (w 0x115c30985c1048a 0x26e20a6c61303ba 0x5042fa825f100a 0x173c4b382e503fe)))) (q (q (q (w 0x5720eec9c70c26 0x4c0048381063a 0x138c2e8826f001e 0x61c15f81fe845b) (w 0x116422d865713ae 0x173c0a085f5092e 0x138c440855f0c26 0x184c34183ef062e)) (q (w 0x115c27188db0562 0x157c0ee8245045a 0x173c30988810aba 0x53427284e30d06) (w 0x53601083630f6e 0x1dba0eec6971179 0xb24170804113d6 0x225413584690bea))) (q (q (w 0x173c3c783d90cf2 0x159c26840418c26 0x224434c86cb0622 0x291423483f50d7a) (w 0x202c32b855f05e6 0xc429c8041093e 0x1fac2dd85cf0c26 0x1f343c787ef0e6a)) (q (w 0x236c1ec82b30552 0x1874263830e8083 0x53413e814d0082 0x10b411787ea8083) (w 0x536218842f0e7e 0x1040a6861d1215 0x5362d3829e8083 0x8b6218842f0e7d)))))) (q (q (q (q (q (w 0xa118c0550461 0xfbc20489c50936 0x2f43a740038c26 0x5bc041425f8e5e) (w 0x17e41dd871d0612 0x9142888985137a 0xae43f687f31496 0x7c40f9820d042e)) (q (w 0x6ec234852503de 0x174445d88a90282 0x20e30985cf05ce 0x20c211825f0571) (w 0x1d32001c42f0006 0x97c4bd85010ab6 0xed416f82790b7e 0x173c29b86db1392))) (q (q (w 0x127c18340838c26 0x226411a84cb0ede 0x17e417983110d2e 0x1e3c3f98a4b048a) (w 0x22ec234826f0ba2 0x26c39a86130b9e 0x10bc01080410846 0x10400180830136)) (q (w 0x844f6842f0042 0x1eda001c613085e 0xc21780210136 0xf1403a848a8007) (w 0x1e8415c87ea80eb 0x2792041c0210006 0x9bc4af809b89c6 0x184c2e7856f0ba2)))) (q (q (q (w 0x104010808313da 0x221a010c0030c26 0x176c0018021085a 0x1cc405e87508007) (w 0xe33680028043 0x184c001865d0081 0xc13e80030cce 0x90411d867a8007)) (q (w 0x14ec10585f28083 0x18540bf855310a6 0x16ac14c40838b9e 0x6140c48a2a82ff) (w 0x16ac13180488377 0x7be0e08853052e 0x82e18687e5024d 0x1c00685fd0d5d))) (q (q (w 0x20e00180830022 0x20e04182b51389 0x15741a481630bf1 0x5042fa84851032) (w 0xb4c3ac85c10b9e 0x206c45b81638592 0xc40a87d30f7a 0x20e04186130122)) (q (w 0x964079845504e5 0x98e20a812684bf 0x65413681970101 0x230c42840818b72) (w 0x9be288868f04d7 0x24213ec66d1025 0xd40dc42bf8c26 0xb4410e862b0cc2))))) (q (q (q (q (w 0x20c44e40358596 0x17bc015849c8107 0x24427c86810426 0x58a0dcc333122e) (w 0x12f448d41638c26 0x58c20c80f70eea 0xc04d86131032 0x206c12284e30dc2)) (q (w 0xc2c181b90fce 0x6e413e416389c6 0x58c04142e589c6 0x58c21982e482c7) (w 0x1ef20b1c0830006 0x138c00181630372 0x6e43e941638106 0x20c271800302c6))) (q (q (w 0x58c0dc873a82c7 0x20e001808309c6 0x12a0b1c293099d 0x71c1a7811300b6) (w 0x133c36681268097 0x101a089c4a701ee 0xcfc47e802b8056 0xb9627189168527)) (q (w 0xbe207fc0ff1431 0x46c04141ed83da 0xc04887e68107 0x82a041c0830c26) (w 0x202105c2d31466 0x34437e408194b2 0xbe62dc896485cf 0xe0400780130635)))) (q (q (q (w 0xab2183c33f0672 0x3e40bc4037806e 0xf8c1c0831c82f3 0xd3c19a832d07ca) (w 0xdbc1b884010692 0x61418f42ad8892 0x16a41f2850d0e06 0x1004203802706b6)) (q (w 0xeec156c449055a 0xc2626584cf08d2 0x31a187c7a71031 0x129401b40c7843a) (w 0x131201bc4110826 0xc3a18bc37506f2 0x27ac09d82e10282 0x4ee30985cf0f32))) (q (q (w 0x214c058853b1035 0x205411a8a670daa 0x17d41288469090a 0x9f426382e91332) (w 0x205c2048a190f7a 0x1dd430985cf0f32 0x20c05d87590276 0xafc3f382bf0006)) (q (w 0xafc3e940838006 0x1cea058c0830006 0x2c60588003057e 0x3a03fc07f011d) (w 0x9b209dc3930766 0xffa0a0c7170ac6 0x1624138425187c6 0x230c42f841110da))))))) (q (q (q (q (q (q (w 0x9f6093864b0c92 0x9f4093859300e1 0x2ec38a812c80e3 0xc8c1fe427d85a6) (w 0xb861e5836e857f 0xc4213ec19104f9 0x9340ff4237846e 0xba6029846c849b)) (q (w 0x8e611c823f1165 0x15a205cc0530171 0x287a11fc3d3079a 0x2ec105430f879a) (w 0xd8e1f1898c8417 0xe061e583d10011 0xa9a1c9c5a912e5 0x76a150c1c10542))) (q (q (w 0xa9e1698313113e 0x20f2112c2250161 0x184c30b8841124a 0x11042df851b0a2a) (w 0xe663f780ff0f8a 0x1c121d1c43f13ed 0x1f121d9c34b08be 0x20f438282a913b2)) (q (w 0x201c37b83811082 0x20d41a584410a5e 0x44408b86a70766 0x1c121c0c7ef0732) (w 0x1fbc1c087db054a 0x180404843819046 0x23121ccc8ef051e 0x30c09343b38aaa)))) (q (q (q (w 0x187c42243b5886a 0x91415343cd9066 0x149c288856a854f 0xf7e28884f487bb) (w 0x1f520d1c1a30ad9 0x2062206c7d30006 0x1092208c8250006 0x161c2f544158b52)) (q (w 0x120c1b1443d8bd2 0x45c088831a86c7 0x804486867488ab 0x117e034871a88af) (w 0x11e435784050029 0x1f9a202c46908e6 0x21e2232c7e90006 0x28a2235c22f0246))) (q (q (w 0x9c45544858552 0x11f41ec82188917 0x1432116c123045a 0xd2c249c1850312) (w 0x12ec10244978f3a 0x7c413f449d897e 0x7f60fe8183030e 0x176c4ec81350f49)) (q (w 0x1ebc0c4818303e2 0x1b9415588ec826b 0x42c00680070022 0x3400380110dca) (w 0x7f400180de84ff 0x340c382b10506 0x37e13f879d0306 0x1eca0c3c2b30db1))))) (q (q (q (q (w 0x61c35581350c6a 0x1cbc06f86fd0376 0x37e00680070022 0x4d60c48183122d) (w 0x15240c481830a45 0x6240c181f109f6 0x103c0358252830f 0x1654376418983ce)) (q (w 0x171415286e483fb 0x1c00186af0892 0x62213fc00d0022 0x7dc0c2818303e2) (w 0x7c612289508313 0x1e2a0fbc0b1092d 0x60c16482d504ce 0x1e1c15481888507))) (q (q (w 0x1ea43c982830652 0x15840c386ad0f66 0x1b9400680070022 0x1e00680070022) (w 0x48c0fb827f092d 0x3a2003c0df000e 0x27dc3d0400d8912 0x1c3d0844d000e)) (q (w 0x37e1248312800f 0xc7425b843f0849 0x1bda0c3c007063e 0x184c29e41898882) (w 0x229c23485d883ef 0x1abc20180af07fe 0x1b9408586f1086a 0xb54186869110c2)))) (q (q (q (w 0x24a13fc42d0b6a 0x462049c76704ba 0x9fc37e8093019a 0x10b421284290982) (w 0x257c18f831d0636 0xdec0c486c7030e 0x336003837706fe 0x35c0ba813d02ad)) (q (w 0x196c534849502c2 0x1b5416482d90586 0x132c48287730232 0x10a424f84c101de) (w 0x1b1c4af8405084a 0x4f647d879681af 0x1bfc220809301ad 0xc7418d840500ea))) (q (q (w 0x1b1c0c3895f063e 0xddc1bf837b0312 0x1aba03ac0cd000e 0x111421c86f11426) (w 0x189417186ae81af 0x42c26586f108e6 0x10a4372849f01de 0x1a5c44c80d7084a)) (q (w 0x1d437e82d5061a 0xc7c18e831b019a 0x624363818712be 0x1c1bb837f06f6) (w 0x1b94220809280eb 0x24e003831f063a 0x1aac066c9d90279 0xc6c1908561128e)))))) (q (q (q (q (q (w 0x1c1bf837706f6 0x1b942ed80930dfa 0x1d417989a88127 0x28c203ac0930d8e) (w 0x107c08c85af0516 0xc7c19080750982 0x24c36385cf000e 0x110421440758246)) (q (w 0x1c18f831d00ea 0x11142e186e480eb 0x24e04986c70c26 0x1d604980750de1) (w 0x24e05a80c10c59 0x95c41f80510a39 0xbe43a181d504b2 0x158406640d78322))) (q (q (w 0xdec18d837f0642 0x3362ed800706ee 0x121a08cc9d90d59 0x3343638411088e) (w 0xdec03a831f0636 0x4f6003837f06ee 0x1ab41fa85271115 0x30c36388fb08e6)) (q (w 0x104437883d90b76 0x10b422484510d5e 0x209418d83210ac2 0xdec09e895f00ea) (w 0x4f6003837f06ee 0xfd446581fd0d71 0x1b1c47d811882af 0xc6c19085610822)))) (q (q (q (w 0xdfc1bb837b00ea 0x17b42e14119800e 0x58619082550dca 0x58415386810f2d) (w 0x1b1c248801501d2 0x46420183ff019a 0xc7c18d8321027a 0xddc1bd81cb04d2)) (q (w 0xffa00ac00706fe 0xc7c18d80cd8892 0x1ac1eb40e9800e 0x3208cc36706da) (w 0xdb408c840300da 0xc6c2b080e90892 0xddc1bd831f063a 0x543558269000e))) (q (q (w 0x257c50986f0801b 0x1b1c357844d08a2 0xdfc03a800d0822 0x3a6003837b06ee) (w 0x10c406182d50391 0x1b403586f10dfe 0x1b1c074836d009a 0x1aac00686af0822)) (q (w 0x209418e831b002a 0xddc1bd837f00ea 0xc843ee400d800e 0x14243d185c0802b) (w 0xc8437282a504ba 0x1bf4003831f063a 0x165c209400d801a 0x25fc47d406d8b1a))))) (q (q (q (q (w 0x941b540e986ce 0x13e41098397035e 0x186420e411991f6 0x26e4004800c827b) (w 0x12cc1e783c90026 0x186426e87b109be 0x16c03f4161889a 0x1a44430843c80ff)) (q (w 0x10f443f891c82eb 0x15420e4c2d9030f 0x17640ed41d58692 0x295a0fec8c310c2) (w 0x288213fc8c310c2 0x64412f4283885e 0x266c0ec428b8166 0xac623b84d0854f))) (q (q (w 0xffc4ed83330365 0xae017802a8567 0x6cc159833313cd 0xe7c4e5402b8056) (w 0x6ce3bf826c805f 0xace1db83b90855 0x17fa022c04502b9 0xf9405642c386a2)) (q (w 0xd3c02d836a815b 0xc3621a864685c7 0xa72190c5950bb9 0xfcc04e8051071e) (w 0x49c05c812d02a2 0x2f4328827511b2 0x2e62208a14813b 0x54627188731189)))) (q (q (q (w 0x8da13ac7bb030d 0xc3433a82379136 0x194c43089450402 0x1db436a86cb0d32) (w 0x1f3c24f84c1125e 0xc421bbc4730fb6 0x8dc22b437b9136 0x194c4308875061a)) (q (w 0x1b54365858d0d32 0x8d407b83d913be 0x1f6c3e784410faa 0x8de23985b3085a) (w 0xa7427584e703a5 0xfc443083150bc6 0x74e2d9889107b2 0x75c0e884e90539))) (q (q (w 0x213410281250706 0x183424f84bd0986 0x8740e985c90b1a 0x217c22b831105e6) (w 0x1b5436486990cde 0x24c46b80b507e2 0x1f3c44883d907ea 0x16cc430890d0fb6)) (q (w 0x14c44d341d388e6 0x5e40e984d1125e 0x1f3c2de84410faa 0x10b449884730fb6) (w 0x21aa0e9c8611122 0x19d4188822307ba 0x1b3c16b86990dde 0xa7449780d50daa))))))))) (q (q (q (q (q (q (q (q (w 0x24c46b83f1134e 0x224c430890d0fb6 0x16cc1ec83f5016a 0xc363e7889108e6) (w 0xc44114c2290fbd 0x1a6437789c90cea 0x218c36a86cf05ae 0xc34298838d09a2)) (q (w 0x2d446b889303a6 0xfd41f880930eda 0x1f541ec8179046e 0x10b449887db0f9e) (w 0x16cc430890d1122 0x194c22081d388e6 0x23da11bc6cb0daa 0x1bec3e6430d886a))) (q (q (w 0x25541a38008862b 0xec41ca8204868f 0x9140b1437f88b2 0x11e406c840082c7) (w 0x3721c7c3ef08d2 0x40437e40dd889e 0xe541b841018212 0x7de0fb87e08213)) (q (w 0x184c0fb82250fa9 0x62420641f78fc2 0x1f320fbc7e103ee 0x265c0eb42259432) (w 0x3044a843b189da 0x11f40e443b78326 0x13f41cd848a8393 0x4520d2c1a509f6)))) (q (q (q (w 0xf2623985b307b2 0xf3e4ad83c51361 0xb121f9c74b1385 0x110401c42c58156) (w 0x103e2548372880b 0x10463eb84d909b5 0x120c3dd88e109a1 0x1ed220ec42d08d2)) (q (w 0x7dc3e98237044a 0x1834179841d0e66 0x11a4268837f08ba 0x10442df842d0776) (w 0x8962e088e703ee 0x107621c83e10849 0x12541f788770b7d 0x131c2ed8395044a))) (q (q (w 0x7ba112c1f70822 0x28a40f4841f8412 0x1ed43c581c1087f 0x16f41b28877046e) (w 0x10cc26887cd044a 0x7dc20883bb08d2 0xd962938a48846f 0x111e208837f130d)) (q (w 0x116c28682890f45 0x26c47d820506ae 0xe542e289d109c6 0x8940fb85db0822) (w 0x1f6428883648513 0x1ed422387df0512 0x1b3c37787cd0df6 0xeec234843309a2))))) (q (q (q (q (w 0x8de11b81f70822 0x1252144c6fb0f69 0x176c1ca837d08c2 0x1f3420884c703ee) (w 0xea1abc2370e66 0x118424c403b80d2 0xe541eb84510076 0x7dc20884c70bb6)) (q (w 0x1ccc19d83570c2e 0xee11287cd046e 0xdf41d7841d0929 0x11044754069872a) (w 0x1f54034820508b6 0x176c20884c70076 0xee1bf839503ee 0x1e2c1a382e10409))) (q (q (w 0x7e00f830280d3 0x26ea112c3f107ea 0x1284112423780ca 0xf641a2422587b2) (w 0x1a343e642e188e6 0xb9a1abc3e1086e 0x27c18e42e781c6 0xd9620e89fb1226)) (q (w 0x119a144c2890f99 0x2332050c3ff0142 0x11fc1ff82e708aa 0x1f343c5843913b6) (w 0x11e43a983e108d2 0xdf60fb84b70fae 0x10e44ed836508fd 0x1e2c234837d07c2)))) (q (q (q (w 0xcd422a894c86cb 0x10a4052815486fb 0x1fa052c3e90c4e 0x2ec3ad407f87a6) (w 0x41a0aac7d50e7a 0x224a083c0f101ea 0xa72078c0f101ea 0xdfe1fb83f50716)) (q (w 0xfdc2cf859b0f09 0xe561a788368717 0x6a427d821504cd 0x1046429813887af) (w 0x71406d8233053d 0xa7c15d841081b7 0x7cc008825d09c6 0x29c1f483e50b4a))) (q (q (w 0xaec14682808467 0x216c009428d84ba 0x13f427d839b0a92 0x4e442482df04f2) (w 0xf942d281f309c6 0x9e61f580a707d2 0x28c13c828d0465 0x8cc2c585ae8467)) (q (w 0x7e400884e304ba 0xb643ac41f383e6 0x7141eb81fe83f3 0x8ce0f9801109c6) (w 0x28c14f86070b5d 0x8cc285825d013e 0x85414240a389c6 0x21f213cc1a909f6)))))) (q (q (q (q (q (w 0x28c13c81ff054a 0x440f982330a16 0xe52008c25d09c6 0xc36f40a389c6) (w 0x7ce00880a30d5e 0x60c00382c10f5d 0x138c35f81f28467 0xa3635f831c83e7)) (q (w 0x142c2848185038e 0x24da0c2c01109c6 0x152447d84fb072a 0x162c2d783ed06f2) (w 0x7cc008825d09c6 0xc6a0f9c1850aa6 0x9e427e802d072a 0x4412e84e30352))) (q (q (w 0xb062b9849a8577 0xaec0f943d789f2 0x1434023828c83e7 0x138c0f981c501b6) (w 0x13ea06dc01104ba 0x60c00387af0582 0x36e271818501b6 0x60e27e88fd0635)) (q (w 0x14240e3831d035a 0x4d400884e30a16 0x34369418581b6 0x60e0c181ad03e7) (w 0x6a413c83fb09f9 0xa7c30388530b5e 0x60c0e3850d008e 0x4d4008825d09c6)))) (q (q (q (w 0xf5a09ac18501b6 0x36c0c281350666 0xd5441b40db89c6 0xb7c2aa8548826b) (w 0xcf414284fb0012 0x138c18d802d126e 0x1d416086d2805b 0xb427e84f9035a)) (q (w 0x71415d81ff05e2 0x97428685090926 0x138c06d81350022 0x1eba008c0db0696) (w 0x245448e4007800e 0x1f240b98724805b 0x60e0d484fe81b7 0x6162ae8671001d))) (q (q (w 0x6b612e88ad0f55 0x33e06780e103e5 0x38639d80030e79 0x9e63de80030f7d) (w 0x3160e680c505f5 0x281a0e6c30709f1 0x138c18381cd13fe 0xcbc53689ca851b)) (q (w 0xa7e2718703069e 0x1262d185d70091 0x1a15dc72d07ed 0x39417341bb8376) (w 0xb7e2da851e8583 0x190a173c4491435 0x112401542f18b66 0xbee2c383208057))))) (q (q (q (q (w 0x752062c2db0189 0x10bc1e441d586ea 0x9fe2da827e860f 0x2da0d6ca5d0359) (w 0x90c11840b78486 0x97e059825e8463 0xaea0fec5b103f9 0x2f411642bb8b76)) (q (w 0xc6e02983b6845b 0x1f820abc5b302ad 0x7a190c7490186 0x7e1f883f51206) (w 0x5ae0b5817114a5 0x11b412d851906e5 0x1c1207cc0f901e6 0xcdc27e425b855e))) (q (q (w 0x23ec1a983b2867b 0xe7c1f1831f001e 0x138c2038403015a 0x1ee03d807e801f) (w 0x1d9203fc0d11405 0x186404840ad817a 0x62c44889a281a3 0xd4e09689510c96)) (q (w 0x2bc19082a50359 0xdd630c863686ab 0xfb21d9c43114c9 0x279c47d800506f2) (w 0x181414c43b78b52 0x24c4079829c8793 0x5a41fb83b502f2 0xf6434886931122)))) (q (q (q (w 0x21a1ebc5bb085e 0x11b41bf87fd1122 0xed40bc893101e6 0x16ec1a0842f07b2) (w 0x272c2a188fa810f 0x192c44883f70646 0xb2409c81ff010e 0x45423883d7123a)) (q (w 0x10bc1ec83ef0812 0x21e2dd84e309ca 0x235407d84c90ad9 0x1bbc36a818d07ea) (w 0x193c32988c31122 0x3ee2dd82450c96 0xdcc44886cb11a9 0x24c4079846d06fe))) (q (q (w 0x129407d83b502f2 0x1d242dd8341010e 0xc1424687e10642 0x203442087f50022) (w 0x1f2c21783d90f66 0x21142af854d09ca 0x283441989d10aa6 0x150c19789ca81f7)) (q (w 0x1ecc2c585d5149a 0x157c07d818d8136 0x3ee506883313a2 0xed4043865103b9) (w 0x1fd400887e10642 0x21043a480f7048a 0x154c42287b3101a 0x129c4e8855f031a))))))) (q (q (q (q (q (q (w 0x1e0c4728a0d1066 0x214a043c7cb01f6 0x1fd40c6c55310d2 0x272401c855307e6) (w 0x20ec28888451316 0x283441987b3010e 0x25b435e40878f96 0x12343a441dd88da)) (q (w 0x1fd424d81f686ff 0xbe441d43d78c2e 0xd0c32588c30b42 0xc6413181270b26) (w 0xc665068833085e 0xfce30b855307e5 0x3dc1fdc783060a 0x20cc3a483210632))) (q (q (w 0xf5c13487f5141a 0xc663fa848d0f96 0x20cc18c84a707f5 0x1b1a18cc7f5141a) (w 0xb8c3b2862104ee 0x10641dd84750592 0x9141ec8113022a 0x1c9c008883b0b6e)) (q (w 0x1d243e580f7079e 0x7dc15285c508a2 0x20cc253842f0fea 0x45618c8845141a) (w 0x2bc1aa85050361 0x192a0d8c25d054a 0x6c41d981150206 0x10bc1ec840902be)))) (q (q (q (w 0x11443a48a0d1066 0x20ec2db82a50b8a 0x40e0fb87f50022 0xb2416e80ad0831) (w 0x223c07780ed0c42 0x1ecc08187830dae 0xc644228245085e 0x11443a487cb04ba)) (q (w 0x1fd40fb82a50b8a 0xda2056ca0d1066 0x18b404040ed91aa 0x98c345883b01e6) (w 0xeac2a786d501f6 0x44c0b184cf0f06 0x203442084a5077a 0xc644228087085e))) (q (q (w 0x2b40618a0d1066 0x2063e5805300a2 0xc0c1b9828b0c61 0x11c41c6880081f7) (w 0x30c1a0842f01f6 0x3b41da40fb8b76 0x1af444886530d96 0x14c04080fb07ee)) (q (w 0xf64406884100a2 0x21141228087085e 0xc6406183410f96 0x2b42dd8a0d1066) (w 0x20ec27183528103 0x30c04081f10322 0x2834419842f07b2 0xc644228245010e))))) (q (q (q (q (w 0xdfc3e580ad0b76 0x199c3a440818fea 0x19fc28940878102 0x210410c8471134e) (w 0x72c21783d9101a 0x16ec04380c30102 0x1b1a056ca0d1066 0x3b60bf8265034a)) (q (w 0x6fc05680ef0532 0xaa42538783060a 0x20441d88330fea 0x6fc07640ad941a) (w 0x3dc3c18305111e 0x27e413140ed81de 0x1fd415480ad01da 0x2045068833085e))) (q (q (w 0xc441d80870186 0x2834419842f1082 0x129c36140ad8102 0x267412a886d14a2) (w 0x224442f83f709d2 0xed432586491186 0x1fd415480ff01de 0xf6442080ad0062)) (q (w 0x2045068833085e 0xc604380c30b76 0xc404082f50fe9 0xabc4c781e88063) (w 0x21e040803103ee 0x4c4067819b0421 0x10ec51440ad850e 0xabc04387f50542)))) (q (q (q (w 0x21e018808103ee 0x1fd41508603119d 0x17042e2808706be 0x20401881f7055e) (w 0x2061a584428063 0x103a043ca0d1065 0x226426583c30a6a 0x27cc07a8a750d2e)) (q (w 0x11cc21a823101ce 0x3bc4a687d281cf 0x14401e817881db 0xf60608a7508da) (w 0xf41fa81dd0495 0x235c188821d0442 0x10cc1b9867d1166 0x128425283d90b66))) (q (q (w 0x1f342e48788807b 0xe243ef85e30c2e 0xc3446a876d093e 0x1b2c3858235125e) (w 0x16cc219889111b2 0xc4401c822881eb 0x74c04988c711ae 0x1a6432986ef02f2)) (q (w 0x1b2c36782d7059a 0xe1418688630daa 0x3d41fa83f1071a 0xf6421987cf0fb6) (w 0x1f5420680310b66 0xf7418040f58fa6 0x1b3c377832b03a6 0xc4426582230d96)))))) (q (q (q (q (q (w 0x1a8446388d7134e 0x5e453a80931126 0x1f6c34c86530402 0x2d41f880f50f9e) (w 0xf6421983f50182 0x1f4c01885b3121a 0x892049c7d5081a 0xc44459822307ba)) (q (w 0x261c34b87df0402 0x224c46b81790ca2 0x129425089a70cfa 0x1b5437a892f093e) (w 0x1f3c3ed890d0126 0xfd406080b501ea 0x10cc20680310b66 0x24e3e987d507b2))) (q (q (w 0x22640bc8199125d 0x24c386870b0ca6 0x1f6c1fa80b50182 0x16cc1ec84330f9e) (w 0x1f4c3ea840d0062 0x29d4093409381ea 0x1294250840b06e6 0x5e4497890d007a)) (q (w 0x194c365870b0402 0x1af444888d90d32 0xc42d980f50126 0x1f3c3ed87d3081a) (w 0x4b2049c7d50866 0xc4a060c12705d2 0x8f416b853302ea 0xdcc3fe82b081eb)))) (q (q (q (w 0x3ee0fa84a50942 0xe842a541038866 0x3443e94115842e 0x16a40c289c282bf) (w 0x3641c788af0b5a 0x13b20b1c44908f2 0x153419183dd10ae 0x16a4270850f019a)) (q (w 0x58c15a8395038e 0x21bc03f86fd069e 0x14440e5844913c2 0x11a43e985270b62) (w 0x9140fb84790ea6 0x58c06887d682c7 0x21c40f940d18fa6 0x58e025808b0582))) (q (q (w 0x21bc0b1801d0569 0x1ec160401d8fa6 0x16a44f28205115e 0x1f4c00e836302de) (w 0xcb417182c0803b 0xd3c087407b915e 0x13419183b0821f 0xdbc1b384e1036a)) (q (w 0x15741a489e50a1e 0xb041568483040a 0x21dc38d807b021e 0x16c428883bb078a) (w 0x1ee3e981f70a4e 0x127c25388ef0fa9 0x3644574163899a 0x157421982050e66))))) (q (q (q (q (w 0x127c47786110faa 0x27cc4de82f3099a 0x1db41b1801d0e36 0x15840e5844902c6) (w 0x1bd434c814b0fa6 0x9142b886f31132 0x9d403d87130b92 0x1444068815f0fae)) (q (w 0x9140fb85270b62 0x11a42b08160803b 0x3460db89a480f7 0x25f40428a7501e2) (w 0x1c6c1df805506e6 0xfdc03d817702d6 0xb3416b81930fae 0xb1c4d986330b36))) (q (q (w 0x1f3c3ed84ed0d4a 0x224439982450b62 0x21841c3852705e2 0x1ee288885503ee) (w 0x2694377821f07b9 0x15432380f10c9e 0x131c0b883c70eda 0x9140fb85110f9e)) (q (w 0x11cc0494085803a 0x53430640d987de 0x1f3430c849f05e6 0x4dc42c82310a0a) (w 0x1db438d80f700de 0x1ccc0e5817102ee 0x1be02683430faa 0x8c416682d703f5)))) (q (q (q (w 0xdcc236802d134a 0x582016c245077e 0x1c6c03086fd05de 0xd3c026806f005a) (w 0x11340ea836706e2 0x274c3ea80d90fae 0x1f6c03d8323064e 0xfbc2b084e50f9e)) (q (w 0x149c17887330776 0x21540fb8861070e 0xe8c3eb402d8a22 0x1ccc1f783f9086a) (w 0x1ac4042816080c3 0x1f5c33e863d0dce 0x11cc237847b1086 0x15843e787db08d2))) (q (q (w 0xea428886690406 0x1d4c01686eb07ba 0x18429387330392 0x1be12281f7003a) (w 0x11041a5849f0829 0x1f5c049892f1386 0xf742a6806f141a 0x1d4c01686cb0dd6)) (q (w 0x149c39980610392 0x741f7824503ee 0x1b438582f6805b 0x26cc1f886c111b2) (w 0xc8c077842f07b2 0xdc406487d50686 0x117c087808106de 0x11cc1e282750e36)))))))) (q (q (q (q (q (q (w 0xb406e84510fae 0x16c4288878b0776 0xb600e81f70a4e 0x174032801503ad) (w 0xd2c065836d009a 0xc8c4c2842f0faa 0x11cc389843d05f6 0x16c406e84510fae)) (q (w 0x218442a86f50cde 0x144412285710dd6 0xdea00ac1f70a4e 0xad41ba876d0c8e) (w 0x17240c786190b8e 0x1f3c3ed87130d2a 0x1a6437585b10396 0xc343eb86f50ca6))) (q (q (w 0x15c437988990e66 0x7dc2938511048a 0x1b6323889a80bb 0xb5c036813d0ed9) (w 0x1f3c3ed83110626 0x113402e8469048a 0x7243a9830d0fae 0x226400a873300c2)) (q (w 0x1bd437986990ca6 0x91400e802d0ae2 0x560fb85270a22 0x7623983650fa5) (w 0x3a2016c24f0499 0x250a02ec4250b52 0x740fb406180ce 0x1f7a00eca0d0fae)))) (q (q (q (w 0x8c37e4067802a 0x10d43e983e106ae 0x28343eb814f0e66 0x16cc1bb406f8c52) (w 0x1ee50687d703ee 0x3b41f0864d13e1 0x1ed4399807b0fa6 0x132c36a8653062a)) (q (w 0x1f5c3e6849d00de 0x7600e849f141a 0x10a42d683c90b85 0x1f3400e810b0556) (w 0x1234508401d8696 0xf444a1406f862a 0x8dc1a683470dfa 0x109c2158a2507d2))) (q (q (w 0x1944f4407b8f16 0x543ef807b0202 0xc543da806f0fb2 0x282c0344081803a) (w 0x40403280810662 0x1f6400a87df00f6 0x7418a87b500de 0x1f64034806680cb)) (q (w 0x115419b80270662 0x10ac2e283e7056a 0x1ed43c5834b084a 0x9e032801d062a) (w 0x543ec834b00b9 0x1ed40fb85db0fbe 0xe40138315003a 0xf4c1288204803b))))) (q (q (q (q (w 0xdb438d803b075e 0x1f4c026805506e2 0x1f5c0fb801d01b2 0xac3b04027941a) (w 0x9448b402b819a 0x69a032c5a913ce 0x4b43a986510d2e 0x19420180af0582)) (q (w 0xec17383710086 0x5412287d90056 0x1f4c0e587d50866 0x1f5c0fb801d01b2) (w 0x1f4a013c027141a 0x36400a80271162 0x7450687d703ee 0xcec01c82890fbe))) (q (q (w 0x1eb451040158b8a 0x2a42d7401d894e 0x3fc3e640278156 0x21dc06c87b501de) (w 0x5422084510e66 0xae50687d703ee 0x6fc086819d0df9 0xc140e080ff03de)) (q (w 0x3643da878b0552 0x743b684510e66 0x21dc239842d0056 0x7dc00a84410faa) (w 0xae3e68a0d0fae 0x16ac50c8603052d 0xaa40e08897119e 0x1ed401583430f9a)))) (q (q (q (w 0x114443b873301b2 0x28343eb80150882 0x834311401583ee 0x7bc0cf81e51452) (w 0x248a015c1c11486 0x73201dc1ff0b16 0x284c00a40438a86 0x20a4018881c80cb)) (q (w 0x1a6071887080cf 0x1d22037c55302a1 0xafc203407b8162 0x2892040c4690bc2) (w 0x4440f940858976 0x245c3f34093822e 0x1fd44fb87eb1426 0xeb4271819f01d6))) (q (q (w 0x2a62e282af002a 0x281c27d83390a91 0xe5c1b840ab89c6 0x32e27b85490193) (w 0x784065833309f1 0x1fd450987e70156 0x138c4fb86f70fd6 0x17141578015075a)) (q (w 0x2a62df86170152 0xad2055c1af0155 0x32e05485c50246 0xb545028525030d) (w 0x8540a940cd802a 0x1dba06cc84f09f6 0x3640b680d5094e 0xf6c3aa80af019a)))))) (q (q (q (q (w 0x9c239842f018a 0x5416a87e90fce 0x1edc3f982450fea 0x10e0218a4a804f) (w 0x10c1bc833311f5 0xe7c149404389c6 0x10c50280ab0a92 0x16fc04d85fb004e)) (q (w 0x1cd427189c30152 0x16fc30b87eb0196 0x1a5a021c5bf0c32 0x1a6c3aa891d013a) (w 0x7a04ec7f50b66 0x1294296889110c2 0x3540c386910942 0xf642d98245123a))) (q (q (w 0x2d414e401f88e6 0xfc40bc893111aa 0x22440b4889911d2 0x16cc34886930d2e) (w 0x2ae239843107b2 0x56c0ff81470019 0x5ec0d4839f053e 0xc8c4e58a0711f6)) (q (w 0x16cc47483f1015e 0x138c35f847307b2 0x29d406040b585ba 0x1b2c0bc80cb8206) (w 0x2d435e88910ca6 0x270c239855f013a 0x1f9c21889f70fd6 0x1e3c3f184e309ca)))) (w 0x1fd405487b70fde 0x10c134833b0fd2 0x5ac7f30b8a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25994340227052891329839108),(1,16979255381),(3,1966243),(4,119860593524869),(5,963870386419859607),(6,80273342496881),(7,41875489365342743288519534220527435908),(8,15369429173),(9,119860593524883),(10,1474612),(12,8412530502476195242009),(13,13356032097),(14,29319845722928920706408470),(15,2535581005132061854016164302651433),(16,6198808653876867432469),(17,7969952822025636069509),(19,2810234217263264559257259407182929314524110945),(20,98967322140813),(21,1031425482019905698),(22,1085469776657268881),(23,125908914118852),(24,138546787311701),(26,3910993503941611020297),(27,56826890384325351663245848865652416516),(28,1974488),(29,8338874177855457427618),(30,1961687838096656979267397115591717041394842759978065141785),(32,1842034377115516977),(33,9298190456225900445876),(34,1017922379652071575),(36,138000253395106),(37,100615985438855),(43,594274089346039146732810502280),(44,19948751844240868136501252),(46,623994323798617239937577697476),(48,972891882480017541),(49,815244452427931781),(50,810716658913681433),(51,138552828133500),(52,972894631594532997),(54,46525130005793181651845893468849430553),(55,1974501),(56,232759326963686727464719138836),(58,968354193227153521),(61,810731504132612120),(62,14564114528),(63,990910679572783251),(64,484597983971822278312617357274787212599337),(65,9334863232798682423321),(66,120411020517526),(67,16912449632),(68,1126024165952250003),(69,959367336615452819),(70,67102393548584484380786833),(72,2097365),(73,1080982120351064196),(74,15369429167),(77,1876175),(78,41874373652044162701693034133121736729),(80,340319257460493890709275695937201821098118),(81,15369429127),(82,544758907212818263323842863244),(84,125908578386089),(85,6510963001937851740980806854975513),(86,594266836123189878831241748637),(88,139100301754455),(90,76171182104320094877941942),(91,31435318121604709032820753),(92,16980517079),(96,1012719580189832895336810749972),(98,562998337637621789),(99,2150098845115095135554319323021316),(100,1067471872701530248),(101,32156158295767619443806179942985043738313252610054),(103,1080963426908545158),(104,2109588490735531964998705267933191),(105,72844532914822791717707926),(107,3434717673673645988339221014867557638708862996),(109,11806997163453323280444),(111,175929444237329),(112,1139528367697231896),(115,20771337609743357321466971374536040465),(116,76171182104325592570183876),(122,563005484932898857),(124,309054070091584460504585617108491808591036628978556932),(125,8276094665860639745236720297893954),(126,87421443301508),(129,8276094665860639745236720230613017),(130,32039670540121858879045636),(131,262463237929012188375112933380),(132,995414278663602312),(135,118761215631495),(137,29319698144468880494632980),(138,138554371768461),(140,5111761500558419922445986312814757),(141,16980041897),(142,101167352135855),(144,104465887043719),(151,57732997103667068974366868),(152,6678505075586893078685),(153,122057536118943),(154,124259243843719),(155,1630375),(156,619038331847659695132846284983),(157,1076480171736342663),(159,1507481),(160,567642167764628043597491691458048284762148),(162,563013732679778349),(164,10330573020586223763473),(167,14429905049),(170,7896017197252722999317),(171,20771378191898561837429411250211946516),(174,1017922379652071558),(178,15033171992),(180,3449113),(185,175925887311889),(188,10330573045876064985095),(190,125359158239381),(192,14430085256),(193,8449626711987857039533),(196,2072791),(198,77380144763365930101563554),(202,1387164214124453908),(209,11843318662559812943920),(214,828762948898046100),(215,810742502202318980),(217,762636354053312221766629105700),(220,9335083949870810562728),(221,163),(228,4612194984564613259293),(237,11363649245956354228265),(241,131404458811561),(245,594266836196994838183473782807),(246,3910993502291873857566),(248,279805884196617546836234895368),(249,131951194325124),(252,954848891298807869),(254,126035128835757662777286697),(255,102266259734690),(259,128452353101016640017170444),(261,53175367506856296111544679803276992537),(268,287229897655069168270477279252),(269,89471357805394803795492870),(271,201218077605927),(277,15101288663),(278,554634920811749805315904970774),(279,14497013913),(281,16980418723),(284,2292174755704676234238832587186217),(287,981899629007347752),(291,279807093712985176152765308945),(293,37782510914158511343714324),(296,990912329042010308),(301,14429888681),(303,35062095787623526003056659),(307,103366375415972),(309,126034501659974902867107860),(310,1387141674136010772),(311,279807698323486957053413761044),(315,846777897163399315),(316,1139528367697362984),(318,30528623810939681727782920),(319,15385147558008749203492),(321,12986944727638753320991),(323,6789217066326523355284),(326,567042432309113992829350510724),(327,130856313856183),(328,4612194980714644938793),(329,8449626720235536687237),(330,9482761486901452382377),(333,6715430076285440786460),(335,15369609351),(337,100617461948569),(339,257518126310462717474587721736),(345,1076479072627450006),(348,9335079422629535613090),(349,217903139613466045104141926420),(353,1013428677844287695),(354,1017931177758515355),(366,851279847053607069),(367,1711436585125765173),(368,37783285731455555479003161),(370,15369674916),(373,1711436586065690677),(374,1711436585126035509),(378,16174735529),(379,14020088513050473963612),(380,11363649242107862130708),(383,105014904504479),(385,32040223973969267557703684),(387,4612122919274128515092),(388,12987467175982525038680),(389,2287666510257906286612),(391,118761148522632),(395,1008928926440464542),(396,9298244473027109249109),(397,257522056795314155897917480965),(398,896305396087570564),(399,950348591616016516),(404,309519165886913842518499491881),(413,12415565848),(414,125909249327237),(416,4280081524298089144340),(418,35666890761360860283920409),(432,9445872508951535714472),(433,120410818732189),(441,15053020595190753755202),(446,968391031094960290),(448,876630),(453,56494542837895004987495144836902977556),(456,107598678058756989990314020),(457,14161354887),(458,15168102535),(460,14430150839),(466,13577312604388730724423),(467,77380476912862689488027807),(470,12416524312),(473,10330568541176254898196),(475,5111761500557977263646859477811368),(486,1157563651021733984),(494,111225787599531549271654441),(495,881448370989410184922258546724),(502,981902380739747986),(505,16174792801),(510,107598382910851808959569961),(514,1974487),(524,3246897199340480282644),(527,6789226075175045603490),(529,819740904289640469),(542,1711436585126035516),(543,6789226070776797741192),(561,118761014304901),(562,139102583947446),(565,12282175572),(566,15089828501747556081668),(576,8338905703603208847529),(578,100616656683144),(582,1499289),(589,17181368501),(593,1085486270740832391),(599,64382089111547529435299997),(651,911234489795985227493329715241),(663,118761216065669),(670,17181630677),(674,819741999438700567),(690,2353026940507877404979661744947236),(692,981897982156013608),(706,1130504673687732372),(709,138000387637410),(755,101166344372248),(766,16980517077),(773,6003873049170144345216839091027974),(784,103366375415941),(786,3246906213136804790292),(788,972895730301067411),(790,1823994134176776196),(792,1842008532686258180),(796,1843384),(799,29319919527920164951080982),(800,3246906206539735023636),(803,983009019246974761539977076761),(808,3514649),(809,3547417),(812,14295572633),(822,2072801),(823,3547433),(825,14499618272979467206722),(827,15973785815),(829,1842030525603495980),(834,304562569583731467790135738438),(837,3547445),(842,126035128867289459990429732),(844,3547457),(845,138550680191037),(849,10330573045875393896456),(852,2810177),(858,3449189),(859,122609238196383),(863,125909249466501),(875,828762948696924319),(880,139103590695117),(887,3481969),(891,2072792),(892,1008886589873487968),(893,14497013929),(898,1761464),(903,84628054391816724358004743),(904,15369314437),(911,138548934582325),(924,139104395649193),(930,981897982155882520),(973,6936791021115223023769),(975,13288988838),(977,1157556511042060466),(982,13023824702788266934294),(1016,1711436585663037499),(1022,123314603042287727034376258),(1027,120411020517574),(1031,3023129),(1047,3910993502291739598854),(1055,14610330271413866733609),(1059,118760410251345),(1061,6936804533563372576901),(1062,103367511432038939215175702),(1065,105015642783906),(1066,3416421),(1067,3023205),(1070,118761685926095),(1071,3383639),(1072,3416445),(1073,309520072655047512639406735420),(1074,309521886338974382107604516952),(1079,1745080),(1088,1949922),(1090,1751936540138848260),(1091,123159798841440),(1094,1153023221647704232),(1095,828762948696793238),(1096,3416405),(1097,1787965337157812228),(1099,124258102993065),(1100,3514721),(1101,1783483730783207455),(1103,2629941),(1105,118761685926038),(1106,3449173),(1110,828761849185280148),(1111,972894631258988692),(1113,262470492037476332793191841836),(1114,10920981453922841731110),(1115,4169419057209629024276),(1116,7674638256169058181253),(1119,124259243835560),(1121,3416373),(1124,16980082797),(1127,130855172759721),(1128,7010587001310781128854),(1131,1819512527466668073),(1132,3514709),(1134,17181352105),(1140,841837009926003066741935742996),(1143,14899929301),(1144,37783433305389451108917273),(1146,141301674320038),(1149,9298240002969432588484),(1155,107602773289988398068310052),(1156,130857253134505),(1159,12544348973408136634435),(1164,76171182104325592368906373),(1166,175929444237353),(1171,13134604256868827963428),(1173,1153054011731607725),(1175,12987070831177568526361),(1178,8412679160296561352741),(1179,108312969494662),(1181,77380550699847784177729740),(1182,4612235521360849780796),(1183,563017030878797872),(1184,14564114516),(1189,3121493),(1192,257518126310462717474587705352),(1196,4612100397977322299417),(1198,1261090914697420820),(1199,1008926177124515936),(1200,999917878961954963),(1205,100617461989524),(1207,445709193639261111366344572953),(1210,37783322674486047780020244),(1211,124523971592764575579807764),(1212,1974485),(1214,14610298737421724516418),(1218,279807093712985204193801928752),(1219,16175054945),(1225,1391660665046990856),(1228,16980476092),(1230,11363577184513824161817),(1232,1139536614974136484),(1237,3481897),(1244,1080983771162443888),(1247,2535588436701712348950125752057873),(1249,15973761121),(1251,1974498),(1252,1974456),(1253,15839568068),(1254,125907370434695),(1255,828762948696793223),(1257,14430109892),(1259,137454323122354),(1260,563012082606710825),(1261,990910679573217413),(1264,990910679572783237),(1266,1851599),(1268,118761685811336),(1275,1843416),(1278,124258102878343),(1283,15369535652),(1286,225),(1288,125908511277224),(1289,563003285439946777),(1290,16980517080),(1292,17181368489),(1295,118761216139400),(1308,8264965591174996852832),(1310,175930249560117),(1315,8855432568010047725680),(1316,13577312604388730732585),(1317,119860593524918),(1318,1135026966690889852),(1320,855785096552530089),(1330,10330573045875393896468),(1338,15089819494548301324294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1465863 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1afc13d800f1395 0x171427182e50666 0x185c021878f016a 0x1bdc0548a110b7e) (w 0x11242208464801f 0x3a054c00f0087 0x1941d640b580fa 0x1fd42e088dd00cb)) (q (w 0x4fa066c0b50152 0x1f9c00780cd0b7a 0x366509873481ab 0x35406c40dd88a2) (w 0xa5400a80b50fea 0x3c05487e7019a 0x3560d18312819b 0x33600784490199))) (q (q (w 0x38e00785bd111a 0x3a075c449001d 0x9c06c40ed8882 0x17ec07680eb0fce) (w 0x1fd403780e30b82 0x138c05a89c30152 0x1f9a013c015019a 0x1b2c06540d988e6)) (q (w 0x1af444880330ca6 0xc8c1ac83f102ba 0xf642d9842d0fc6 0x5741a1803c8197) (w 0x14941c1829f10ca 0xb3406589cb11f6 0x1fcc00f81450156 0x1fbc3f184e309ca)))) (q (q (q (w 0x3b43f487b7085a 0x2a43fa87e70b66 0x3c2288735019a 0x112427189c7016a) (w 0x60c098401f801e 0x274065876f11f6 0x13942288735068a 0x1edc21687ef0f1e)) (q (w 0x157c2cb858d019a 0x1fa400f806f0fe6 0x138c4e1802701da 0x2a43fa800f016a) (w 0x7e00784490fce 0x3c00f84731281 0x3e05a80a90fea 0xaa450c85770901))) (q (q (w 0x5bc3bb401f89c6 0x22440840278eb6 0xcfc017403d92c2 0xbe27182931232) (w 0x20441a5833700b9 0xf405181f3005e 0x138c4e185fb0c02 0x54509806f0b7e)) (q (w 0x84c01d403d8022 0xcdc19e83b71396 0x1bec00384e3005e 0x1024008806f012a) (w 0x2fc318405d807a 0x3ec0f980c10132 0x5a444c839502f2 0x206c48e86930d2e))))) (q (q (q (q (w 0x138c3fb88170f7a 0x4400a8a1305aa 0xe540f940998866 0xf402e80990112) (w 0x138c4e185fb0df6 0x7ca01ec06f0b7e 0xbe2718089005e 0x1761a5833701d1)) (q (w 0xbc033896100ea 0x180401e88450146 0x16fc27189c30bf6 0x138c02e403d80de) (w 0xedc0d5803a80bb 0x138c19b833d00ba 0x25437d80070022 0xedc197874480bb))) (q (q (w 0x9944b087a307d6 0x44017805d03e6 0x138c4e185fb0c02 0xf403785bf0136) (w 0x138c1ca86fb045e 0x26c1468012807b 0x4427180890baa 0x17541f589d680bb)) (q (w 0x6bc05388d08113 0x281c2a188530076 0x224009832f1396 0x44271809b012a) (w 0xe54009c1f304ca 0x226037800709c6 0x105c14c85bd0c19 0x162c42985ad0836)))) (q (q (q (w 0x26627180950076 0x1d1c4228a131035 0x6ac04a803a8137 0x110419b833d076e) (w 0xf404484490e22 0x44271806f000e 0x1be22089e8807b 0x15b2044c6f70079)) (q (w 0x9141e28149101e 0xc440368776813b 0x1d6c34c865302de 0x15b416982d10dea) (w 0x1c8412287fb01aa 0x1b60618435013a 0x1a2c1058647004d 0x16ec3fd86990ca6))) (q (q (w 0x26740288992804f 0x1af41fb859f020a 0xef4181897d004e 0x114c02b806d0782) (w 0xd24283835d0012 0x1c842dd87fb002e 0x20440618435013a 0xb2409c40098a9a)) (q (w 0x7fc06a85d305fa 0x14341b581c50776 0x38412280890012 0x94292806f04f2) (w 0x272c0c580290356 0x15342728337067a 0x1b8405882331386 0x4400a84e3007a)))))) (q (q (q (q (q (w 0xe5401e82330026 0x2601e811b09c6 0x26842a0820f1331 0x8cc27186f70132) (w 0x2c41c08009104e 0x1234007803d0022 0x1bec0dc4009801e 0x138c00880090892)) (q (w 0xd82004c00f007a 0xf4004861b0e72 0x275a004c00f0022 0x4d449b826507d2) (w 0x7c37d401389c6 0x2442fd802e802f 0x7e27183950892 0x84c0d7802500dd))) (q (q (w 0x9e00889cb140e 0xa601383370125 0x138c27d85fb0025 0x2144af40138b7e) (w 0xacc009839b13ee 0x9c01486770882 0xbaa009c00f0012 0x13ec13885250b32)) (q (w 0x23640c5868b0e16 0xf641fb82bb0d7a 0xb542da84310186 0x9c00f8812804f) (w 0x1864419873f103e 0x5411784e30dee 0x23ea00fc5bf0022 0x6bc01284e30192)))) (q (q (q (w 0x281c00889cb0426 0x2c430e881e804b 0xc8c00f88808053 0x8bc2df8029004a) (w 0x7ca00fc01109c6 0x204c19c891900ba 0x542718323004e 0x281a012c0870022)) (q (w 0x138c4e680250232 0x11241f640258022 0x6bc1bc803b000a 0x272c50388fb0426) (w 0x254003801109c6 0x7c39f802506b2 0x24009801f089a 0x113440f4005801e))) (q (q (w 0x4c00f8005004b 0x7c2288009001e 0x1600780090026 0x113c2358003103d) (w 0x9c0588024804f 0x44009801f000a 0x138c4e3800f0012 0x5c003802a800b)) (q (w 0x3c00282a91212 0xd7c20f8484800b 0xaa400388970902 0x16ac0f18a508013) (w 0x2615486fb0012 0x24467835f087d 0x70415480070df6 0x7432c80d88013))))) (q (q (q (q (w 0x2e3f4876f0016 0x24ba007c06301f9 0x18443f3849f0f5a 0xbfc2d7850310de) (w 0x29c04f88ad0092 0x3c39a811f04c2 0x11c21087e90016 0x6c1a182af085a)) (q (w 0x94c162808c8017 0x1844099850303fe 0x12417f863f093e 0xd7c0f481e70412) (w 0x10b400387e708e6 0x21bc3f587e90686 0x1fd4005801b055e 0x96c00480070fd6))) (q (q (w 0x3e43787e68017 0x2c3b7801d08e6 0x96c3f482af085a 0x243f587f50686) (w 0x460de879e8017 0x2b44ba83450edd 0x2bc39a83d908e6 0x12bc143879b0fce)) (q (w 0x1fac216800705ba 0x16ac4fe40138fd2 0xa1c009884b0536 0x44003814b05ba) (w 0x1cd405e88e88023 0x21bc22888a50fce 0x1d5423c843d0e0e 0x10b420480110d36)))) (q (q (q (w 0x143f685b10a4e 0xabc3f987eb0fea 0x96c3f440118012 0x2c008c0090022) (w 0x250406e80148017 0x192c43087f0802f 0x1fd40058016803b 0x2192005c0090fd6)) (q (w 0x252c47440178d0a 0x4c34d8423087a 0x98400b849f0266 0xd7c0f381a1063a) (w 0x441a1801b069e 0xf642a28015055e 0x1fa439a84731426 0x112422084510fce))) (q (q (w 0x16c4293842d000e 0x1fac3fa80050fda 0x10c004800b0fe6 0x131c03e400b8012) (w 0x192005c0090016 0x2c3fa85c5055e 0x2c37b80090fd6 0xdbc035871c8023)) (q (w 0x1bda009c3bb078a 0x60452540178016 0xf8442e81df100e 0x16fc2e288f50696) (w 0xd8c089876e8037 0xdb4200813b015e 0x17c1c9850f06de 0x278403f800d0386))))))) (q (q (q (q (q (q (w 0x218c23484790eaa 0x1c2009c4330026 0x7e24f86b70a8a 0x11a40be884710c5) (w 0x16e4057801f0142 0x17541bc84330fda 0x9b40cb846c803f 0x2ec329868b024e)) (q (w 0x218c3aa870d0ffa 0x1004234848305da 0x1fbc3f18453003e 0xb543f685270b72) (w 0x4241ff401f8866 0x7e00f8a4b065a 0xffc38e8469137d 0x16e400f835b00d6))) (q (q (w 0x10cc16a87ed0a4e 0x1c7412480d4803f 0x184231854d0776 0xf8c18f89c31496) (w 0xd2400f85a907ca 0x6c3f48013069e 0x5c3fa852705aa 0x1cd415780150b72)) (q (w 0x443f386590b8a 0x143f680070fd6 0x26004800b0fe6 0x26004800b13ed) (w 0x1a5413580af0101 0x32005c19110aa 0x572006c9e100fe 0x1c1c1a486b5120e)))) (q (q (q (w 0x123c24182f71496 0x1edc288800d08d2 0x143f685b10a4e 0x2cc17c40118892) (w 0x1b74449868b04b2 0xc8c2b883fd107e 0x182c1b683bb00a6 0xcc1a7805b021e)) (q (w 0x1d5433486eb0022 0xb6c167800b0e3a 0x1f8c0c88291048e 0x149c3db85110fde) (w 0x2e22480050fda 0xc8c524885707bd 0x16c087836d0776 0xd3c28882470e3a))) (q (q (w 0x10042418a4a8027 0x22bc2d585ad13ca 0x62c0098010802f 0x1a6c0728017050a) (w 0x2c00a83290592 0x243db87ef0fc6 0x16c43f985270bb6 0x2e22480050fda)) (q (w 0x1a5410f86eb07b9 0x19cc0c586e30aca 0x5c1e083bd050a 0x1a6c2ef80e5130a) (w 0x6419484330592 0x16542e582b5048a 0x14443f787e30016 0x176c09180090f6e))))) (q (q (q (q (w 0x1fb42d887f30a4e 0x1faa005c449000a 0x2e224800b13ee 0x112400586f70fe9) (w 0x1fd422586f68017 0x143f687b713b2 0x1fcc00587350676 0x111437b400b8012)) (q (w 0xcec3db89d90fea 0x2400287ed0246 0x16a402240118fe6 0xd4425a82c30856) (w 0x72405287548027 0x149c01f839d00ea 0x292c1b789d30a5e 0x135c26984d50fea))) (q (q (w 0x1fb4336822b0026 0x10a421287b7000a 0x22fc2df85a90696 0x6415a40138882) (w 0x4439a80130fd6 0x1fcc00487b70fd2 0x4600587e7000a 0x8644ba834101f1)) (q (w 0x11cc21783d912ee 0x2192009c0030062 0x34200bc5cb0942 0x22cc2368a7500a2) (w 0xef400980170ffa 0xc6c4c282cd0782 0x2764009c0f50652 0x1fbc3f18735048a)))) (q (q (q (w 0x10bc29385b70a22 0x5e001803108e6 0x6e09189d90675 0x5c3f5807d13ed) (w 0x4400180310036 0x143f6800b0fce 0x2e00487b70fe6 0x1fa421684730025)) (q (w 0x18e438285c50fd6 0x1fbc3f1852713b2 0x143f685b70a22 0x1c142324011848a) (w 0xfbc3db80110fea 0x4600587f30012 0x4fa009c9d90029 0x3c00887350016))) (q (q (w 0x230c0a0400b8016 0x11a40fe400f8322 0x273c0f9400f801e 0x1b5c16e862104ee) (w 0x4612e82a5000e 0x5e152813f0e8d 0x206c16c84af0ec5 0x1e0405782e10c4a)) (q (w 0xbcc4298305115a 0x9740f58433000e 0x7e437881a8037 0x9e4228025845a) (w 0x33c014c2dd0501 0x6c09080270ec6 0x1c418811d108a 0x6e152825d03d6)))))) (q (q (q (q (q (w 0x206c14080af0495 0x9e00384af05ba 0x164401380250ec5 0x211441881eb0036) (w 0x64152825d023a 0x1c15c88450b62 0x5c3e488311072 0x6e001801e802f)) (q (w 0x6c437813f0135 0x283400b80151062 0x6e00280090016 0x6e00d8705104d) (w 0x26c0588189104d 0x26e200fc2ab002a 0xa3c01184590772 0x10e44ed834b11de))) (q (q (w 0x24c451402387c2 0x8e21c83e10046 0x1e04045804b03e5 0x1a4432580db0d46) (w 0x9e2d48394804b 0x2bc03f840103e6 0x230c0fe826d08d2 0x64413e8763004a)) (q (w 0xda012c2d50f92 0x167c09283130d52 0x76c13681cf0b26 0x10cc12f88c3001e) (w 0x14c16a85b90322 0x1d8c04581f2801f 0x95c3c088f10096 0x8f446b889b0b9a)))) (q (q (q (w 0x3c3488313147a 0x15431688930e4a 0x97c012805300a2 0xb542dc81910866) (w 0x96404883d0f92 0x26e4268846904a1 0x1b2c1a483bb07a6 0x3c1b683710e4a)) (q (w 0x3e219804d00aa 0x27842d489e5148d 0x3c13e876300d2 0x10cc3e48025066a) (w 0x20c22488451062 0x1d1c00f8023104e 0x5c00a801b0556 0x2400288391062))) (q (q (w 0x1ea007ca0d0016 0x5e3a0873d13b2 0x8ec3298a6503d9 0x24f42f2893f0e1a) (w 0x9c40ca859904ae 0x6e29382d50b72 0x120c2b4823f143d 0x1c6402c8033001a)) (q (w 0x40a00fc04d0f72 0x13c34b86311132 0x1d44457801f01be 0x2bc05f80b30176) (w 0x1ef416a87b90f8a 0xb7c020401f9426 0x1a4438681030626 0x1a24461868b1132))))) (q (q (q (q (w 0x74095402385aa 0x7b200ec46d0cf6 0x194c43086a305be 0x7408186d50d96) (w 0xc4c51e823b0482 0x40a00ec2d50866 0x5a444c812b08da 0x7c00e86930d2e)) (q (w 0x1124011801b017e 0x1f2c50985270f7a 0x1efc2dc80830866 0x1f143dc87c30e62) (w 0xaac0078009000a 0x6e00582a5002a 0x11b43188051054d 0xe4442b8516803b))) (q (q (w 0x1ff41b984d10a52 0x144418484a1094a 0x31c45a401f8dd2 0x19bc48e831102f2) (w 0x7c36a86990ca6 0x10cc4208067003a 0x2fc05782450106 0x14440c885b90166)) (q (w 0x100200ec01513b2 0x1244224800d004e 0x7441481551022 0x30c05782ab13b2) (w 0x40a00ec2a5002a 0x5a444c81790c62 0xb5448e86930d2e 0x208404184331076)))) (q (q (q (w 0x2fc155801d106a 0x7615280150166 0x1fec4ec80831019 0x1e0a00fc0151006) (w 0x43c02583bb0226 0xc3c52640238866 0x8c0068483091e 0x7c438f8727009a)) (q (w 0x144445b8449016e 0x20c41d80670322 0x10cc15282ab002a 0x226406081028047) (w 0x2474349869702d2 0x8c4ec82d5106a 0xa9400f80150866 0x232413540238556))) (q (q (w 0x22d2012c5110d22 0x9cc34389ab105e 0xc44083800104b2 0xe041228127004a) (w 0xb244ec88290b72 0x14c45b82d10596 0x628881f100a2 0x35c1888259018d)) (q (w 0x230c4d5869705f2 0x914325864f0ca2 0x14402988b70a22 0x14441c081f10002) (w 0x17dc292826e8003 0xe5428785a30a9a 0x124400681c7069e 0x421684351022)))))))) (q (q (q (q (q (q (w 0x20a416482d30eb6 0x24d441089d9116e 0x91400f801d0046 0xaac0078009000a) (w 0x6c00582a5002a 0x3c002801b002e 0x2c15280150556 0x22d401a81d8801b)) (q (w 0x1a44334891d0622 0x5e12285110322 0x1d044ec81890e91 0x3c00480050e62) (w 0x2c15280150556 0x624006401b801a 0x284c1cc87bc803b 0xe64006401f8f96))) (q (q (w 0x276440e40238016 0xc8c0374025902a 0x2544448804d0716 0x20ec0c88511002e) (w 0x16ec21a8a130186 0x7c0118245004a 0x540078009000a 0x342048381054a)) (q (w 0x36005801d0036 0x25643a040178e0a 0x20ec239842f027e 0x208443788150006) (w 0x7609f80b08037 0x21bc13489d900ce 0x3c00680170036 0x30c000401f800a)))) (q (q (q (w 0x4fc2e2873d085a 0x14007801b0322 0x3443788110ff6 0x1efa000c01f002e) (w 0x34437401b803a 0x10bc134896e803b 0x743de85e708e6 0x43df801b0f96)) (q (w 0x5c006800904d2 0x2bc01480208003 0x3bc447876a8037 0x6c4ba821905c2) (w 0x10cc12e83d908e6 0x21bc3de401b8e62 0x1f2c29385b10036 0x1f0c12e82b9023a))) (q (q (w 0x6e003813f0f7e 0x6600c813f0e79 0x4841a786030a1d 0x7e414080cf038e) (w 0x1fdc24d83290592 0x7612e8815102e 0xa040c580af02ad 0xf7200fc25d04ce)) (q (w 0x1284308854d0472 0x104c42683a5093e 0x13bc15b858f124e 0x16140c581ff01de) (w 0x25ac45681ad025e 0x23a41f880af064a 0x229435a86ef121e 0x1c04383870910be))))) (q (q (q (q (w 0x7c16482dd087a 0xf6412e85110a4e 0x7e23985b3085e 0x4fc3a080bd0831) (w 0x6b416e80ef0ebe 0x7c122842f0502 0x1d02010c25d023a 0x1dec151888f12ba)) (q (w 0x224432986cb0506 0x10bc12e88e90d7a 0x82011c4730b66 0x8c05782810592) (w 0x97408e8007003e 0x21bc00e401f8062 0x6c00382b9003e 0x744378066803b))) (q (q (w 0x6c00c80070572 0x3400b8001002a 0x3c0058009000a 0x190417981208003) (w 0xa0407b86f9015e 0xb7413b87790c42 0x10b40e4875d0022 0x4fc2e288130e7e)) (q (w 0x1c08e824510de 0x149c40f825d0f82 0x21bc40940079056 0x1c4198003001b) (w 0x20ac0098705103e 0x53c39f40078f82 0xc382881e8023 0x3c00680071066)))) (q (q (q (w 0x283400280090016 0x110444340078002 0x276441980b1103e 0x1c15582a5002a) (w 0x3c000882b0f82 0x14004800b141a 0xf5429786f88003 0x1a440b987230946)) (q (w 0x18a416a826d1186 0x2e41a58441010e 0x1e00881910186 0xdf4147857513a5) (w 0x400388130a7a 0x1441587eb0f42 0x230c0d9827e800f 0xf3416a83130d22))) (q (q (w 0x2442fe844907c6 0x227c13640098ac2 0x1cfa005c0c302e6 0xc6416a800b091a) (w 0x90c00488130006 0xf541e8872312be 0x34a004c1cb0796 0x45403c857f0a0e)) (q (w 0x1e8445c80971472 0x4dc069400d82de 0x463d08a39001f 0x3c0b38617074d) (w 0x1dc0478159057a 0x93c01681430022 0x1e84002836b001a 0x400184690fd6)))))) (q (q (q (q (w 0x8740f6400d82de 0x235c18581d1040e 0x86c03984e705be 0x18b444286650c8a) (w 0x34026812901e6 0x1c341d9870f0ef2 0xc8c19389ab0ca2 0x1a24345875d08f6)) (q (w 0x256415d87230d0e 0x10c4005826d018a 0xf6416a81650186 0x1ffc40980030632) (w 0x207c00481cb105a 0x144158191000e 0x44bc80010fd6 0x1fac17a80008007))) (q (q (w 0x2722001c0030f82 0x1fac0018015054a 0x292a001ca0d0002 0x1fa2003c3cb07a2) (w 0x2004c001080a 0x2005c003130e 0xe4000400d92f2 0x89c0988316801f)) (q (w 0x1604495893b0846 0x154c1f98307002a 0x114439a8a130c2e 0x1e3c2638007001e) (w 0xc00085db000a 0x2c24f80090812 0x1c72003c00d0fce 0x1dbc3db83d501ce)))) (q (q (w 0x5446e893b05e6 0x185c2a983f3097a 0x1f8c22887351426 0x42ed80050fde) (w 0x343f3800b0006 0x401c800706f2 0x1fd40218a14800b 0xfca002c001000a)) (w 0x16fc00181bb031a 0x185c00280010b82 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h27 h28 h32 h64 h100 h115 h116 h122 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1465863 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),(R Z2166 u122 122),(R u127 Z3245 127)⟩,⟨Z334,(R Z1337 u122 122),Z2359,Z3563⟩,⟨Z542,Z1596,(R (R Z2593 u116 116) u122 122),Z3873⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),(R Z2910 u116 116),Z3977⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4125,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1143 21),Z2205,Z3317⟩,⟨(R u65 Z437 65),Z1422,Z2383,Z3641⟩,⟨Z563,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z3908⟩,⟨Z923,(R u101 Z1941 101),(R u57 Z2929 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1197 32),(R u124 (R u100 Z2257 100) 124),Z3342⟩,⟨Z474,(R u85 Z1488 85),(R u127 Z2427 127),Z3718⟩,⟨Z645,Z1763,Z2797,Z3932⟩,⟨(R u115 Z971 115),Z2025,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4025⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1271 121),(R u101 Z2316 101),Z3500⟩,⟨Z502,Z1536,Z2488,Z3816⟩,⟨(R Z747 u16 16),(R u100 Z1855 100),Z2859,Z3956⟩,⟨Z1029,(R u121 Z2093 121),Z3178,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4095,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),Z2170,(R u127 (R Z3258 u123 123) 127)⟩,⟨Z353,Z1369,Z2368,Z3569⟩,⟨Z547,(R Z1600 u96 96),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3877⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1908 37),(R u57 Z2917 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1158 85),(R Z2220 u123 123),Z3322⟩,⟨(R u65 Z449 65),(R u124 Z1429 124),Z2391,Z3665⟩,⟨(R Z589 u28 28),(R Z1734 u36 36),Z2765,Z3918⟩,⟨Z927,(R u37 Z1961 37),(R u121 Z2942 121),Z4007⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1202 32),(R u124 (R u100 Z2263 100) 124),Z3432⟩,⟨Z486,Z1500,Z2437,Z3758⟩,⟨Z651,(R u115 (R u100 Z1797 100) 115),Z2803,Z3938⟩,⟨Z983,(R u100 Z2042 100),Z3105,Z4030⟩⟩,⟨⟨(R u100 Z185 100),Z1288,Z2329,Z3509⟩,⟨Z506,Z1546,Z2557,Z3825⟩,⟨Z773,(R u100 Z1866 100),(R Z2880 u64 64),Z3962⟩,⟨(R Z1040 u116 116),(R u121 Z2106 121),(R Z3182 u64 64),(R Z4055 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),Z2193,(R u127 (R Z3263 u123 123) 127)⟩,⟨Z402,Z1378,Z2374,Z3615⟩,⟨Z554,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2660,Z3895⟩,⟨Z898,(R u37 Z1913 37),(R u57 Z2921 57),Z3990⟩⟩,⟨⟨⟨Z87,Z4137,Z87,Z87⟩,(R u85 Z1168 85),Z2227,Z3327⟩,⟨Z460,(R u124 Z1436 124),Z2409,Z3689⟩,⟨Z594,(R u100 Z1751 100),Z2770,Z3922⟩,⟨Z932,(R u101 Z1986 101),(R u57 Z2951 57),Z4013⟩⟩,⟨⟨Z149,(R Z1230 u96 96),(R u124 (R u100 Z2269 100) 124),Z3437⟩,⟨Z492,(R u32 Z1511 32),(R (R Z2461 u16 16) u64 64),Z3762⟩,⟨(R Z697 u16 16),(R u115 Z1808 115),(R (R Z2832 u51 51) u63 63),Z3943⟩,⟨(R Z1010 u28 28),(R u100 Z2049 100),(R u121 Z3137 121),Z4037⟩⟩,⟨⟨Z247,(R Z1311 u28 28),Z2340,Z3517⟩,⟨Z513,(R Z1552 u96 96),Z2565,Z3830⟩,⟨Z807,(R (R u100 Z1870 100) u116 116),(R Z2885 u64 64),Z3967⟩,⟨(R u85 Z1061 85),Z2138,(R Z3205 u122 122),(R Z4060 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4119,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1128,Z2198,(R u127 (R u124 Z3296 124) 127)⟩,⟨Z406,(R Z1390 u123 123),Z2378,Z3619⟩,⟨Z559,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z3900⟩,⟨Z904,(R u101 Z1936 101),(R u57 Z2925 57),Z3996⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4144,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,(R u124 Z2252 124),Z3337⟩,⟨Z470,(R u21 Z1449 21),(R u127 Z2418 127),Z3712⟩,⟨Z616,Z1755,Z2793,Z3927⟩,⟨(R (R Z962 u27 27) u51 51),(R u101 Z1998 101),(R u57 Z2955 57),Z4020⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1245 57),(R u101 Z2304 101),Z3456⟩,⟨Z498,(R u32 Z1516 32),Z2472,Z3778⟩,⟨Z721,(R u100 Z1846 100),(R u127 Z2840 127),Z3950⟩,⟨(R Z1015 u28 28),(R u57 Z2067 57),(R u121 Z3150 121),Z4042⟩⟩,⟨⟨Z287,Z1325,Z2345,Z3524⟩,⟨Z521,(R (R Z1579 u27 27) u63 63),(R (R Z2588 u116 116) u122 122),Z3854⟩,⟨Z830,(R u101 Z1891 101),Z2900,Z3972⟩,⟨(R u85 Z1066 85),Z2143,(R Z3210 u122 122),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R Z2167 u122 122),(R u127 Z3246 127)⟩,⟨Z335,(R Z1338 u122 122),Z2362,Z3564⟩,⟨Z543,(R u127 Z1597 127),(R u115 Z2632 115),Z3874⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,(R Z2911 u116 116),Z3979⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4127,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),Z2207,Z3318⟩,⟨(R u65 Z441 65),Z1423,Z2386,Z3651⟩,⟨Z565,Z1712,(R u101 (R u85 Z2746 85) 101),Z3909⟩,⟨Z924,Z1958,(R u121 Z2939 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1199 32),(R u100 Z2258 100),Z3351⟩,⟨Z475,(R u85 Z1490 85),(R u127 Z2428 127),Z3746⟩,⟨Z647,Z1765,Z2798,Z3934⟩,⟨(R u115 Z972 115),Z2026,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4026⟩⟩,⟨⟨Z181,(R u121 Z1274 121),(R u101 Z2317 101),Z3501⟩,⟨Z503,Z1543,(R u121 (R u115 Z2516 115) 121),Z3820⟩,⟨Z760,(R u100 Z1859 100),Z2871,Z3957⟩,⟨Z1036,(R u121 Z2096 121),(R Z3179 u64 64),(R Z4051 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),Z2188,(R u127 (R Z3259 u123 123) 127)⟩,⟨Z372,Z1370,Z2370,Z3570⟩,⟨Z548,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3878⟩,⟨Z883,(R u37 Z1910 37),(R u57 Z2918 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4133,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1159 85),(R Z2221 u123 123),Z3323⟩,⟨(R u65 Z450 65),(R u124 Z1430 124),Z2400,Z3666⟩,⟨(R (R Z590 u16 16) u28 28),(R Z1735 u36 36),Z2766,Z3919⟩,⟨Z928,(R u37 Z1970 37),(R u121 Z2943 121),Z4008⟩⟩,⟨⟨Z139,Z1214,(R u124 Z2265 124),Z3433⟩,⟨Z488,(R u32 Z1501 32),(R (R Z2458 u16 16) u64 64),Z3759⟩,⟨Z671,(R u115 (R u100 Z1799 100) 115),Z2804,Z3940⟩,⟨Z989,(R u100 Z2043 100),(R u57 Z3111 57),Z4032⟩⟩,⟨⟨(R u100 Z186 100),Z1293,Z2330,Z3510⟩,⟨Z507,(R Z1548 u96 96),Z2560,Z3827⟩,⟨Z776,(R (R u100 Z1867 100) u116 116),(R Z2881 u64 64),Z3963⟩,⟨(R Z1041 u116 116),(R u121 Z2109 121),(R Z3184 u64 64),(R Z4056 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4115,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),Z2194,(R u127 (R u124 Z3291 124) 127)⟩,⟨Z403,Z1381,Z2375,Z3616⟩,⟨Z555,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R (R Z2671 u36 36) u51 51) u60 60),Z3897⟩,⟨Z899,(R u101 Z1932 101),(R u57 Z2922 57),Z3991⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,(R u85 Z1170 85),Z2230,Z3328⟩,⟨Z462,(R u124 Z1440 124),(R u127 Z2411 127),Z3707⟩,⟨Z595,(R u100 Z1752 100),Z2771,Z3923⟩,⟨Z933,(R u101 Z1987 101),(R u57 Z2952 57),Z4014⟩⟩,⟨⟨Z155,(R Z1232 u96 96),Z2276,Z3439⟩,⟨Z495,(R u32 Z1512 32),Z2464,Z3763⟩,⟨Z718,(R u115 Z1810 115),(R u127 (R u115 Z2837 115) 127),Z3944⟩,⟨(R Z1011 u28 28),(R u100 Z2050 100),(R u121 Z3138 121),Z4039⟩⟩,⟨⟨(R Z269 u5 5),(R Z1312 u28 28),Z2341,Z3519⟩,⟨Z516,Z1553,Z2566,Z3831⟩,⟨Z808,(R u37 (R Z1888 u5 5) 37),Z2887,Z3968⟩,⟨(R u85 Z1062 85),Z2139,(R Z3206 u122 122),(R Z4061 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4120,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),Z2200,(R u124 Z3301 124)⟩,⟨(R u1 Z417 1),(R Z1391 u123 123),Z2379,Z3620⟩,⟨Z560,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z3901⟩,⟨Z920,(R u101 Z1937 101),(R u57 Z2926 57),Z3997⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1191 32),Z2253,Z3339⟩,⟨Z471,(R u85 Z1475 85),(R u127 Z2420 127),Z3713⟩,⟨Z617,Z1756,Z2794,Z3929⟩,⟨Z967,Z2011,(R u57 Z2956 57),Z4021⟩⟩,⟨⟨(R u100 Z174 100),(R Z1256 u27 27),(R u101 Z2307 101),Z3467⟩,⟨Z499,Z1519,Z2475,Z3780⟩,⟨Z722,(R u100 Z1848 100),(R u127 Z2841 127),Z3951⟩,⟨Z1017,(R u57 Z2070 57),Z3158,Z4044⟩⟩,⟨⟨Z288,Z1328,Z2346,Z3525⟩,⟨(R Z538 u27 27),Z1591,(R (R Z2589 u116 116) u122 122),Z3861⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),(R Z2906 u116 116),Z3973⟩,⟨(R u85 Z1068 85),Z2152,(R u127 Z3239 127),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R Z2168 u122 122),(R u127 Z3247 127)⟩,⟨(R Z349 u69 69),(R Z1339 u122 122),Z2365,Z3566⟩,⟨Z544,(R u127 Z1598 127),(R u115 Z2636 115),Z3875⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1906 37),(R u57 Z2914 57),Z3981⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4128,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R Z2217 u123 123),Z3320⟩,⟨(R u65 Z443 65),(R u124 Z1424 124),Z2387,Z3661⟩,⟨Z567,Z1729,Z2753,Z3914⟩,⟨Z925,(R u37 Z1959 37),(R u121 Z2940 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1200 32),(R u124 Z2259 124),Z3372⟩,⟨Z478,(R u85 Z1493 85),Z2430,Z3752⟩,⟨Z648,(R (R Z1788 u36 36) u51 51),Z2799,Z3935⟩,⟨(R u115 Z980 115),Z2031,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4028⟩⟩,⟨⟨(R u100 Z182 100),(R u121 Z1277 121),(R u101 Z2320 101),Z3505⟩,⟨Z504,Z1544,Z2541,Z3823⟩,⟨Z766,(R u100 Z1862 100),Z2875,Z3959⟩,⟨(R Z1037 u116 116),(R u121 Z2100 121),(R Z3180 u64 64),(R Z4052 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),Z2191,(R u127 (R Z3260 u123 123) 127)⟩,⟨Z387,Z1372,Z2372,Z3610⟩,⟨Z550,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3879⟩,⟨Z894,(R u37 Z1911 37),(R u57 Z2919 57),(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4135,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),Z2223,Z3325⟩,⟨Z455,Z1434,(R Z2406 u63 63),Z3668⟩,⟨(R (R Z591 u16 16) u28 28),(R u100 Z1749 100),Z2767,Z3920⟩,⟨Z929,(R u37 Z1972 37),(R u121 Z2944 121),Z4009⟩⟩,⟨⟨Z141,Z1218,(R u124 (R u100 Z2266 100) 124),Z3434⟩,⟨Z489,(R u32 Z1504 32),(R (R Z2459 u16 16) u64 64),Z3760⟩,⟨(R Z694 u16 16),(R u100 Z1800 100),Z2806,Z3941⟩,⟨Z1001,(R u100 Z2044 100),(R u57 Z3112 57),(R Z4034 u27 27)⟩⟩,⟨⟨(R u100 Z187 100),(R Z1309 u28 28),Z2332,Z3512⟩,⟨Z509,(R Z1549 u96 96),Z2562,Z3828⟩,⟨Z804,(R (R u100 Z1868 100) u116 116),(R Z2883 u64 64),Z3964⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2112,Z3187,(R Z4057 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4116,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),Z2195,(R u127 Z3292 127)⟩,⟨Z404,Z1384,Z2376,Z3617⟩,⟨Z556,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3898⟩,⟨Z901,(R u101 Z1933 101),(R u57 Z2923 57),Z3992⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,Z2236,Z3331⟩,⟨Z463,(R Z1441 u96 96),Z2413,Z3708⟩,⟨Z613,(R u100 Z1753 100),Z2778,(R Z3924 u27 27)⟩,⟨Z936,(R u101 Z1995 101),(R u57 Z2953 57),Z4017⟩⟩,⟨⟨Z158,Z1235,(R u37 Z2278 37),Z3441⟩,⟨Z496,(R u32 Z1513 32),Z2469,Z3764⟩,⟨Z719,(R u115 Z1811 115),(R u115 Z2838 115),(R Z3945 u27 27)⟩,⟨(R Z1013 u28 28),(R u100 Z2056 100),(R u127 (R u121 Z3143 121) 127),Z4040⟩⟩,⟨⟨(R Z270 u5 5),(R Z1314 u28 28),Z2342,Z3521⟩,⟨Z517,(R u32 Z1556 32),Z2567,Z3832⟩,⟨Z814,(R u101 Z1889 101),Z2893,Z3970⟩,⟨(R u85 Z1064 85),Z2140,(R Z3207 u122 122),(R Z4063 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4122,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1140 21),Z2201,(R u124 Z3302 124)⟩,⟨(R u1 Z421 1),(R Z1392 u123 123),Z2381,Z3632⟩,⟨Z561,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),(R Z3902 u27 27)⟩,⟨Z921,(R u101 Z1938 101),(R u57 Z2927 57),Z3998⟩⟩,⟨⟨⟨Z113,Z4154,Z113,Z113⟩,(R u32 Z1193 32),(R u100 Z2254 100),Z3340⟩,⟨Z472,(R u85 Z1482 85),(R u127 Z2424 127),Z3715⟩,⟨Z618,Z1757,Z2795,Z3930⟩,⟨(R u115 Z969 115),Z2019,(R u124 Z3097 124),Z4023⟩⟩,⟨⟨(R u100 Z176 100),(R u121 Z1265 121),(R u101 Z2310 101),Z3488⟩,⟨Z500,Z1532,Z2484,Z3783⟩,⟨Z723,(R u100 Z1849 100),(R u127 (R u115 Z2849 115) 127),Z3952⟩,⟨Z1020,(R u57 Z2074 57),Z3167,Z4045⟩⟩,⟨⟨Z292,Z1331,Z2348,Z3531⟩,⟨Z539,(R u127 Z1592 127),(R (R Z2591 u116 116) u122 122),Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),(R Z2907 u116 116),Z3975⟩,⟨(R u85 Z1069 85),Z2161,(R u127 Z3240 127),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1102,(R Z2169 u122 122),(R u127 Z3252 127)⟩,⟨(R Z352 u69 69),(R Z1340 u122 122),Z2367,Z3568⟩,⟨Z546,(R u127 Z1599 127),(R u115 Z2639 115),Z3876⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1907 37),(R u57 Z2915 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4129,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R Z2219 u123 123),Z3321⟩,⟨(R u65 Z447 65),Z1428,Z2389,Z3663⟩,⟨(R (R Z588 u16 16) u28 28),Z1732,Z2764,Z3916⟩,⟨Z926,(R u37 Z1960 37),(R u121 Z2941 121),Z4006⟩⟩,⟨⟨(R u65 Z129 65),Z1201,(R u124 Z2261 124),Z3427⟩,⟨Z479,Z1496,Z2435,Z3756⟩,⟨Z650,(R u100 Z1796 100),Z2802,Z3936⟩,⟨(R u115 Z982 115),(R Z2033 u36 36),(R u124 (R (R Z3103 u116 116) u123 123) 124),Z4029⟩⟩,⟨⟨(R u100 Z183 100),Z1282,Z2325,Z3508⟩,⟨Z505,Z1545,Z2553,Z3824⟩,⟨Z768,(R (R u100 Z1865 100) u116 116),Z2878,Z3961⟩,⟨(R Z1039 u116 116),(R u121 Z2102 121),(R Z3181 u64 64),(R Z4054 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),Z2192,(R u127 (R Z3262 u123 123) 127)⟩,⟨Z401,Z1375,Z2373,Z3614⟩,⟨Z551,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3881⟩,⟨Z896,(R u37 Z1912 37),(R u57 Z2920 57),(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),Z2224,Z3326⟩,⟨Z459,(R u124 Z1435 124),(R Z2408 u63 63),Z3670⟩,⟨Z593,(R u100 Z1750 100),Z2768,Z3921⟩,⟨Z930,(R u101 Z1985 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4010⟩⟩,⟨⟨Z146,Z1224,(R u124 Z2268 124),Z3436⟩,⟨Z491,Z1507,(R (R Z2460 u16 16) u64 64),Z3761⟩,⟨(R Z695 u16 16),(R u115 (R u100 Z1801 100) 115),Z2816,Z3942⟩,⟨Z1008,(R u100 Z2048 100),(R u127 (R u121 Z3132 121) 127),Z4036⟩⟩,⟨⟨Z188,(R Z1310 u28 28),Z2335,Z3515⟩,⟨Z512,(R Z1550 u96 96),Z2563,Z3829⟩,⟨Z805,(R (R u100 Z1869 100) u116 116),(R Z2884 u64 64),(R Z3965 u27 27)⟩,⟨(R u85 Z1060 85),Z2117,Z3198,(R Z4059 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4118,Z35,Z35⟩,(R u85 Z1112 85),Z2197,(R u127 (R u124 Z3295 124) 127)⟩,⟨Z405,(R Z1389 u123 123),Z2377,Z3618⟩,⟨Z558,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3899⟩,⟨Z903,(R u101 Z1934 101),(R u57 Z2924 57),Z3995⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4143,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1187 32),(R u100 Z2251 100),Z3333⟩,⟨Z469,Z1447,(R u127 Z2414 127),Z3710⟩,⟨Z614,(R u100 Z1754 100),Z2790,Z3926⟩,⟨Z942,(R u101 Z1996 101),(R u57 Z2954 57),(R Z4018 u27 27)⟩⟩,⟨⟨(R Z163 u36 36),(R u57 Z1242 57),(R u37 Z2291 37),Z3452⟩,⟨Z497,(R u32 Z1515 32),Z2471,Z3776⟩,⟨Z720,(R u100 Z1845 100),(R u115 Z2839 115),Z3948⟩,⟨(R Z1014 u28 28),Z2061,(R u127 (R u121 Z3144 121) 127),Z4041⟩⟩,⟨⟨Z284,Z1316,Z2343,Z3522⟩,⟨Z519,(R u32 Z1561 32),Z2586,Z3833⟩,⟨Z818,(R u101 Z1890 101),Z2894,Z3971⟩,⟨(R u85 Z1065 85),Z2141,(R Z3209 u122 122),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4124,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),Z2203,(R u124 Z3307 124)⟩,⟨(R u65 Z434 65),(R Z1393 u123 123),Z2382,Z3635⟩,⟨Z562,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z3905⟩,⟨Z922,(R u101 Z1939 101),(R u57 Z2928 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4155,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1195,(R u124 Z2255 124),Z3341⟩,⟨Z473,(R u85 Z1484 85),(R u127 Z2425 127),Z3716⟩,⟨(R Z644 u5 5),Z1758,Z2796,Z3931⟩,⟨Z970,Z2021,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z4024⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1268 121),(R u101 Z2313 101),Z3491⟩,⟨Z501,Z1533,Z2487,Z3795⟩,⟨Z724,(R u100 Z1853 100),(R u127 (R u115 Z2850 115) 127),Z3953⟩,⟨Z1023,(R u57 Z2076 57),Z3168,Z4046⟩⟩,⟨⟨Z331,(R Z1336 u122 122),Z2354,Z3560⟩,⟨Z541,(R u127 Z1595 127),(R Z2592 u122 122),Z3868⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),(R Z2908 u116 116),Z3976⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2164 u122 122),(R u127 Z3241 127),Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
