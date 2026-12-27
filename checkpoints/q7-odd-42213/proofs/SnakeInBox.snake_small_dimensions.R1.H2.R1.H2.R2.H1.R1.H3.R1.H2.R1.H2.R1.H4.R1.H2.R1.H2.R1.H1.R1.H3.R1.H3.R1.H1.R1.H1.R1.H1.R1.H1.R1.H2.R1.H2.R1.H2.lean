import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13423108168) (lf 286725) (lf 286725)) (lf 132503030833321) (lf 14430134419) (lf 9372081034554964132026)) (node (node (lf 3422740499) (lf 14227767363) (lf 3422740499) (lf 3422740499)) (lf 16845873339) (lf 53332555767837) (lf 3293467)) (node (node (lf 119859250946194) (lf 16913358972) (lf 119859250946194) (lf 119859250946194)) (lf 117111747322053) (lf 8121016393) (lf 3342667)) (node (lf 2751766537) (lf 6241787981) (lf 1153054011731607728) (lf 229392))) (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (lf 33538661834773) (lf 9003002018649834291348) (lf 9335178535360133824700)) (node (node (lf 29139004465157) (lf 16913031292) (lf 29139004465157) (lf 29139004465157)) (lf 12685107381) (lf 53332690001999) (lf 3195179)) (node (lf 319523) (lf 98531217785703672605851654) (lf 1941613) (lf 3539287)) (node (lf 1417379) (lf 8707854109071898083468) (lf 2056403) (lf 17046683664))) (node (node (node (lf 9597689991) (lf 136350717116456) (lf 9597689991) (lf 9597689991)) (lf 1098981675319459988) (lf 9076798002144061472918) (lf 141304359002361)) (node (node (lf 47830836371475) (lf 14227955796) (lf 47830836371475) (lf 47830836371475)) (lf 11732412989545260630046) (lf 139652943757518) (lf 3211577)) (node (lf 12148088997) (lf 5436416071) (lf 69826572574799) (lf 3309933)) (node (lf 12685025453) (lf 16040845519) (lf 17114800375) (lf 16107044892))) (node (node (node (lf 110512261111941) (lf 139650057355316) (lf 110512261111941) (lf 110512261111941)) (lf 1107989974220062870) (lf 14967087323) (lf 3260675)) (node (node (lf 1237141) (lf 1925216) (lf 1237141) (lf 1237141)) (lf 2105533) (lf 134156257886372) (lf 3178821)) (node (lf 127005338443943) (lf 647245) (lf 8855513644349823500462) (lf 3506553)) (node (lf 91277957943850287122137102) (lf 1080978823360118984) (lf 1153058410315284696) (lf 876574)))) (node (node (node (node (lf 1106053) (lf 14362632278) (lf 1106053) (lf 1106053)) (lf 1466419) (lf 1531274456545771540) (lf 1711436586065690684)) (node (node (lf 12013707411) (lf 786499) (lf 12013707411) (lf 12013707411)) (lf 16845856923) (lf 68725718556749) (lf 3359007)) (node (node (lf 51131384569877) (lf 138554572243056) (lf 51131384569877) (lf 51131384569877)) (lf 13490495621) (lf 8121098281) (lf 3227987)) (node (lf 92919941079177) (lf 7315497029) (lf 679987) (lf 12080021520))) (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 11363464596172608782356) (lf 1540278906820018198) (lf 1720444884832075838)) (node (node (lf 10182836931262867980292) (lf 117661166649416) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16980091061) (lf 53332689936415) (lf 3326251)) (node (lf 1368227) (lf 118210990497927) (lf 16980517101) (lf 3293535)) (node (lf 1532079) (lf 7449747535) (lf 1728691) (lf 11274616860))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (lf 34638307680279) (lf 14564384981) (lf 17249067257)) (node (node (lf 47832447049751) (lf 138552693194836) (lf 47832447049751) (lf 47832447049751)) (lf 12819292335) (lf 1585320401457348688) (lf 3359035)) (node (lf 11611185285) (lf 110514274869385) (lf 110620845065368920025317422) (lf 3285391)) (node (lf 15906349229) (lf 62127843434569) (lf 17114783975) (lf 286750))) (node (node (node (lf 24740957921293) (lf 116560447045686) (lf 24740957921293) (lf 24740957921293)) (lf 66524279136297) (lf 14967070931) (lf 3416479)) (node (node (lf 1220745) (lf 17046683744) (lf 1220745) (lf 1220745)) (lf 565315) (lf 6912794663) (lf 3342661)) (node (lf 100617059360903) (lf 1695949) (lf 7584211053) (lf 3375485)) (node (lf 12819226791) (lf 131955422757064) (lf 2056315) (lf 16912449566)))) (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 3691405331) (lf 121510330785941) (lf 141304224719037)) (node (node (lf 14161207443) (lf 1925187) (lf 14161207443) (lf 14161207443)) (lf 68723570860085) (lf 121510666338508) (lf 3227941)) (node (node (lf 34636696870935) (lf 139654889193596) (lf 34636696870935) (lf 34636696870935)) (lf 7822338331541218279556) (lf 893035) (lf 3424597)) (node (lf 96768366002312) (lf 14832771277) (lf 2007267) (lf 13422362640))) (node (node (node (lf 11074183301) (lf 109962437656616) (lf 11074183301) (lf 11074183301)) (lf 103915996995749) (lf 135804250415303) (lf 141304358756543)) (node (node (lf 117110136283283) (lf 15772221512) (lf 117110136283283) (lf 117110136283283)) (lf 1564735) (lf 69825364418591) (lf 3424565)) (node (lf 29140078370853) (lf 127007486173319) (lf 139104396091565) (lf 3440993)) (node (lf 1417261) (lf 7449731087) (lf 16712114389) (lf 1597468))) (node (node (node (lf 7305658333200028598407) (lf 117659824472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11437260579666835849238) (lf 136903762026697) (lf 17249050865)) (node (node (lf 12282159251) (lf 14362173526) (lf 12282159251) (lf 12282159251)) (lf 140200551833775) (lf 1892579) (lf 3326269)) (node (lf 30239724216359) (lf 114912455598217) (lf 140203907735759) (lf 3391859)) (node (lf 3288719399) (lf 62128917192781) (lf 16577781943) (lf 12214255646))) (node (node (node (lf 25840603766799) (lf 12214689846) (lf 25840603766799) (lf 25840603766799)) (lf 1405189058262892584) (lf 16846119067) (lf 3383707)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 1614019) (lf 1108016365720846502) (lf 3408201)) (node (lf 6715398561535624495238) (lf 1695939) (lf 141303419363565) (lf 3506557)) (node (lf 8781505959783715618958) (lf 5704933395) (lf 8523833435) (lf 12080021539)))) (node (node (node (node (lf 1597587) (lf 16107044899) (lf 1597587) (lf 1597587)) (lf 12550856883) (lf 8117540287063797563540) (lf 9445872513900345131228)) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (lf 68723570810909) (lf 1826911) (lf 3227943)) (node (lf 10551960982613777399822) (lf 47833655336967) (lf 1941739) (lf 3408215)) (node (lf 483373) (lf 13758931085) (lf 2023651) (lf 15435874320))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 1098981675319574692) (lf 9076798002144061571270) (lf 9445881521099733975230)) (node (node (lf 117110136283269) (lf 139651399532616) (lf 117110136283269) (lf 117110136283269)) (lf 34638307647519) (lf 140202699579599) (lf 3408183)) (node (lf 99517413531813) (lf 8486430125394151096454) (lf 15906480301) (lf 3228003)) (node (lf 3020201997) (lf 16040730831) (lf 16980549813) (lf 786460))) (node (node (node (lf 13490004103) (lf 15772057652) (lf 13490004103) (lf 13490004103)) (lf 855784546461073558) (lf 1117012018962530504) (lf 3187075)) (node (node (lf 14429905047) (lf 138552827412566) (lf 14429905047) (lf 14429905047)) (lf 17248542897) (lf 134156258132132) (lf 3277119)) (node (lf 56628540137479) (lf 936859236700815496) (lf 140203773452463) (lf 3408249)) (node (lf 3154436111) (lf 62128917192721) (lf 141303956299993) (lf 14227767326))) (node (node (node (lf 10035389090457605750792) (lf 138550679928886) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 4228341787) (lf 53332555816989) (lf 3227925)) (node (node (lf 12483518610) (lf 16108052592) (lf 12483518610) (lf 12483518610)) (lf 1613893) (lf 9076870067985174806694) (lf 3162443)) (node (lf 1384489) (lf 1925339) (lf 1153054011731837136) (lf 3408255)) (node (lf 11879702697) (lf 14430150867) (lf 16980598971) (lf 1597475))))) (node (node (node (node (node (lf 155655) (lf 14227767331) (lf 155655) (lf 155655)) (lf 16174686381) (lf 8043744303020015894674) (lf 2072701)) (node (node (lf 82814444134824463330082835) (lf 14228676692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819325083) (lf 68725987057741) (lf 3440925)) (node (node (lf 33537051025429) (lf 17046683755) (lf 33537051025429) (lf 33537051025429)) (lf 13758963909) (lf 8121016361) (lf 3359055)) (node (lf 3825606697) (lf 7315529805) (lf 1153054011597390000) (lf 245776))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (lf 33538930286613) (lf 1761367) (lf 9445872510601273245884)) (node (node (lf 46731190509573) (lf 17046683715) (lf 46731190509573) (lf 46731190509573)) (lf 16980091067) (lf 69825498701911) (lf 3244331)) (node (lf 417827) (lf 118211393167559) (lf 68727060930637) (lf 3391835)) (node (lf 1532077) (lf 1695823) (lf 2056371) (lf 245788))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (lf 1499191) (lf 9076798001593970114710) (lf 141304359002353)) (node (node (lf 47832446984211) (lf 15772319828) (lf 47832446984211) (lf 47832446984211)) (lf 11732696719070832476190) (lf 1585320401457348688) (lf 3227961)) (node (lf 11342749829) (lf 5436416069) (lf 69826572574767) (lf 3342701)) (node (lf 15906250925) (lf 14966972559) (lf 16712130791) (lf 16643981340))) (node (node (node (lf 13490266249) (lf 12214362166) (lf 13490266249) (lf 13490266249)) (lf 9076653868811560468630) (lf 14832853203) (lf 3293443)) (node (node (lf 14563860629) (lf 16107044960) (lf 14563860629) (lf 14563860629)) (lf 2105521) (lf 1892455) (lf 3195205)) (node (lf 100616656707719) (lf 745549) (lf 9372026984762365821102) (lf 3539321)) (node (lf 11879702695) (lf 114912791199944) (lf 136905708437720) (lf 1925150)))) (node (node (node (node (lf 1204357) (lf 786467) (lf 1204357) (lf 1204357)) (lf 3691421747) (lf 1531270608053633044) (lf 1711436586065559612)) (node (node (lf 14161191059) (lf 1597536) (lf 14161191059) (lf 14161191059)) (lf 9224227824150620029082) (lf 68725718556701) (lf 3522847)) (node (node (lf 10478164998020038606868) (lf 139654083887216) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 14295867589) (lf 7583899689) (lf 3277139)) (node (lf 792726454291169416) (lf 5167947789) (lf 1666398938913718322) (lf 12214255632))) (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 11363446580124630417428) (lf 1540282755446259734) (lf 1720444884831944766)) (node (node (lf 10182981046450943836164) (lf 13422559304) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16980091053) (lf 69825498701855) (lf 3457327)) (node (lf 1466531) (lf 127007083520135) (lf 16175177933) (lf 3318163)) (node (lf 1925295) (lf 6375989319) (lf 9224480056518695862450) (lf 12080021532))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 11437260579666835947558) (lf 136903762043081) (lf 17249067249)) (node (node (lf 47832446984199) (lf 139652204838996) (lf 47832446984199) (lf 47832446984199)) (lf 17114325175) (lf 193520556818512) (lf 3178813)) (node (lf 12148056197) (lf 119311039013063) (lf 140203907735783) (lf 3342703)) (node (lf 15906218125) (lf 62128917192783) (lf 17114783959) (lf 1335326))) (node (node (node (lf 42333143965709) (lf 117659958689846) (lf 42333143965709) (lf 42333143965709)) (lf 66524279119913) (lf 16846151899) (lf 3449251)) (node (node (lf 1777813) (lf 15435915366) (lf 1777813) (lf 1777813)) (lf 581699) (lf 127008828350631) (lf 3227975)) (node (lf 127005875364007) (lf 1679555) (lf 62129856946257) (lf 3391869)) (node (lf 16040452263) (lf 1728595) (lf 8523849851) (lf 17046683678)))) (node (node (node (node (lf 1335431) (lf 1925155) (lf 1335431) (lf 1335431)) (lf 12282405043) (lf 117112149942421) (lf 141304224653533)) (node (node (lf 12013756563) (lf 1597547) (lf 12013756563) (lf 12013756563)) (lf 68723570860061) (lf 138553297944788) (lf 3309861)) (node (lf 52228882915351) (lf 1630279) (lf 909419) (lf 3490133)) (node (lf 96768365985928) (lf 15906513101) (lf 2007251) (lf 14227767312))) (node (node (node (lf 13221666949) (lf 116559507521576) (lf 13221666949) (lf 13221666949)) (lf 99517816152213) (lf 119311441649815) (lf 140204578824383)) (node (node (lf 12147925125) (lf 131954818023496) (lf 12147925125) (lf 12147925125)) (lf 34638576148511) (lf 69825364353055) (lf 3506485)) (node (lf 29139809902597) (lf 127008023044231) (lf 132507057627309) (lf 3490145)) (node (lf 4094042157) (lf 100949364644900102929432590) (lf 16712114357) (lf 13422362652))) (node (node (node (lf 1122313) (lf 12080382004) (lf 1122313) (lf 1122313)) (lf 11437260579116744491030) (lf 14564368585) (lf 17249018097)) (node (node (lf 14429642899) (lf 15772336214) (lf 14429642899) (lf 14429642899)) (lf 1564861) (lf 15235326117) (lf 3162431)) (node (lf 30239321546759) (lf 119310502109321) (lf 140203907735727) (lf 3506547)) (node (lf 4228259887) (lf 53331750395921) (lf 16577650871) (lf 548894))) (node (node (node (lf 43432789811215) (lf 15772074038) (lf 43432789811215) (lf 43432789811215)) (lf 1531963) (lf 1810525) (lf 3522833)) (node (node (lf 32437673631771) (lf 138553901154406) (lf 32437673631771) (lf 32437673631771)) (lf 1630403) (lf 1071983720075411622) (lf 3424585)) (node (lf 8486322024707362447522) (lf 1794255) (lf 132507192107217) (lf 3539325)) (node (lf 1450033) (lf 6107619411) (lf 8523833403) (lf 12080930868)))) (node (node (node (node (lf 873787397950718084) (lf 16107462768) (lf 873787397950718084) (lf 873787397950718084)) (lf 12282388627) (lf 9003002018649834406036) (lf 9445872513900345131196)) (node (node (lf 29139004465171) (lf 16643981379) (lf 29139004465171) (lf 29139004465171)) (lf 68723570745373) (lf 53332690034775) (lf 3309863)) (node (lf 10551960982613777367054) (lf 56630687948871) (lf 1958123) (lf 3424599)) (node (lf 483363) (lf 15906611405) (lf 2023635) (lf 16107044880))) (node (node (node (lf 1543577607) (lf 11275165736) (lf 1543577607) (lf 1543577607)) (lf 1098981675319574676) (lf 8191327264458147414166) (lf 9445881521099197104318)) (node (node (lf 954862087049461892) (lf 117661971955796) (lf 954862087049461892) (lf 954862087049461892)) (lf 69823216672815) (lf 122610177982670) (lf 3424567)) (node (lf 95119098552453) (lf 8486466157489704943750) (lf 9298240007368015970476) (lf 3342691)) (node (lf 7315234853) (lf 14966972615) (lf 2007253) (lf 15435874332))) (node (node (node (lf 110512261111943) (lf 131953475846196) (lf 110512261111943) (lf 110512261111943)) (lf 1107989974220161190) (lf 1794139) (lf 3195139)) (node (node (lf 118209782145171) (lf 139652339056726) (lf 118209782145171) (lf 118209782145171)) (lf 2105535) (lf 129757540286628) (lf 3309887)) (node (lf 88859811084653856798556166) (lf 972888033719779464) (lf 131407143362735) (lf 3424633)) (node (lf 7449468967) (lf 101553901283135817486237712) (lf 141303956283609) (lf 14362001438))) (node (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 94905178124558541550665754) (lf 68725718605909) (lf 3277077)) (node (node (lf 14631002258) (lf 16643981419) (lf 14631002258) (lf 14631002258)) (lf 46734412161093) (lf 8121098343) (lf 3195211)) (node (lf 2751782949) (lf 1053962173398220994) (lf 1153054011731837104) (lf 3441023)) (node (lf 132503030849705) (lf 14698586323) (lf 17114816731) (lf 1335363))))) (node (node (node (node (node (lf 286739) (lf 14228414548) (lf 286739) (lf 286739)) (lf 16174686377) (lf 1744981) (lf 68726792364093)) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (lf 16845889723) (lf 53332555702301) (lf 3490077)) (node (node (lf 51131384569883) (lf 17047576702) (lf 51131384569883) (lf 51131384569883)) (lf 14295834821) (lf 6912811049) (lf 3178833)) (node (lf 89462576903014139050622984) (lf 5436448781) (lf 1007699) (lf 1335312))) (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (lf 33538661720085) (lf 1540282755446358086) (lf 2089087)) (node (node (lf 46732801187861) (lf 17047249022) (lf 46732801187861) (lf 46732801187861)) (lf 139100906021045) (lf 53332690001951) (lf 3260715)) (node (lf 811043) (lf 127007486189767) (lf 68727060930605) (lf 3440987)) (node (lf 1925293) (lf 5436465223) (lf 1859795) (lf 286748))) (node (node (node (lf 11208302727) (lf 139649252048936) (lf 11208302727) (lf 11208302727)) (lf 34638441930803) (lf 119311441764553) (lf 17249067261)) (node (node (lf 30238650327047) (lf 131955623329876) (lf 30238650327047) (lf 30238650327047)) (lf 12819325111) (lf 1585320401457348688) (lf 3309881)) (node (lf 99517413499013) (lf 12101424440460528091144) (lf 69826438291535) (lf 3211631)) (node (lf 12684992677) (lf 1712209) (lf 16712130775) (lf 16912449564))) (node (node (node (lf 900812293645844612) (lf 13087719478) (lf 900812293645844612) (lf 900812293645844612)) (lf 31339772813353) (lf 16846135515) (lf 3326211)) (node (node (lf 1237129) (lf 16643981408) (lf 1237129) (lf 1237129)) (lf 140750240579760) (lf 7449927751) (lf 3227973)) (node (lf 127005875314855) (lf 745551) (lf 9372022478413690945710) (lf 3187075)) (node (lf 12819243183) (lf 131955422773452) (lf 140754200477912) (lf 16107044894)))) (node (node (node (node (lf 1335429) (lf 1335392) (lf 1335429) (lf 1335429)) (lf 3959857203) (lf 12544200348022960848916) (lf 1711436585126035516)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 1548349) (lf 139103053766869) (lf 3178789)) (node (node (lf 10478164998020038606860) (lf 138555109113976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 13758931077) (lf 8120770601) (lf 3375445)) (node (lf 96768366002340) (lf 7315628109) (lf 2023669) (lf 548880))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 11363464594523139899412) (lf 122610110882003) (lf 1720444884026638398)) (node (node (lf 12147925139) (lf 126457259802696) (lf 12147925139) (lf 12147925139)) (lf 139100905971885) (lf 69825364451415) (lf 3375413)) (node (lf 1859747) (lf 127008023109831) (lf 16175177901) (lf 3375457)) (node (lf 1532067) (lf 7449731143) (lf 16980582645) (lf 12214255644))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (lf 11437260579666835947542) (lf 14564384969) (lf 141304224751857)) (node (node (lf 10256632915856606773254) (lf 14362083414) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 17114325167) (lf 193520556802128) (lf 3244349)) (node (lf 6641602578041397330052) (lf 119310502125705) (lf 132507192058063) (lf 3482023)) (node (lf 8707709976289488437388) (lf 53331750412305) (lf 17114783927) (lf 11274616862))) (node (node (node (lf 11543879812) (lf 12214599734) (lf 11543879812) (lf 11543879812)) (lf 1405154423445291048) (lf 14967070875) (lf 3514795)) (node (node (lf 1777801) (lf 15772467302) (lf 1777801) (lf 1777801)) (lf 680003) (lf 131407143297191) (lf 3260743)) (node (lf 127005338427527) (lf 1794253) (lf 7584211025) (lf 3416479)) (node (lf 16040583343) (lf 5839167571) (lf 8389615707) (lf 11274616867)))) (node (node (node (node (lf 1597575) (lf 1335403) (lf 1597575) (lf 1597575)) (lf 12550840499) (lf 121510599237829) (lf 141304224653501)) (node (node (lf 14161240211) (lf 1925315) (lf 14161240211) (lf 14161240211)) (lf 33538661785629) (lf 138553297944780) (lf 3326245)) (node (lf 52231030431767) (lf 47834058006599) (lf 876643) (lf 3539285)) (node (lf 385069) (lf 14832738501) (lf 2007219) (lf 14362001424))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 103915996881045) (lf 118211661586583) (lf 9445881521099734106334)) (node (node (lf 14295408773) (lf 136352864600136) (lf 14295408773) (lf 14295408773)) (lf 69823216705591) (lf 105785658223678075989245982) (lf 3522869)) (node (lf 10773096719422698307588) (lf 8486466157489772093634) (lf 16980484301) (lf 3514795)) (node (lf 7315267629) (lf 14027448519) (lf 2072821) (lf 14227767324))) (node (node (node (lf 40134926016521) (lf 126455917625396) (lf 40134926016521) (lf 40134926016521)) (lf 100617327796375) (lf 16711885013) (lf 1157564759124410608)) (node (node (lf 12282159239) (lf 131955757547606) (lf 12282159239) (lf 12282159239)) (lf 17248542909) (lf 15906414757) (lf 3211583)) (node (lf 56628540153895) (lf 972891882211819716) (lf 132507191861423) (lf 3252619)) (node (lf 7449485359) (lf 62128917192777) (lf 2039929) (lf 1597470))) (node (node (node (lf 13825597574) (lf 131953610063926) (lf 13825597574) (lf 13825597574)) (lf 4228358203) (lf 53332555817045) (lf 3490067)) (node (node (lf 50029859676187) (lf 139653412798566) (lf 50029859676187) (lf 50029859676187)) (lf 1728707) (lf 1108012517094375590) (lf 3457353)) (node (lf 8486285992611741450374) (lf 1925327) (lf 132507192107185) (lf 3359103)) (node (lf 26941189333009) (lf 5839151123) (lf 17114833147) (lf 12214255651)))) (node (node (node (node (lf 1089541) (lf 16643981347) (lf 1089541) (lf 1089541)) (lf 12550824083) (lf 9002984002601856041108) (lf 9445872513900345000124)) (node (node (lf 46731190509587) (lf 16644595832) (lf 46731190509587) (lf 46731190509587)) (lf 11658617006051033448476) (lf 69825498701915) (lf 3522857)) (node (lf 1335331) (lf 47834057990151) (lf 1925347) (lf 3473751)) (node (lf 10994736881380318609442) (lf 14832738445) (lf 2023603) (lf 16643981328))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 1098977826827436180) (lf 9076798002144061571222) (lf 9445881518900173848766)) (node (node (lf 1237015) (lf 14227865684) (lf 1237015) (lf 1237015)) (lf 69823216672799) (lf 139652943790294) (lf 3506487)) (node (lf 11611218085) (lf 1646665) (lf 1957999) (lf 3178861)) (node (lf 7315365933) (lf 16040714439) (lf 2007221) (lf 876572))) (node (node (node (lf 11342520453) (lf 136351522422836) (lf 11342520453) (lf 11342520453)) (lf 1107989974220161174) (lf 6376087635) (lf 3227907)) (node (node (lf 118209782145159) (lf 15435874400) (lf 118209782145159) (lf 118209782145159)) (lf 1548465) (lf 134155586797732) (lf 3350935)) (node (lf 100617059377319) (lf 972891882211819656) (lf 140203773255855) (lf 3449251)) (node (lf 4228243471) (lf 132505178595529) (lf 1153058410315284696) (lf 786462))) (node (node (node (lf 1812111379) (lf 13422362691) (lf 1812111379) (lf 1812111379)) (lf 12819341499) (lf 53332555767885) (lf 3211543)) (node (node (lf 14631256219) (lf 16644923512) (lf 14631256219) (lf 14631256219)) (lf 46734143692805) (lf 7584145481) (lf 3244363)) (node (lf 3288670247) (lf 1679437) (lf 1085498367919390896) (lf 3506559)) (node (lf 16174686383) (lf 14295916691) (lf 17114816699) (lf 1597603))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1080961229026328744) (lf 1531274456545771588) (lf 1711436586065690716)) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (lf 12550824091) (lf 68725987057693) (lf 3522845)) (node (node (lf 33537050976269) (lf 136355548954736) (lf 33537050976269) (lf 33537050976269)) (lf 117111478853765) (lf 8121098313) (lf 3293521)) (node (lf 97318121824421) (lf 6241755205) (lf 1007667) (lf 11274616848))) (node (node (node (lf 4630814725) (lf 17046986878) (lf 4630814725) (lf 4630814725)) (lf 11363464596172608782372) (lf 1540282755446358038) (lf 1720444884832075870)) (node (node (lf 46732801122309) (lf 116561655005256) (lf 46732801122309) (lf 46732801122309)) (lf 12685058221) (lf 69825498701903) (lf 3309867)) (node (lf 1351843) (lf 127008023060679) (lf 13429734148749316948012) (lf 3490139)) (node (lf 1433763) (lf 6376005711) (lf 1859763) (lf 1335324))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (lf 34638441930775) (lf 136903762043093) (lf 141304358969585)) (node (node (lf 47830836371463) (lf 136353669906516) (lf 47830836371463) (lf 47830836371463)) (lf 17114325179) (lf 193520556818524) (lf 3326265)) (node (lf 12148121765) (lf 119310502125765) (lf 69826438291503) (lf 3244399)) (node (lf 15906218149) (lf 53331750412361) (lf 16712130743) (lf 17046683676))) (node (node (node (lf 15944059559941) (lf 109963377180726) (lf 15944059559941) (lf 15944059559941)) (lf 66524279136309) (lf 14832853147) (lf 3350935)) (node (node (lf 1777815) (lf 16912449632) (lf 1777815) (lf 1777815)) (lf 1597507) (lf 7449927719) (lf 3293509)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 1974385) (lf 3219847)) (node (lf 16040468655) (lf 131955422773448) (lf 140754200461528) (lf 16643981342)))) (node (node (node (node (lf 1597573) (lf 15435874339) (lf 1597573) (lf 1597573)) (lf 3959873587) (lf 1531274456545656852) (lf 139105067180221)) (node (node (lf 12013723795) (lf 15436636262) (lf 12013723795) (lf 12013723795)) (lf 33539064504349) (lf 139103053717709) (lf 3195173)) (node (node (lf 10478164998020038557708) (lf 139654620758136) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 14295801989) (lf 1925227) (lf 3391829)) (node (lf 92919873962120) (lf 14027432133) (lf 2056437) (lf 1597456))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (lf 11363464596172608667668) (lf 122610110881991) (lf 14093884496544365527102)) (node (node (lf 14295408787) (lf 13422649416) (lf 14295408787) (lf 14295408787)) (lf 1135011022429913260) (lf 69825364418639) (lf 3391797)) (node (lf 1351717) (lf 118211393151111) (lf 139104396091597) (lf 3408225)) (node (lf 1053944579064430754) (lf 5302181903) (lf 2040053) (lf 548892))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (lf 11437233557518980268054) (lf 16711885015) (lf 17249050873)) (node (node (lf 10256777031044682629126) (lf 126458199326806) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 140200551866551) (lf 13060772241828601151522) (lf 3277117)) (node (lf 1368103) (lf 119311039013061) (lf 132507192058031) (lf 3359091)) (node (lf 1433647) (lf 53331750395977) (lf 16577781975) (lf 12080021534))) (node (node (node (lf 13691617421) (lf 126456051843126) (lf 13691617421) (lf 13691617421)) (lf 1405189058262908968) (lf 14698569883) (lf 3547567)) (node (node (lf 118757323341960) (lf 131956831289446) (lf 118757323341960) (lf 118757323341960)) (lf 811075) (lf 1108016365720846534) (lf 3342663)) (node (lf 127005875298439) (lf 1925325) (lf 7584194641) (lf 3441021)) (node (lf 16040452239) (lf 6107603027) (lf 8389615675) (lf 11275624488)))) (node (node (node (node (lf 1335443) (lf 1925283) (lf 1335443) (lf 1335443)) (lf 12148170899) (lf 9003002018649834406084) (lf 139104127525053)) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570810925) (lf 138553297895628) (lf 3211559)) (node (lf 10551960982613777399830) (lf 56630687899719) (lf 1007723) (lf 3359063)) (node (lf 368675) (lf 15906480325) (lf 2056439) (lf 786448))) (node (node (node (lf 7231862348606289805445) (lf 11275075624) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 846776247694688404) (lf 122609976533143) (lf 9445881521099734106302)) (node (node (lf 14295670933) (lf 138551887888456) (lf 14295670933) (lf 14295670933)) (lf 69823216705567) (lf 140202699612375) (lf 3359031)) (node (lf 10773132750418740527108) (lf 7896134315035445444742) (lf 16980484269) (lf 3539297)) (node (lf 4094009381) (lf 14966989007) (lf 16980549845) (lf 14362001436))) (node (node (node (lf 11342520455) (lf 12080472116) (lf 11342520455) (lf 11342520455)) (lf 105015642742935) (lf 16711885001) (lf 3162371)) (node (node (lf 14429642887) (lf 136353804124246) (lf 14429642887) (lf 14429642887)) (lf 1564849) (lf 134156258132164) (lf 3244351)) (node (lf 56628540203047) (lf 7969930299079227113608) (lf 140203773452495) (lf 3375481)) (node (lf 4228243495) (lf 53331750363153) (lf 25233924152) (lf 13422362654))) (node (node (node (lf 10035244958226898321416) (lf 136351656640566) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 4094124083) (lf 68725987057755) (lf 3178773)) (node (node (lf 10404224882845128286226) (lf 16107044971) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1859779) (lf 1108016365720617126) (lf 3490121)) (node (lf 8486322024707295297670) (lf 1794243) (lf 141303419347121) (lf 3383707)) (node (lf 26941055115281) (lf 102157552558725185994768402) (lf 16980599003) (lf 12215148598)))) (node (node (node (node (lf 1409359877) (lf 16644333688) (lf 1409359877) (lf 1409359877)) (lf 1482805) (lf 9003002017000365523092) (lf 9445872513899808129212)) (node (node (lf 46732801122323) (lf 16912449603) (lf 46732801122323) (lf 46732801122323)) (lf 11658900734477227884572) (lf 53332690034719) (lf 3162411)) (node (lf 303139) (lf 56630687883271) (lf 2056427) (lf 3490135)) (node (lf 1433773) (lf 15906480269) (lf 2056419) (lf 16912449552))) (node (node (node (lf 4765048839) (lf 131952670539816) (lf 4765048839) (lf 4765048839)) (lf 9002857884217955877012) (lf 9076770979996205891734) (lf 9408965512754617893054)) (node (node (lf 30238650327059) (lf 126458065109076) (lf 30238650327059) (lf 30238650327059)) (lf 69823216607263) (lf 139652943790286) (lf 3522871)) (node (lf 99517145063557) (lf 4899528773) (lf 69826572574823) (lf 3260781)) (node (lf 11879686309) (lf 13893165199) (lf 16443416757) (lf 1925148))) (node (node (node (lf 13490004101) (lf 138550545711156) (lf 13490004101) (lf 13490004101)) (lf 1107986125593821334) (lf 104576584825608357357961242) (lf 3252619)) (node (node (lf 963870385950048390) (lf 876640) (lf 963870385950048390) (lf 963870385950048390)) (lf 17248526513) (lf 1099008066618687652) (lf 3547567)) (node (lf 96218610196615) (lf 972891882211803272) (lf 9372026984762366017742) (lf 3473785)) (node (lf 7449600047) (lf 132505178579145) (lf 140754200477940) (lf 15435874334))) (node (node (node (lf 5570207763) (lf 13423370312) (lf 5570207763) (lf 5570207763)) (lf 12685107355) (lf 68725987057749) (lf 3277079)) (node (node (lf 119859250946194) (lf 16912449643) (lf 119859250946194) (lf 119859250946194)) (lf 11953832472922519257092) (lf 7584145449) (lf 3293515)) (node (lf 3288670245) (lf 5436448837) (lf 9445818464107209818288) (lf 3539327)) (node (lf 11879686313) (lf 14698602707) (lf 16846119099) (lf 13422362659))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1092489c3170849 0x21d248ac31b0942 0x98248bc86f09f6 0x90212cc2590b3a) (w 0x97211bc2370b2a 0x17ac31542418426 0x109a48cc2bd04c3 0x1614203491b87da)) (q (w 0xb340d7491d8c0e 0x161431542c7858e 0x188c2c7861e923f 0x172c25c84388c3f) (w 0x24863bb87168c47 0x2462491c7770d6d 0x1db43b549258956 0x181c494c72f124f))) (q (q (w 0x1382496c4c71257 0x92a26dc4db0b22 0x4d40ce82bb02a2 0x196432f868d0d46) (w 0x138600386570cba 0x1674346c5a709e1 0x166c2d08634925f 0x24ce29486189263)) (q (w 0x93249ac5b70bee 0x1dec35e862b0b0e 0x1c6c38f866b0cda 0x24e62c48426926f) (w 0x106621085930831 0x16dc30c85a10835 0x24ee105824c8843 0x17d430c493d8192)))) (q (q (q (w 0xfb4204493f8b6e 0x250e2e5843c9283 0x251605680b30035 0x1da44a3c7770ee9) (w 0x12c44a4c60b0c56 0x324214494b8bd6 0x10ec2cd8440929b 0x11062c6823a8877)) (q (w 0x2e44a7c3070839 0x216c294885e92a3 0x231429488c892a7 0x16cc2dc890c92ab) (w 0x256632788e692af 0x63a4adc5970c31 0x1144427495d8282 0x229a4afc85d109a))) (q (q (w 0x231a4b0c45508ae 0x258e4b088b508a6 0x259647284571155 0x259e4268453109d) (w 0x25a62fa86450c39 0x1c324b5c0b70835 0x1a0a4b6c7170eee 0x24424b7c6b10eba)) (q (w 0x17924b8c6490c9e 0x1bea2f3c5e70b1a 0x1d2439f46fb8ece 0xaa42dc89688e7f) (w 0x25d63bb872c92e7 0x25e626589778eea 0xfb4212896d0815 0x19c43a7858a92f7))))) (q (q (q (q (w 0x25f63ae86b08e9f 0x25fe455844d1199 0x25c44868645121d 0x92c49186ac9303) (w 0xb2c2a586369307 0x261e3b6870e930b 0x1cb426249898e5e 0x263629484d69317)) (q (w 0x13144bac9750e2d 0x2646133822a931f 0x25be087896f0459 0x13d24c9c9750849) (w 0x1cd43994995864e 0x1df44ccc4c9132f 0x267639784c89337 0x1c424cfc327087d))) (q (q (w 0x161431349a18eba 0x13124d2c4251347 0x26a620789a79312 0x186a4d5c301082d) (w 0x16fc4b549ad8bea 0x26be194843a92d7 0x26c6433845310d1 0x1ed2066c67d0199)) (q (w 0x6ba33ec7ab016e 0x115c42e49b383fe 0x76412549b5909a 0x82c4c849b783ba) (w 0x17042e288da9323 0x20cc05b88289373 0x229c05b884c9377 0x16cc2d6885e937b)))) (q (q (q (w 0x211c05b8868937f 0x270e2e385e29383 0x271642e80b7118d 0x186a4e3c5290c3d) (w 0x1a124e4c5950b46 0x16dc46346858cda 0xaa430f49cb8b5a 0x218405b88ca939b)) (q (w 0x216c05b88c4939f 0x175c336876093a3 0x1cac37f49d38e66 0x27560ce83670d4e) (w 0x275e2dc85ad10b9 0x17824ecc16304bd 0xec44d249db8b8e 0x81417243af875e))) (q (q (w 0x2696194801a8763 0x14a44eec5530af5 0x2786154861c93bf 0x199c35449e38b72) (w 0x260c4c846a9833a 0x164c21f498384ce 0x1abc3b6875893cb 0x26444f4c5d713cf)) (q (w 0x27b61fc841a93d7 0x9724c1c20b1305 0x58c12c49ef8b9a 0x27ae13389ea93e3) (w 0x97a4f9c5f9035d 0x84c11d49f58b2a 0xd6c1c7835c93ef 0x27ee0df81ae93f3)))))) (q (q (q (q (q (w 0x6a4fec76d0d5d 0x1aca44ec81f113a 0x8ac4ffc7130e6a 0x113422b88d69403) (w 0x22d422788a89407 0x26242664a039406 0x281e194843e940b 0x962504c21b0035)) (q (w 0xb3c0d74a0b82ba 0x283e502840e941b 0x2692508c7350e25 0x8140c949a585e6) (w 0x63a50ac1411427 0x1d6a50bc1270252 0x261c3ac4a198eba 0x28762eb840b1437))) (q (q (w 0x17c43154a1f87da 0x166c2d4825e9443 0x2896294857a9447 0x1782513c6a70339) (w 0x59c0c84a298b82 0x28b61de85649457 0x17441958a0904bd 0x165430c4a0982ca)) (q (w 0x28c61008192945f 0x28ce0ff81390325 0x1dd451ac91f084d 0x132c39686710e2e) (w 0x12c0fc8190946f 0x23c10a80df035e 0x6a51cca33142e 0x43a3eac7cb0faa)))) (q (q (q (w 0x174c12f4a3b890e 0x4a409587f7147b 0x354068801a947f 0x28de2518a369483) (w 0x21ea521c2050321 0x22a2520c8a51482 0x1dba522c32d064a 0x1d743b7497d92fa)) (q (w 0x29264be860a948f 0x178a525c4870c15 0x11cc3054a4d8b62 0x2946187841c949f) (w 0x232a4a4c5eb1291 0xe5c29d4a538c92 0x295e18284dc94ab 0x89a2ffc5ff0b55))) (q (q (w 0x292614c84871492 0x15241b386fb0e89 0x29663ae871a8df7 0x29762128a5b8ef6) (w 0x18d2379c75d0de5 0x1d7435d4a5f8bea 0x18ac12586bb8ef6 0xadc15f819c94c3)) (q (w 0x29963aa865c94c7 0x135c26e81c70a75 0x70c0e3819294cf 0xab40d74a698a76) (w 0x299437e4a6b854a 0x130a532c367000e 0x1dac305492b9256 0x24a43054a6d8cd2))))) (q (q (q (q (w 0x89a538c4cd14df 0x1d5437e4a738416 0x29de109823c94eb 0x1bc253cc4a30849) (w 0x135a53dc70f0eda 0x17e42d54a7d8a6a 0x82c125421d843a 0x2a064bb862a94ff)) (q (w 0x25a332c6670cc9 0x15dc52a4667842e 0x13640c984dd0386 0x8642d545778282) (w 0x2494255899a94ab 0x181c2b586269507 0x1cb43b4877b0986 0x1c5c38d86710cd6))) (q (q (w 0x1cd438f4a85884a 0x6ba544c6bd150f 0x17ac3034a8b8432 0x12040528408951b) (w 0x2a462f5860a951f 0x17ac25582bd14c1 0x2a4e49484cc94c3 0x131a4c9c993098d)) (q (w 0xfb42124a959312 0x2a661ea84cc952f 0x15ec1da853306f5 0x131a54dc2f30b02) (w 0x25d42634a6f94de 0x163c2178634953b 0x6ba54fc5df0bce 0x2a241274aa18bfa)))) (q (q (q (w 0x1bde39a86f69513 0x177a551c3d90995 0x26843b74aa58b66 0x182c2c28408954f) (w 0x19ac336876f0e26 0x1a336c6b10d66 0x102232ec65f0cba 0x1dbc2c4866b0e22)) (q (w 0x197e336860b0452 0xd12335c5af09ad 0x29e2358c40f14f6 0x1c4e1f6840912da) (w 0x29ee0f481e305c9 0x17fa554c3e30af1 0x1aa43a545ff87fe 0x2ab61c486069557))) (q (q (w 0x4a40b58a8b04b9 0x2ac61098238955f 0x2abc10c82850b55 0x2ace0b58129035e) (w 0x1afa34ec66f0d39 0x5840d74ab58cde 0x19be33786b4956f 0x8a235ac1471561)) (q (w 0x1a8c0ce4ab98cda 0x2aee55384088d47 0x16143034abd8c0e 0x219a560c409157f) (w 0xd9a561c83102ca 0xa840d746fd8dfa 0x2b1e2c2860a958b 0x19a4387876b080e))))))) (q (q (q (q (q (q (w 0x876200821c9593 0x1bd2565c1c50475 0xf643c846f58e9a 0x14dc26c4acd87aa) (w 0x2b462c3862a959f 0x195e32c8657000d 0x10a232cc481098d 0xb2c31b4a899512)) (q (w 0x2a8628f8aa095a7 0x101a56ac499098d 0x2a7453c4ad785f2 0x17d431b4a9d8946) (w 0x2b6e1f68a7895b3 0x93a56ec4810f59 0x11cc20d4adf8416 0x2b8e1ea88d495c3))) (q (q (w 0x252a572c30f09b9 0x1dac3034ae7857a 0x1adc1274ae98cd2 0x126421e46718ce2) (w 0x161c30546b7817a 0x1abc3b58aeb8452 0x2b8c52246698cd2 0x25d426546af865a)) (q (w 0x128c571c42b0ed7 0x20d4251884495db 0xff410d85aa95df 0x2bce39684ca95e3) (w 0x177a57ac4810f51 0x12043894af78c9e 0x11545264af9814a 0x2bee54787c4949b)))) (q (q (q (w 0x2bda57ec44f0bc5 0x115c2f14af78b86 0x2b6c1ea876a95ff 0x115c46c88b70946) (w 0x178c48488c9089e 0x1dae1898653149a 0xfb42408a05151d 0x170c3b58970940b)) (q (w 0x1dae2e185df15ee 0x179a580c4570bcd 0x16bc3b54b03889e 0x2c16329890a8ed7) (w 0x2c1e14c80a51571 0x1dd43bb872d098d 0x2c26336822c8eeb 0x2c2e23f84870f69))) (q (q (w 0x1f6a586c29914dd 0x128c587c5e3089e 0xcda588c5af0b86 0x4945554b1395fe) (w 0xea40ef858b0a92 0x6f42b582910442 0x130c31382610a22 0x1dec3a986070c16)) (q (w 0x1d7439a87690e5a 0x1c5c38d871f0eee 0x17ac1f68adb0e26 0x2c44587871b88fe) (w 0x16bc18985c309c6 0x29343ec471f8ed6 0x10f238fc71f0b86 0x170c5264aab87f2))))) (q (q (q (q (w 0x2c46251871a961f 0x2c4e17983751625 0x2bfa530c20b14c1 0x1c6c4344aff8b86) (w 0x1abc5414b1590d6 0x32445d847f0ca6 0x1dfc36f86bf04a6 0x2c541058919057a)) (q (w 0x53c57f8337149a 0xbcc18985c309c6 0x12ac2d7876b009e 0x2c343da46bf8e3e) (w 0x2bfe255871b0bd6 0x298c05e81b1155d 0x1c5c130842b0562 0x1cb439a87770efa))) (q (q (w 0xa5c30447338e66 0xf544624a638a4a 0x2c5625584cb0ca6 0xfcc1b3848315fd) (w 0x1c5c3958a790dfe 0x1cb439987770d4e 0x220440188a7162a 0xc4c271871b1182)) (q (w 0x2c4c38f84ab0ed6 0x115c19b83a3149a 0x16bc2e186bf0bc6 0x2352353c04f05e6) (w 0x20d4329871b8a16 0x178c22b86a71152 0x16bc2e186bf02ca 0x1a9e2d785c315fa)))) (q (q (q (w 0x242c1ea8a050f8d 0x115c46d88b90ca6 0x29342f188cb089e 0x1a9e2e185af0d4e) (w 0x1a9a35fc3d50fc9 0x16cc2f146a78c92 0x1cce2d785e28e3f 0x29344274a05889e)) (q (w 0x2c4e2e18a0495ff 0x216c2f584a31509 0xfb4324865310c2 0xc4c428884f08fe) (w 0x293458986a70ed6 0xbe453346a78b86 0x11fc301870d080e 0x1c5c54b4a858ace))) (q (q (w 0x1c5e1f68a850eee 0x1c5c25184a50fd5 0xda41ba85b30626 0xbcc38f8457066e) (w 0x2a745824717809e 0x11fc18983ed0e2e 0x2a1654187da8e2f 0xa9c5624b0590d6)) (q (w 0x5ac58ac23b158b 0x194c3578b050426 0x2514275871711b6 0xcdc1ba85b30252) (w 0x170c353871f08ae 0x11fc0278b1305e6 0x1f62275c6490ed6 0x84c4348aed0192)))))) (q (q (q (q (q (w 0x4a44a283130476 0xf5417082f3009e 0x294c4538653118a 0x16cc52684eb1176) (w 0x170c353871f08ae 0x24420144eb9626 0x1abe2438a6e8d4f 0x170c38bc5af0bbd)) (q (w 0xcda275c4eb0ed7 0x163c22b86350776 0xbcc2ef85e5153e 0x13b42e1804f11d2) (w 0xe5c26c45e589d6 0x13ac474494589ba 0x2bb61fc841c953f 0x2a7a582c48b160d))) (q (q (w 0x182a2f2c5e50c92 0x2942458941154e 0xe4c2bd4a9f8532 0x111c2f14b078b02) (w 0x1a9c2d544478b62 0x147c1bc851d112a 0x2c5e24589408d4f 0x102258cc53f0c4d)) (q (w 0x3d44ea4b1b8916 0x134427a4b1d81e6 0x6ba590c5c3163f 0x100421f4b238ab2) (w 0x1022592c5d301b6 0x2b12593c91b12da 0x137a594c2a91202 0x1d9c3714b2b85f2)))) (q (q (q (w 0x2aee55d860a8dc7 0x2cb6026804f04bd 0x2ac404280311139 0x158a597c2130476) (w 0x151c4ea4b31877a 0x13442784b338a8a 0x2cde0f48174966b 0x2ce62d48a2304ba)) (q (w 0x2cda59dc46701fd 0x10fc12f825d165a 0x25b42144b3781b2 0x2cf61f683171282) (w 0x28fa59fc4b11231 0x2cde59b8b4181b2 0x252a038c0711639 0x18b24a5c2990916))) (q (q (w 0xc4c27c4b438efa 0x170c3994b458a7a 0x2d2605e825c968f 0x26430e85a30475) (w 0x2d2e203840b08e6 0x1d6a5a6c16b04b5 0x291e305875b948e 0x6ba5a7c9210ead)) (q (w 0x2d4e0a38b51858a 0x96a5aaca5b1235 0x8da5abc5cd0596 0x13ba014c0290056) (w 0x140c4564b598a7a 0x12c0b84b5b8a1a 0x186a12bc1e904ae 0x14fc45f4b5d8a52))))) (q (q (q (q (w 0xfb44674b5f918a 0x9a44394b61917e 0x7944fd4b6391fa 0x12c45aa8b3e93f7) (w 0x2c6c3e14b558192 0x11c27a4b658132 0x2da605b841c96cf 0x2dae2c885a70471)) (q (w 0x13625b6c5c909e9 0x169c11e4b6f96d6 0xfe45b44b718b22 0x79c31b4b738b7e) (w 0x1996332800696eb 0x42c08780691639 0x2dde2e484f0963b 0x2de626885cf09e9))) (q (q (w 0x2b4e2c7858d15a5 0x276a5bdc16f04bd 0x3243f249db8b66 0x2d543f34b7d90ea) (w 0x154c2a5817496ff 0x2e062e6863704b6 0x1a0c21281130215 0x1c443b6875d0e32)) (q (w 0xb4450641138e1e 0x1c3e245860a8d07 0x1c462de814b0479 0x97a3aec1eb04b5) (w 0x2836109824103d2 0x9025a6c5d11699 0xcac1ae4b838ba2 0x2b2e565823c970b)))) (q (q (q (w 0x2e1e005800901bd 0x9025c4c2810b55 0x296c2134b8b8d06 0x2e2e2e68b8a971b) (w 0x2e3e16585cd0481 0x18da5c8cac505c9 0xc1420e4b939542 0x2e5e025825a972b)) (q (w 0x6ba5a0c2431681 0x2d625ccc2ab0546 0x29458d4b598626 0x67c0d482ae9737) (w 0x2e762d18636855f 0x2c9a5cfc4d109dd 0xb420e4b2787da 0x2e8e2f58a9e9743))) (q (q (w 0x211a345c6df0d15 0x21da5d2c85d04d2 0x2e945d3c26b04ca 0x18e42a98aa0974b) (w 0xac431c4ba98c7a 0xd9c53a86e49757 0x14244594a7585fe 0x32443c4bad8a1a)) (q (w 0x167c26f4baf8fd2 0x18ec2cb863c9763 0x1f7c064886e8c77 0x84c10b80de8c7b) (w 0x2ece258826081bf 0x5ca12bc12904ad 0x147c30041738252 0x159628d85648c03)))))))) (q (q (q (q (q (q (q (w 0xcea2afc51b0abd 0x146c2b0433b85e6 0xcd617983348ac3 0xcda19cc2f30671) (w 0xbd4201433785e6 0xc4617883108807 0x5da0b8c12902e1 0x4a40ba41778252)) (q (w 0x158e28d856282eb 0x53229dc5190a75 0x146c516414d824e 0x2ed62e38240945b) (w 0x2a9253bc5b314ed 0x17142234bb78b8e 0x2dce2248b72888f 0x2cc24fdc12713f5))) (q (q (w 0x14442934b318a36 0x11062ce84408a4f 0xfda0adc12102b5 0xba417f43f785da) (w 0xc86175832085ff 0x133a2a4c5130a91 0x47c09a44cf8a2a 0x4de08f8136826b)) (q (w 0x290228ac05b1455 0x16ec52b4a2b904e 0x295e2da8ace9483 0x2da2567c5bb15c9) (w 0x17445574ae58b7e 0x2a6e0d28a9a955f 0x2ce2534c51914d1 0xbcc5044b398b36)))) (q (q (q (w 0xebe25783ae9413 0x2cca586c4871619 0x17445594b338a26 0x15de2d985769567) (w 0x2d2a59bc243166d 0x47c2704b4b8b72 0x198e331800689c3 0x1a32dc65b000d)) (q (w 0x19d404140078cc2 0x198634f819c8107 0x67233ac6a10339 0x1aac0f0419d8d4a) (w 0x9ee364827a83c3 0xd9a34fc6f906cd 0x1c041b346a18dfe 0xece38183b286cf))) (q (q (w 0xfda352c70907ed 0x1c8c22f43f78e16 0x1b26393845e8d57 0x133a22fc72508bd) (w 0x1cec26746f98e72 0x1bfe3a8858a899f 0x1a222c5c7530b15 0x1ddc13d46898eee)) (q (w 0xece3bb83b284f7 0x1bfa355c76d0d55 0x1d340f046ff8eda 0x20e39a808283c3) (w 0x1a1a364c7350d91 0x1b7c33946878dbe 0x1b4e3b286d28ce7 0x1a7a330c7650cc1))))) (q (q (q (q (w 0x1d9c347469f8eca 0x196e3b3865a8d1f 0x19e233ac7670ce9 0x1d5434846798eaa) (w 0x1a663aa86988d23 0x1b92361c7550d85 0x1d5437546df8eaa 0x1a963aa86a48dcb)) (q (w 0x1bb2375c7550df1 0x1d2400346ed8e92 0x6763a4819c800f 0x1b9a340c72b0d01) (w 0x1cac38346e78e56 0x1c0639587288df3 0x1a82331c72b0cc5 0x1b7434a46a18e56))) (q (q (w 0x1b4636e86d08d2b 0x6a363c6dd0d8d 0xdc400d46dd912a 0xbd617a801a86e3) (w 0x6a178c2f10035 0x224c00d47038ff2 0xb9e173801a8e0f 0x6a179c2f30035)) (q (w 0xdac00d42f785ee 0xdde1bb801a86d7 0x6a384c82f0035 0x220c00d470b90fe) (w 0x1c96450801a8e47 0x6a393c8a50035 0x221c00d47299132 0x1cd6432801a8e57)))) (q (q (q (w 0x6a39cc88f0035 0x212c00d473b9116 0x1d363c7801a8e93 0xdea00dc7b10035) (w 0x1ff41bd40198032 0x3e007837a8ea3 0x1d4200ac01506f5 0x205c36e437b902e)) (q (w 0x1c0e08e87028dbb 0xb9a383c8150e0d 0x4b417b42e78ff6 0x133e09284ce85ef) (w 0x1c22375c1250dd5 0x200438547098fde 0x1c8e40287228e17 0x1c9a392c8230e49))) (q (q (w 0x206c3944727904e 0x1cae404872a8e53 0x1ce239ac7f70e69 0x203439d47399022) (w 0x1d263f987488e77 0x6a3a6c7850e99 0x2abc12c401b8f4e 0x1d4e2e98b368ea3)) (q (w 0x137a3aac2131471 0x11cc2d2860d0a42 0x1d962dd8419083a 0x3c00a80191139) (w 0x344178476791fa 0x34444e476d81aa 0x174427a477781aa 0x9323c7c1650f0b)))))) (q (q (q (q (q (w 0x1fe63bf87b1956a 0x82c15e8b3f04ce 0x44c59e47fd8192 0xfb405282991736) (w 0x24f2089c48b062e 0x8f240bc2bd04ce 0x27ba417c141042e 0x3544f7484b8d06)) (q (w 0x21962c785951702 0x21fe05780b50e11 0x1972441c54b0af5 0x109c21583f50632) (w 0x1db4179835a910f 0x8f2445c0d101aa 0x58c17a488f827e 0xb3c4fd48939446))) (q (q (w 0x24bc0c8818f04b6 0x22560b285cd0a96 0x1cc08b80710235 0x34438440718236) (w 0x3443a4489981aa 0x58455048a181aa 0x220c31b84f10a5a 0x229626885c90a96)) (q (w 0x8e251cc16509e1 0xfbc5324aaf8062 0x70c4f94a6587e2 0x2ae24f9c61f0c3a) (w 0x18e232fc65f0b0e 0xaf43ec4ab98bea 0x288624e8a20966f 0x2da61e583d106cd)))) (q (q (q (w 0x131a5dcc5a1087d 0xe242074bbb893e 0x11f42538366977b 0x2da65b484cd0996) (w 0x11d424e87751441 0x2f06108824c977f 0x11d45e1c49d098d 0x2f1e2e58ab8978b)) (q (w 0x10225ddc4751775 0x1cb44c38947123e 0x1d9a5e4c4c70e5e 0x2f1c1e08bcb896e) (w 0x2da25e6c5cb15b2 0x11e45e14b69978a 0xaf4255862c9787 0x2f3e1cd861c978b))) (q (q (w 0x2f362fa89ad179a 0x18741cd848d0ecd 0x26aa5e8c5f5135a 0x161c12549ab891e) (w 0x2f5605e843c97a7 0x1c9a5ebc153049d 0x2f66482800f002a 0x18aa5edc6451571)) (q (w 0x182447f4bdd856e 0xa725efc5110a2e 0x67436c46cb8d96 0x181a5f0c2750586) (w 0x111420d4be38a2e 0x2f9e2f7860a97cb 0x16fc4a84be98526 0x74c0ea862892a3))))) (q (q (q (q (w 0xbb4174840683ab 0x2fb632289ac97d7 0x2fb429882c7178d 0x1a843a04bef8ca2) (w 0x7445e981d497e3 0x1a7c38241d183a6 0xc9c21c41d587b6 0x190c52f469f8b9e)) (q (w 0x1fdc5f788748e0b 0x2f1a5e9c87b10e6 0xa9c5d44bef8c86 0x2fce32582cb05ca) (w 0x18325f1c51117c5 0xaa43e241b38366 0x16e415489f697eb 0x2fe62a5858097ef))) (q (q (w 0x2fee2dc82a91359 0x2ff62dc82a91561 0x3c00a80190e69 0x2f4c230839b0972) (w 0x16e41548969135a 0x2f4e43c887b10e6 0x2ffe43c865110e9 0x300644f8651112d)) (q (w 0x189a5f2c3f917c9 0x242a28bc5170a26 0x2442601c6450ca2 0x300e60189090c96) (w 0x2322602c54b0c75 0xc9c2774c078b7e 0x189a605c54b1813 0x303625384cb0752)))) (q (q (q (w 0x6ca607c03505e1 0x11144cf41b3836a 0x16e460341b587f2 0x30462e98240980f) (w 0x2ca615488231651 0x304e2e5854b09ed 0x303a60ac2b10c55 0x1d1c2a44c0f824e)) (q (w 0x10741ca8494982f 0xab429889ac9833 0x6417942ad8b72 0xdfc1c1891c9837) (w 0x1a843a08526923b 0x152260fc1bd183b 0xb1c31b4c218e96 0x153c0b584f09847))) (q (q (w 0x309e32182ac984b 0xb2c5f982031751 0x1caa5f9c64b0b9a 0x234c00c800f002a) (w 0x30ae16482e49853 0x152c22185a509dd 0x167c31f4c2d864e 0x304c61684ef04ae)) (q (w 0x95e19385cf0a96 0x304e2df80b11729 0x174c19480dd087d 0x30be1f78406985b) (w 0x2ea632582c71751 0x7f45c9c2c71725 0x2c1a618c64b0406 0x152c6188c338a96))))))) (q (q (q (q (q (q (w 0xfe434f4c358c96 0xaec513469f888a 0x30e61e284c4986f 0x30ee1ee83df0ecd) (w 0x98261ec5f90c35 0x12ac48847758eea 0x14c430d4c3f8fd2 0x310e2f58a6e9883)) (q (w 0x546074c458956 0x129c24e86a0988f 0x129c24e86fc9893 0x241400c8bd89897) (w 0x80c0fe81ae97b3 0x147c31a8904989b 0x4ac0938238989f 0x313e28d8c4e98a3))) (q (q (w 0x8f2156c2ad058d 0x156431d4c538b46 0x31561538ac5058e 0x306a62bc47f10f1) (w 0x1ca260dc3230652 0x316647c8019002a 0x5c262dc3f912a1 0x317627a84ef03d6)) (q (w 0x317e1ae89f907c9 0xd52630c3b706b9 0x1832631c35d005a 0x28fc59c4c65851a) (w 0x102221ac243086a 0x8ea51fc4c71312 0x7b42b04aaf955e 0x319e5e38a5f1673)))) (q (q (q (w 0x10ea634c4650c01 0xbd2635c32901ba 0x25dc3134c6d8802 0x17ac3134c6f898e) (w 0x31ce2a9863698e3 0x31d6297848f127d 0xd1263bcbeb1101 0x1b9c3a04c798626)) (q (w 0x94373c52705fe 0x132a63dc409037a 0x57412d4c7d8952 0x3206290860c98ff) (w 0x13ba641c4b70871 0x172c6054c858a96 0x13bc2f284f09817 0xce22f2c5c10c4a))) (q (q (w 0x10dc19b4c87877a 0x402644c04d0776 0x113c2f04c8b811a 0x124a647c5c5191b) (w 0x1f3224bc49706da 0x114c5ca4c91894a 0x166c2c685011062 0x172c4224c93816e)) (q (w 0x325625284ab106a 0x131c64bc9970ec1 0x326e05b823a9933 0x179a64ec2a90475) (w 0xf5c2654c9f8ca6 0x2dee2e88b7a9943 0x30c2651c52d058d 0x2d9a618c5c90a96))))) (q (q (q (q (w 0x14ac2c14b67808a 0x329e337822c994b 0x19245144ca9825e 0x32ae1eb87869453) (w 0x20e426885d116cd 0x171c5264cad8a02 0x32c65148844995f 0x210c659c5eb1619)) (q (w 0x28a442285e70c9e 0x266c3164cb58b62 0x1ea265bc53f07b2 0x132265ac837196a) (w 0x32e630589299252 0x17ac14c8cbb87b2 0x1ea43c38843107e 0x28a43278653108a))) (q (q (w 0x97c02280ee997b 0x1ea42438842997f 0x330e06987089983 0x20dc3e684ab1961) (w 0x25d42134cb18b62 0x193c2f04cc5898e 0x332632785e6998f 0x32c465a4ccb9086)) (q (w 0x32d606c843c9963 0x333624c84a5106a 0x97442182d30c39 0x131c05e8473090e) (w 0x132a667c997084e 0x2a1c6674cd1992e 0x334e29b861a999f 0x6bc4228bb31086)))) (q (q (q (w 0xb4c0f482c50596 0x20f412e8a230562 0x164c2d0859b0fde 0xf5c4184cd58b52) (w 0x1064265830719af 0x331449084730e5a 0x2f40708899084e 0x333c3be8cd49133)) (q (w 0x1ea444c825d05b6 0x164c2d0859b0f0e 0x20d425283eb0b52 0x2fb244cc7cd07f2) (w 0x154c5cc82e50aea 0x264116457595b2 0xc1426d841d025e 0x148441c85011062))) (q (q (w 0x249c31b860d0a96 0x1cbc2c385e90cde 0xa642638a6f0e6e 0x33342ba8843090e) (w 0x1fbc41e85cd10ca 0x33562558cb2999f 0x21fc1ad804f04b1 0xc1420e80e901c2)) (q (w 0x14f4101857a99b3 0x1364313830f029a 0x1344294894709ae 0x140426588390e5a) (w 0x1e1c66c883107ae 0x210c10f87cd0956 0x2264667884519aa 0x53266dc7a90f9a)))))) (q (q (q (q (q (w 0x186c1878cdd8556 0x134429484d709b2 0x336441885011072 0x33544218cdb0bd2) (w 0x22646678845043e 0x210a66dc7cd0f52 0x211466d85b719aa 0x1ea43e68899199e)) (q (w 0x336e2838830999f 0x337e2dd8cd999b2 0x333e44c8ccf107e 0x2522670ca6d0ef1) (w 0x160a4a4c4870532 0xf141ec883f0a62 0x18ac2f48cd299c7 0x210c264872d128e))) (q (q (w 0x14dc30f4cd39292 0x16dc6718cd308e6 0x211425589491086 0xb2416282cb035e) (w 0x333c15882d305ae 0x1e1c3e687ef107a 0x2104133882b0f52 0x20fa667c8371962)) (q (w 0xb6c2db865119b2 0x192c66a884499a7 0x334c4218cdf107e 0x1f3444c8ccf05b6) (w 0x2104133882b0f52 0x2c3244cc8371962 0x32c63d48b9b0b0a 0xa64667c58514dd)))) (q (q (q (w 0x131c39789871736 0x261c6584cd388fe 0x32c623f84c70e5e 0x2e6c64a83eb1999) (w 0x10d266cc7a90f9a 0x364635843b04ae 0x32544228835199a 0x1ea43e68cd5094a)) (q (w 0x324441a44358932 0x20c421a883e98d7 0x1cbc26683d707b2 0x11fc6588cd9130e) (w 0x10d644c8833106e 0x32542558bdb1089 0x5d2658c4990f9a 0x337e02781eb09da))) (q (q (w 0x20e2671c64515b1 0x1d44034806b1666 0x20f414682ab021e 0x20e2672c82d0fda) (w 0x141c27d8831064e 0x339430e8651107e 0x247c6378461056e 0x337c6718845097e)) (q (w 0x10f41dd85a30b2a 0x36421f825d04b2 0xfb41f788350ba6 0x251c547858507d6) (w 0x1cbc3968687130e 0x29424086590e6e 0x20dc65887a90f9a 0x226441984351086))))) (q (q (q (q (w 0x19242f344358f0e 0x33961f68cc49963 0x333405e80d9106a 0x164c2ca87cd04ba) (w 0x3392666c5c70bc2 0x3362673c83515de 0x2da43978cbd130e 0x194c41f883b105a)) (q (w 0x11fc4228ccd0b5e 0x16b46634cbd9962 0x1b1c65e8843198f 0x10d4420826f0b8e) (w 0x90c44c8833106e 0x32f62408bc8886b 0x33663d48ccd814a 0xb2c42287cd0956))) (q (q (w 0x20cc41b84350562 0x19342f044359132 0x288c21f4ce98b5a 0x191c2f34ceb81b2) (w 0x109c123862a99db 0x1022123c921128e 0x1da4386860b0446 0xfb423f85eb048e)) (q (w 0x261c54787a8848f 0x32425284270e32 0x20dc41a83ed0f9a 0x10d441588991066) (w 0x33c649287cc99df 0xa643058769128e 0x21142f5883308fe 0x331c42185e70c92)))) (q (q (q (w 0x16417a4cf38b8a 0x33bc67987a899eb 0x10d441582671082 0x331221ac8371132) (w 0x33be1f68899894a 0x2f406c88350f9a 0x129421e883499e7 0xc5c5714cf78932)) (q (w 0x33dc200883499f3 0xce264ac4a5192a 0x33ee21e8cf78776 0x81a67ec53f0c59) (w 0xb1c172863b03ce 0x1fbc41e85370a52 0x19142dc82a917da 0x25cc1cd849108c2))) (q (q (w 0x33fe2dc82a917da 0x20d4680c4a51235 0x2f40698d038f9a 0x341e064891a9a0b) (w 0x3f415085bd0475 0x100404b843d096e 0x325468388350b96 0x34145c7882b0f9a)) (q (w 0x3202684c709042e 0x169c11b84d9051a 0x342e2de87110296 0x210c41987a90902) (w 0x10d4414883719fe 0x340a686c72f124e 0x2d9a681c0bd01ae 0x140441c85c909a2))))))))) (q (q (q (q (q (q (q (q (w 0x340c07780591062 0x1cb44908d0d1a12 0x20dc21a88291066 0x343628088389a13) (w 0xca41998d0f9062 0xfac68185cb087e 0x2c5c58d8709106a 0x342404c80b3015a)) (q (w 0x1cbc39689871242 0x33fc42188330f52 0x342621a8829106e 0xf5c41a89af1061) (w 0x12643e68787094a 0x335e66b87869a23 0x1f32681cd031a21 0x17c66b4c95992a))) (q (q (w 0x325438480b301de 0x20c4184835e992b 0xf14072878707ae 0x340c64a8d050e12) (w 0x342432c8481099a 0x20cc21a88290f52 0x2cc6854cd7906e 0x34160698c6a9a07)) (q (w 0x341438480d718d5 0x33fc42184811a06 0x1ea44198d090cb2 0x249c41b84351052) (w 0x325266bccd70e32 0x19642668cd71a22 0x20a43d484811a12 0x32564198837086a)))) (q (q (q (w 0x210a66bc4ab0f99 0x2a4614682a91522 0x33fe059802901dd 0x249415882411055) (w 0x16e43e6884304c2 0x2b410b823b0b1a 0x251c5488cff0e12 0x1964397872d124e)) (q (w 0x20d267fc48119ae 0x20ac41c8d0716f2 0x1cb44908cad0a02 0x1f341eb84ab099a) (w 0x11402387871062 0x20e2656c0ef00b2 0xaf43e64d058b9e 0xfb441a8c111056))) (q (q (w 0x1cbc15889870812 0x32b404c86591792 0x211466b848119fe 0x139c4978838995b) (w 0x16e41298aaf029e 0x18ac421853d0b0e 0x251c5488925178a 0x1cbc3968ab5124e)) (q (w 0x12ac15e86590e6e 0x35c06987090f9a 0x2f4679882b19ce 0x120464a8845195a) (w 0x10d441487a91066 0x150c63744e7906e 0xa6c29186a31892 0x249c5f4860b0c0e))))) (q (q (q (q (w 0x17ac2408b690e5e 0x20ec41687ed1523 0x2da464f883e96d3 0x20cc2d98a29108a) (w 0x1b1436386c31996 0x1ea4273884104e2 0x9c621a8829106e 0x16fc05b859d1939)) (q (w 0x139e21a882904e2 0x2da621a82a91051 0x16a430d84d515c9 0x2da411d82370b46) (w 0x20a413885bf016e 0x141c41f4b69886a 0x29344208651192b 0x16a457283051062))) (q (q (w 0x9c42df80b70476 0x2da427384351052 0x139e21a88290552 0x16a45b4c2e10475) (w 0x16aa64ec5bf016e 0x3432269c23d09a6 0x32b6026804b09ea 0x32b40778b671a19)) (q (w 0x2b9405b83051062 0x32b613884351052 0x1c22665c2e1046d 0x134c2d38217195a) (w 0x125423285bf016e 0x25ac2738ae5072a 0x10d44148271193a 0x332e01a8cca99cf)))) (q (q (q (w 0x332c6738a4d1081 0x9c405b8c9d15ca 0x331264ec4351052 0x2da2665ca6f0b0a) (w 0x16fc05b8c9d0b3a 0x2da621a882904e2 0x29bc2808d0515dd 0x20e264ec8450bd6)) (q (w 0x210464e85c91926 0xa345ca88310bce 0x16744b5823b08e6 0x16fc05b88370b36) (w 0x210c21a882904e2 0x2102649cb6909ce 0x32762df85e11a1a 0x134c290823109b1))) (q (q (w 0x17a449384d10c1a 0xa342638a6f0e5e 0x315624c8c5489a7 0x20f41fc8b7309a6) (w 0x32742df80b70fde 0x139c4218b691926 0x20dc21a882904e2 0x1fbc41e8c5489a7)) (q (w 0x315621a882916d2 0x152c268831309dd 0x161441f8921084a 0x131c53785070e5a) (w 0x3274269883518aa 0x178442084e71086 0x9c42df8b691926 0xa3441b84351052)))))) (q (q (q (q (q (w 0x211462287cc89a7 0x139c421828d09a6 0x169c65644d3906e 0x8dc2d48ae5181e) (w 0x210405b823b042e 0x16fc5b48c930bc2 0x327621a882904e2 0x20dc656c4870f51)) (q (w 0x3272673c4e71086 0x2112269cce709a6 0x118423282d30c72 0xe543e68495188a) (w 0x324c41b8ae512d6 0x10d4414827116d2 0xa3467384e71086 0x32446624b69993a))) (q (q (w 0x324e02c80ef017a 0x2bbc62a833b06ad 0x125466283690722 0x1c2401580ef017a) (w 0x20d418284191926 0xfec1fe83f9047a 0x32745b485a907d6 0x139c67384d31062)) (q (w 0x20a413880b70b7e 0x20ca21ac837086a 0x10d422984d395ea 0x1b8417f44e7906e) (w 0x2a4c3064b698cae 0x1024012865a9527 0x9b44c386c1080e 0x32406080c70e5e)))) (q (q (q (w 0x1f342528cc5098e 0x20cc1f6882d0fda 0x87c226883508a6 0x139e2738837086a) (w 0x20d462acc91106d 0x2a3a64ec44d1927 0x131c3d4872f130e 0x20d41f68837193a)) (q (w 0x20a42298833089a 0x114c41984e715ea 0x18aa273c435106e 0x3ac5fb4c9d8be6) (w 0x1cbc4c38a8f1052 0x132c3968947123e 0xac43e684ab07aa 0x2102673c2cb108a))) (q (q (w 0x33fe22a8cf38a0e 0x2fda673cce71066 0x2112682c8291376 0x38c1204d0999ae) (w 0x2ae45774d0b97ee 0x261c39784c30932 0xfb46858829151e 0x113c32785c7106a)) (q (w 0x20cc2408cdb1082 0x10d43d48ce719fe 0x20dc273883107aa 0x192424c863899b7) (w 0x17ac39788450986 0x2e6c54f89870bd2 0x902673c3ed090e 0x171c673882901ce))))) (q (q (q (q (w 0x1154419844f106a 0xb2c548884499cf 0x1b1436386c319ce 0x175422a826f1066) (w 0x10d441d882d0fda 0x139c41883d50486 0x33cc41b8cdb1086 0x2112137c4e71062)) (q (w 0x135c3248521151a 0x20e42d784d10bbe 0x2484203891305f2 0x1cbc3968987124e) (w 0x1b161f6847f0986 0x1b12137c26f0f51 0x177a363c5c71956 0x1b1c4218a918b5a))) (q (q (w 0x194c41a883318d6 0x1b1e22785c708aa 0x10541878cdd0c3d 0x14a426884d709b2) (w 0x341410f85011072 0x101436388410b6e 0x21142f48984882b 0x2c524c2ccd5161a)) (q (w 0x26144148213141a 0x1f3428088390b76 0x20f407580e70f52 0x210420a88430fde) (w 0x20fc36384590d8e 0x10d4273883104de 0x16fc11d4415906e 0x20a44dd89f6930b)))) (q (q (q (w 0x182c14682990b76 0x121c261872f124e 0x21142f58cab0f52 0x1054328864b1086) (w 0x20fc3638459080a 0x10d4273883104de 0x17446864415906e 0x20fc3638841082a)) (q (w 0x10d4273883104de 0x169c4c64415906e 0xac417c825d0b2a 0x2941eb8cd91352) (w 0x1ea43c388290902 0x2fc258ac0eb17ee 0xf1c1a18527185e 0x265c30384c30706))) (q (q (w 0x1df40d88987124e 0xb1413081af0ef2 0x17ac23f82b10592 0x1c240a484d897e3) (w 0x20e43a8816f0a5a 0x86c12c883d0a02 0x9742ca8cd98b4e 0x20f458a884317e2)) (q (w 0x174c3f7883b105a 0x2104224883301b2 0x336258ac83f0d8e 0xb2c32589ef10ca) (w 0x2c5442248658fde 0x210420a80d910ca 0x20c4137883f0d8e 0x105641b843509ce))))))) (q (q (q (q (q (q (w 0x31ac2d180d913dd 0x1734165864b0c72 0x105424c8cd7108a 0x9be41b826f107e) (w 0x2b140758147046d 0x2ea4133819f1052 0x20f422785cb1082 0x9bc41584350fde)) (q (w 0x105624c883718d6 0x20fc649844f19e5 0x139c4188435082a 0x14b40a384d8882b) (w 0x20dc20a8d088d8f 0x21960648b26882b 0x32424080a5164d 0x113c22a88351066))) (q (q (w 0x10d441b82671082 0x1ea420a826f1056 0x121c5414b158f9a 0x2c5441482a91086) (w 0x1f343d4826f1056 0x139c418878707ae 0x277441f4bf1906e 0x31ae30685070a42)) (q (w 0x115441a8d071065 0x31ae6358841089e 0x31aa649c44f1069 0x1cbc39689271242) (w 0x2b144218487098a 0x211458a88290552 0x1e1c3e683d717e2 0xa3417082dd0f52)))) (q (q (q (w 0x20c441b87ef107a 0x9bc415841509ce 0x1b144194bf1886a 0x113c22a85c1106a) (w 0x1e1c41f83d719e6 0x1fbc41e82e5189a 0x2102635c2cd0352 0x19243258cd9992a)) (q (w 0x17242a58b9299b7 0x140411b8839028e 0x20f4283883f01d6 0x2e4e66d8c6b0fde) (w 0x16cc635c5c10bbd 0x2e4e66d8b931082 0x186c2838529107d 0x16e432285f519b7))) (q (q (w 0x20c420a8b931086 0x2fc441b843509ce 0x3374635884099bb 0x2e4c42186450b72) (w 0x139c4188435106e 0x246a5c9cbf1082a 0x1f3439680c91242 0x115441a8833098a)) (q (w 0x9bc4158415089e 0x139c4188cab086a 0x16e466d4c6b906e 0x2a0c31588430bd2) (w 0x1cb44a387cd057a 0x32ac63588410986 0x10542738831106e 0x21145f8826f1056))))) (q (q (q (q (w 0x193c66c4c6b9726 0x336627388310ca2 0x1d2c29383610a91 0xaec28086a90e86) (w 0x98431381bd056a 0x1cb449389470c16 0x17ac261892b0e5e 0x20fc1ea86c48e97)) (q (w 0x194c2ec88351066 0x1d2a2ecc44f08aa 0x210432a85671956 0x31ac66c88430bb2) (w 0x20ec3f68b93108a 0x10542738831106e 0x9be21a826f1056 0x16a431084d5083d))) (q (q (w 0x105611b823b0b46 0x16e410f88331376 0x11cc656884315ea 0x9be5f8883704de) (w 0x9be1378b151051 0x10d627784eb09e1 0x244c29f8a871685 0x176626884d889cf)) (q (w 0x19aa32ac6470bbd 0x7b43ae46c589a2 0x1d761fc843e8e97 0x2c605c80b10e11) (w 0x84c2e38b971769 0x2c5632685de95eb 0x15d25a1c3c10ac1 0xc5c2154b93855a)))) (q (q (q (w 0x2e765ce8b56972f 0x5d25f8c16b0ab2 0x2a042634c6b8096 0x186c23985e919b3) (w 0x170c268843499b7 0x339e2a0862699bb 0xeca0e1c1c305c9 0x24842a08315075e)) (q (w 0x256c58a43af928e 0x105a679c5af0a52 0x112c2f14cff87f2 0x342632486389a0b) (w 0x5d2685c2c513f5 0x342c5584d0d83c6 0x484091824a9a17 0x344e5a785d69a23))) (q (q (w 0x1d5a68aca1b0bad 0x13442d54d179246 0x105c019841a9a33 0x45a68ec5b11a37) (w 0x12ac3bf868b057a 0x227c65888a3124a 0x2f43e98889198e 0x3c4431844f087a)) (q (w 0x45e2e2846d08de 0x303a68fc47f17d5 0x348611b823b042e 0x1772691c08705cd) (w 0x3243e94d2588ae 0xbb41758d278852 0x34ae4908d269a53 0x16c44408d1f0e1a)))))) (q (q (q (q (q (w 0xbac548889f0bbe 0x218c08b888505da 0x29e432488a29a5b 0xbac68f870d1242) (w 0x34746914d2f85da 0x11bc22a85b10836 0x14f466e4d1d88ce 0x1df4446862d1a63)) (q (w 0x193c44f4d3389ce 0x22146968d2f1a6b 0x222408b8d1d1102 0x278632789e09a5b) (w 0x2124697caf90f5d 0x261c68f889f13c2 0x22044448a790e32 0x16342e088a31a3a))) (q (q (w 0xbac08b88851a5a 0x45e233847105da 0x2a3c238c9ff0451 0x154c31d49e1814a) (w 0x112469388849a3b 0x248411480990836 0x175c3b187570cde 0x99c10582ed05d6)) (q (w 0x34b605a8d229a4f 0x34de3ab892114f1 0x1ebc4f08d271101 0x99c10582ed051a) (w 0x175c69b888493c3 0xbac696841b0892 0x2a3c3d74d2785da 0x22042eb8759130e)))) (q (q (q (w 0x27844b488a31a4e 0x119c23782ed04ce 0x52c17349e1913e 0x349e11d8237042e) (w 0x2b469bc0b305cd 0x278442482a91a4e 0xbb450e49e1913e 0x2943d74a1d85d2)) (q (w 0x212450ec267143a 0x27842db85b91102 0x345468f49e1913e 0x349c2dd88809a4f) (w 0x16f44244d3984ce 0x34ac3ab4d399a72 0x106c22485d7110a 0x99c69388811a5a))) (q (q (w 0x278469c82ed05d6 0x20ba695c46f08ce 0x1dc468182e7010e 0x349c508826904de) (w 0x2262681cd1f08fe 0x121c3e98d3b8192 0x25ac22487af110a 0x34e41768d031102)) (q (w 0x2124237846713c2 0x1d5c2eb49e19a56 0x225a695c74f1a07 0x141c029882d142a) (w 0xba417583450a1a 0x226c4f088889a73 0x21f208bc863022e 0xbac4a649e1860a))))) (q (q (q (q (w 0xc94277494d85da 0x34fe2e485571a7b 0x18d26a0c141046d 0x29e26a1c5c90a96) (w 0x351617682eb1a26 0x13c26a3c5cf1811 0x25b45f54187830e 0x3c1734d49929a)) (q (w 0x35243e94d4b8032 0x353e05282289a9b 0x1e326a8c5bd105d 0x34e669c8d5387ae) (w 0x3f42dc82a30475 0x124e04980870926 0x1d646aac2670bad 0x22042398beb130e))) (q (q (w 0x124c6aa88489aaf 0x11cc5f589870eb2 0x9fc07f44939102 0x3fc0a5823681ff) (w 0x355c42480b317d7 0xb9a249c49305ce 0x3f25f5cd2d17d6 0x24c11d8d5784fe)) (q (w 0x24e69685bf17d6 0x11244448d3b1109 0x228a5f5c47305da 0x131c24c84ab1286) (w 0x35662eb8761132e 0x356e44284a51325 0xbac5f588891ab2 0x2543e9847305da)))) (q (q (q (w 0x2fae4248267011a 0x3ea6accd130851 0x45c249809317d6 0x173c21f409390c6) (w 0xc9c2688c5c8927 0x71c0a64beb8b9e 0x1d9618287649abb 0x11246afcd291109)) (q (w 0x1eba6b0c7571242 0x31dc4448d638902 0x261c6b08d659102 0x24846944d618eb2) (w 0x23407d4d678eae 0x16ec20d4d6981de 0x34b46b3888507f2 0x35b603180ee9ad7))) (q (q (w 0x35a26b0cd611ad5 0x120463b4d6980c6 0x267e2e7899e9ad7 0x1d644c38d611ac9) (w 0x225a049c09310c6 0x24c2eb4d61840a 0x35be04c897a8127 0x3fa043c0871a6d)) (q (w 0x3fe6a085bd105e 0x34de3e9847f1a91 0xb9a043c08701fd 0x8ec11b8217027e) (w 0x99c043884881ff 0x218c049826904de 0xaac30d4087822e 0x14dc2da85f50127)))))))) (q (q (q (q (q (q (q (w 0x1c863d887209ae3 0x2214386892115b5 0xbb4175844f080e 0x17a43a747b185d2) (w 0x3ea6b9c2ef05da 0x11542f34d75822e 0x10f41dd843e9aef 0x35ee3278d769af3)) (q (w 0x10a26bec39b0922 0x186a6bfc2ed05d6 0x16b4327861d1afa 0x10fc1dd84be9afb) (w 0x2a463278a909b03 0x16b46474d838b2e 0x11546634d858c9e 0x355c6c18d7c9b0f))) (q (q (w 0x355e043889b022e 0x35f620d83950839 0x3ea60ccc190835 0x34b422a8c19012a) (w 0x21c44d81170b62 0x113c4a14d2d9aae 0x348a6c4c4b91b07 0xa342d9823b155e)) (q (w 0x824105860b1092 0x1c34508874f0ee2 0x11fc17782ed1a3e 0x2abe6c488a30bd6) (w 0x1f4a046c08d1ae9 0x2345574d23924a 0x34b4440888910c6 0x21c44d8d57113e)))) (q (q (q (w 0x2abe20080fa811b 0x2aba684c2831a11 0x236442808d022e 0x3422557c0951b05) (w 0x19242ee4d098512 0x34262e28d088bbb 0x34240808c8b155d 0x22143e989251146)) (q (w 0x222468f870d128e 0x32c2080c881113e 0x40425f8aaf889e 0x16cc11d4101910a) (w 0x218c04681009917 0x34b4043889b022e 0x16bc32a40879aae 0x220469b8086811b))) (q (q (w 0x227c43188891a5a 0xa0c31c40879aae 0x82c2c541018512 0x45e2f582ef05da) (w 0xa2621c804d0879 0x10ea684c46d01f5 0x164c2f14d2d865e 0x34de2e2844f0512)) (q (w 0x34dc236801101f5 0xf042b14d37810e 0x355e27a84ef02da 0x13726bac52909b1) (w 0x12c21f4d838622 0x192408080f89b13 0x3e62e180870022 0x2a5c080c96d1a3d))))) (q (q (q (q (w 0x16c42d68881113e 0x12642ee896d85d6 0x34dc442888901f2 0x25b42f140f98b86) (w 0x228c44485c30946 0x362e58888888bbb 0x34dc44280f90bb9 0x1776324876a81f3)) (q (w 0x29e454381171a69 0xbb417585dd1146 0x218c69b876b110a 0x20b40b3895c822f) (w 0x25761a2850b00a6 0x1bd4329889707aa 0xbb41758a790e3a 0xbac4ae4d8d85d2))) (q (q (w 0x1154440495d85d2 0x257437889871a3e 0x190444b889f07aa 0x21246c688a30c8e) (w 0x34dc3b58885022e 0x227a08bc0f9010e 0x115c43e41018202 0x3e644480f9022e)) (q (w 0x45e31a8b390c71 0x3582320c30509ad 0xa0c17246f189fa 0x57c09e81af04fe) (w 0x22443fd81910326 0x354c1a280530de2 0x20b4694871d0dea 0xbac580887d0a0a)))) (q (q (q (w 0x34dc442808705d2 0x222407c888d10c6 0x2c642f58d348507 0x29e452d83458946) (w 0x194c44b86491146 0x8a2378c2ed05d6 0x1bc4141495d8132 0x221407c888d1112)) (q (w 0x192c44b40f99a6e 0x642141c87d0a0e 0x91437f46f180ae 0x30042f582610bae) (w 0x2a1c3ab877d0a0e 0x128c53c87191242 0xbac43e82831146 0x2202122c2ef05da))) (q (q (w 0x359c2eb428392f6 0x6bc143823894b7 0x64c51981e305be 0x21240a085bd031e) (w 0x296c1348267105a 0x91444887fb00b2 0x218c07c889b010e 0xa1e2dd8b94848b)) (q (w 0x26aa16fc4ab0fa5 0xfe42228b398b6e 0x345e68b85d6972b 0x10ea694c587049a) (w 0xca42268d359a12 0x35c008850710fa 0x441948d349a6f 0x180c69b8c009a6b)))))) (q (q (q (q (q (w 0x82c1338d2a9aa7 0x3ea695c2ef05da 0xfe4224896b08ce 0x1c344a38d2292d7) (w 0x21244b588811a3e 0x354c44f85eb1a56 0x228c442889b0022 0x34d606b8d349a47)) (q (w 0x250a6a9c2990451 0x34261fc84491a12 0x348c3258d37112d 0x226c0438245110a) (w 0x2e42122c86301f2 0x28cc0c882c702be 0x20b44248057040a 0x1fec693826904ce))) (q (q (w 0x16e45c94b919122 0x22443fd82671092 0x35864c38d649a47 0x348c2eb8d658eb2) (w 0x34dc44b8b91113e 0x22025c8c4050b96 0x35c0088b911a12 0x186413f8b3a9723)) (q (w 0x141c44b85290c36 0x227c2db8d3510fa 0x212469585e90bd6 0x228c008844912d6) (w 0x15c50a427f9722 0x9a4133882d1092 0x225c6b2896b8bae 0x226c043827f1a6e)))) (q (q (q (w 0x21e122886301f2 0x22143e98d631a91 0x9fe10286f0848b 0x35a423784670835) (w 0x34e443e4a1588a6 0x2dc2df8a151677 0x9a4133826f1092 0x248437a87570bae)) (q (w 0x22043e9894d0e3a 0x226c0438885048a 0x18ea043c86301f2 0xcac1ad40f98aa2) (w 0x1bd62da8932848b 0xcac268816716d9 0x165c2d082888e3b 0x26405b82829267))) (q (q (w 0x253610582288507 0x285610582671aa5 0x160a043c0871111 0x26450f4b6d840a) (w 0x2dc1828418943f 0x85c20080969723 0x3132684c0d3015a 0x546a54d238bf2)) (q (w 0x30f62948c3c9a6b 0x15fa69ac8911a69 0x35c6964d3783ca 0x35260e5853a9a5b) (w 0x13726a5c3fd050d 0x16d45ae4d5389a2 0x358e283889716bb 0x35961db83b90c75))))) (q (q (q (q (w 0xe4c20b85a10c31 0xd5a6b4c5b7071e 0x16cc2f04d8d80be 0x36460e4853a9b1f) (w 0x22326c9c3ff0511 0x21f42ef85c309fa 0x12943e94d959602 0x2c0c442896d1b2f)) (q (w 0x22324b6c8891b2a 0x1df41a286271a62 0xbb41758425150e 0x228c2f588890946) (w 0x25b4327889f0c92 0x21f45438d32868b 0xbb41758457084a 0x13f443e496d8946))) (q (q (w 0x28162e28a049607 0x267a1a2c345110a 0x25e43164d338802 0x36563298b0092f3) (w 0x36661a28c9f112d 0x225c6cdc6530e2d 0x11cc3d84d9d868a 0x261c68f889f19e6)) (q (w 0x17044518a790e32 0x221444086531b3a 0xbac6cc844f08aa 0xd1444b888905da) (w 0x1ec61ee8580868b 0x160c68fc3b90af5 0x367633c86cc9b33 0x132a6cfc45318b5)))) (q (q (q (w 0x1641ad4da18932 0x2d40578da386e2 0x21f41918305050e 0xd1444d87fb0a0e) (w 0xd526d2c3f90892 0x369e19183dd060a 0x15ea6d4c12f09b5 0x2e640fe8dab8aaa)) (q (w 0x82c6b98c0116ba 0x14a430188910ff6 0x226c2eb8757112e 0x21226d6c863068a) (w 0x1d8437b8dad1a72 0xd1444d88890bae 0x225c2248da710fa 0x123c2468d351b4a))) (q (q (w 0x226c52d88629a73 0x34e44428a5b868a 0x7e40af81909a73 0x4e402b81af1b4b) (w 0x8ec11b80ff042a 0x20b442480b70552 0x1fec69c826904ce 0x218c1a2889b1122)) (q (w 0x34c17340ff8b6e 0xca41734d3981ae 0x21c69c843f012e 0x36be26388889b5b) (w 0x175c3b0899708e6 0x29426d8c3451136 0x10f469c8a51816a 0x16ec22483f90b96))))))) (q (q (q (q (q (q (w 0x24846d884991abe 0x17ac45185d70eae 0x218c1a2889b1a56 0xb9a6d8c0ff113e) (w 0x26bc1734db380b2 0xf5c43e89511a72 0xfe468484cd0f1a 0x36bc24c8889010e)) (q (w 0x226c2eb8761132e 0xff43334951868a 0x24844a88d5e8ccf 0xd1444d85d70eae) (w 0x114c59d495190c6 0x1bdc6d8884912a2 0x11cc44485d70ec2 0xb9a37bc3451136))) (q (q (w 0x22124a8c05700ba 0x3bc22487d30192 0x218c1338849016e 0x2cee05e83451136) (w 0x2f459d866712a1 0x2dc134882d010e 0x226c43182671092 0x12942634667868a)) (q (w 0x35fc49087d30e5a 0x22240438d09110a 0x2b146d282e6810f 0x1fec11e823b027e) (w 0x1d5259dc9511122 0x10e23aac8910846 0x12541b984610672 0x2b140b085a91afa)))) (q (q (q (w 0x348462d82dd0316 0x2dcc06b8d39181e 0x16743aa88850892 0x3fc44887fb1676) (w 0x21c4a885bf016e 0x11cc13388490cce 0x226c37b8269105a 0x1f4a07fc863068a)) (q (w 0x3fc07784491ab6 0x2dc333808712a2 0x9a4133882d1092 0x222417682eb0dee) (w 0x11cc43183451136 0x3fe6b2857e810f 0xb1c5e38d4d1109 0x124403184611466))) (q (q (w 0x2fb46b1839b10fa 0x20b444887fb0c8a 0x212415485b904d2 0x261c3ac85d704ce) (w 0xba41768473080e 0x226c43180871102 0xb7c2634667868a 0x11cc20389870e5e)) (q (w 0x21c44082e905da 0xb7e33388a31112 0x9a441681410471 0x99c42482a90b72) (w 0x101c4c387590bae 0x220417482ed08e6 0xd1444d8863010e 0x199c2d182de8ccf))))) (q (q (q (q (w 0x63a043c087092e 0x13ec0a0888d02ce 0x261c3ac896b112e 0x22044a882e7080e) (w 0xbb405b80ad0166 0xd1444d886305d2 0x1ebc2438d4105bf 0x2542333c89f1112)) (q (w 0x5042de8193105e 0x1d560b08a428def 0x1ebc24382df0ded 0x1fec3338ac503f2) (w 0xb7e44f88891122 0x2204333c4531721 0x9a42868d2710fa 0x226c44482df105a))) (q (q (w 0x227c0438863068a 0xc1c2ca8dac85bf 0xfe404384190836 0x175c6b388848def) (w 0x349c44084490fa7 0x218c16f884904ce 0xd1444d8889113e 0xac4325863692d7)) (q (w 0x152c278814f14fe 0x13444518ab50b92 0x22342f485eb0ec6 0x140469585d7112e) (w 0xb7c42482670a0e 0xd1444d889f10c6 0x34e450382e69677 0x25ac37b80b5015e)))) (q (q (q (w 0x22041fc8b3b10fa 0xb7c42482671a4e 0x226c444889f10c6 0xc1420b46f7868a) (w 0x21c1fc86f70b1a 0x21241338d271102 0x222444f886305be 0x21f44b583451136)) (q (w 0x212413387d31676 0x218c1a2889b05be 0x1bde6b5888085bf 0x128c17482eb0505) (w 0x212416f89731146 0xd1444d886304ce 0xaa46a08889010e 0x9a4133882d1092))) (q (q (w 0x226c16f886314b6 0x286c63b4283868a 0x222420284810bae 0x27b23e9c3451136) (w 0x21224b5c0b70892 0x218c1338c01139a 0x180c04383451136 0x273616f88970a52)) (q (w 0x25ac44087d30f5d 0x16d41418885010e 0x18624f6c9cd05be 0x21241058d731802) (w 0x226c2eb875713da 0x180c0438863068a 0xb7c44b85290b6a 0xc1467f49cd939a)))))) (q (q (q (q (w 0x27b450e888093db 0x2734283887d089a 0x16d41a2889b10c6 0x21c141888505be) (w 0x5045b584dc940f 0x1ebc3e9826904e2 0x11344f688810552 0x218c4e6850710fa)) (q (w 0xb7c2da83451136 0x21240438283110a 0x13ec4464087940e 0x21c1848d39133e) (w 0x2734283887d089a 0xa0c44283451136 0x164630843a810f 0x34e41738c1b1a6a))) (q (q (w 0x22443fd83090606 0x2734283887d089a 0xffc20083451136 0x9c61418885010e) (w 0xc8c1ad805f1b65 0x9c426b85351a6a 0x21c2d2840107fe 0x2734283887d089a)) (q (w 0xb7c14188850b6a 0x368a043c3451136 0x1fec60d8d35164a 0x1d4a138c0871122) (w 0xa0e06c899f00c6 0xd7a16fc5af1629 0x261c39782831872 0x1ebc4408481081a)))) (q (q (q (w 0x86c04b8099015e 0x126423682e71112 0x9c41ff843d185a 0x3642e982e905da) (w 0x212c25f4097810e 0x22443fd8753027a 0x174c21e836d06d2 0x86c200808701b2)) (q (w 0xca419384db05ce 0x21c1af835b0726 0x267c3a94097812e 0x164173821b0802) (w 0x21c06c809700c6 0x9c61ff843c812f 0xe4c4d48d350932 0x1ebc44084db0902))) (q (q (w 0x3bc04c80b50062 0xd6c1e283b51112 0xba404b805f06be 0x25e04385d301b2) (w 0x97c12c821913f5 0x20b40b2818f0322 0x2244280850d111a 0x169426b4283810e)) (w 0x226c06c82828fa7 0x21f404385d30e66 0x863812e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,80273342496796),(20,103366240837765),(56,3189150858733424164177580376735060671508693009),(65,129660319644891343849947155),(67,1491011),(70,140204444664049),(73,9445872513900345131181),(75,972895730502500419),(88,7859128219301800099880),(102,14462490564662384541702),(111,963869838073323654),(124,9445881516150320914622),(127,633902378027517763353822347440),(128,1544873217163436099),(137,309516142871316460355549650973),(139,633902378359595187678180262094),(154,1315075283132653572),(155,1315079681447600132),(166,810742502202318980),(173,10847144907794660253702),(184,819750800968704134),(185,1035927981531660455),(186,1035923583082487942),(187,1035927981531652230),(195,74357719596934550607175845),(206,14794766160564486242338),(217,1711436584051941421),(218,9076838533990817800342),(225,1153051809486962861),(232,115463853326510728799461423),(234,2271892346101135253292025345753104),(240,128452426897000134244352014),(270,76473634987712128721838227),(283,103366241058964),(288,1107989974220185750),(290,8523368650087397916807),(291,2576175533993502994310541227778101),(299,77077913371529712034717864),(300,104465886920854),(304,1720444885033271358),(311,11274756136),(312,9076798003793396162710),(317,124826092160020613624643610),(319,132502493905031),(321,9076473698984116428867),(323,972894631594893460),(324,9076798002144061571207),(342,633902378470253130821148254370),(343,138551150149807),(355,1148546560659128482),(367,139104933036273),(371,80273342496835),(376,887298196832829572),(377,896305396087570564),(378,950348591616016516),(379,124804368744580),(383,1459208065542299652),(392,954875284611965060),(400,12027736546106405347334),(410,1035945575865450695),(411,963883583378350214),(412,1035941177416278150),(413,1035945575865442438),(418,2039875),(435,15053020595190753755202),(437,923326993851793540),(440,932334193106534532),(443,986377388634980484),(445,119860593524899),(471,1022576860013884418400430186569),(472,1153054008510218409),(473,124825649582289029129879566),(507,14757800630218742456338),(513,981902380739747986),(522,76473561092642294189170836),(524,990910679573102740),(528,77380587570808037050065044),(538,9187586565073077551201),(541,999917878962077846),(544,135802303979668),(547,16711868629),(559,126941712488478997090025498),(568,12580949705037439189012),(585,8523368657784919343254),(587,16913244372),(615,224307217981506),(617,954855486489600040),(621,15839297700),(624,28318010464897041616727438137182326103083518574596),(627,314470925933343368481962795070),(629,1121523314164293729),(650,1040442026653720711),(651,210015244607582),(659,1639371844329504812),(669,1135039063399170220),(676,13503521126143398363182),(687,1144046262788341966),(688,1080995317645164718),(689,1144046262788145326),(690,1144045712428351662),(698,5192928284428498160191071216713890),(699,636377351706853698213279768712),(709,1927607717301207090),(748,134156258173092),(750,17114800359),(754,1148554810150936802),(755,17181909208),(767,74357940935341591244529842),(768,1144052860663316666),(783,1153060608667254972),(785,9408812373322977894598),(797,1153061708313116862),(798,1035927976699158551),(800,1099008066618826953),(810,1148554810687914225),(811,14351864145614343290884),(812,1585320401457291293),(813,14499438098204019703812),(814,14647012050793696116740),(815,37782326446705681700921364),(816,14352044302795457003554),(817,14942159955973048942596),(818,15089733908562725355524),(819,120960574890165),(820,126035128795207673676472340),(821,136905037201604),(822,11400650838089163833364),(823,3547445),(824,15237262836703147900950),(825,3547409),(826,14499618255385133416482),(828,3252501),(830,81919253839900),(832,3318043),(833,9408893424920318804130),(834,3514653),(835,3547421),(836,3383583),(837,3547423),(838,1108016365720461478),(839,3219749),(840,3252517),(842,3350821),(844,3252519),(846,3547433),(847,1040453574143418569),(848,14942340130748496445506),(849,14610298719827390726178),(850,14647120165776485146642),(851,74357940975871238910394519),(852,15089914065743839068194),(853,126035018123768025208995866),(855,4612235510914549776413),(856,227806659853984634505198206984),(858,1098981675453817005),(859,9076770979996205047831),(861,3137847),(863,1080917242319282206),(865,3252537),(866,136905037242564),(867,1099010815397634221),(868,129661795582611912733114394),(869,14314948152665208881180),(872,3350845),(873,3187007),(878,129202415255684),(879,3252549),(881,3219781),(882,3252551),(883,33853944681730844303654916),(885,218259904028738),(886,3285319),(888,96768366002311),(889,3449161),(890,1153060609606951132),(891,1531340428048621597),(892,3318097),(893,2271904730338006202848682145497134),(894,14610298737421724516418),(895,1878068121400131634),(896,3318111),(897,80273342496803),(898,9408979023553701462238),(899,80273342496875),(900,756685010740740136),(901,900800198816596040),(903,14020088513048594579485),(904,99517748904069),(905,38386973855493776128655380),(907,17181909238),(909,1080981564085051433),(910,1148544912062750855),(911,136905708208309),(912,12654745688531666354198),(913,954843394345042004),(914,1134987379439861884),(915,1143994578694602878),(916,1080944183911415920),(917,963850593599782998),(921,16712122584),(922,819735405523927094),(924,1035908187637710950),(925,80273342496864),(927,3285357),(932,810728206269186100),(933,1108016912255041711),(934,80273342496784),(935,1860053722890649650),(936,8634116662475879710870),(937,69521204589670400959856808),(938,1085494515534733448),(941,3121529),(942,9076770979996407218326),(946,940899719710366487994025615420),(947,1117012568181407864),(949,17181909223),(950,887309742778802308),(954,4686035998008270356542),(955,1116993323036344440),(962,1040455772025577638),(967,1040455772025577641),(984,9445818464105263603888),(1001,134156258009284),(1002,80273342496798),(1020,14130485214428430483478),(1022,38388007003766291043885087),(1035,93696437038111870624899103),(1047,1098977826223325331),(1061,77077654900915705845399702),(1073,972895730166464579),(1074,28413151353713248679747604),(1087,959359089606967336),(1089,9445881516151260635312),(1091,8052963392049551181626759792738308),(1093,65289410674555409059086468),(1095,9002826357370692731013),(1097,63777589254200074196631684),(1098,77077913385045456571408520),(1100,3579082729299630088214),(1102,1116972980930379896),(1104,824257697989820468),(1106,633902378027486212865582768290),(1161,12618036868861838114889),(1162,12618036870511105556559),(1163,1080990366620917814),(1164,14093884498192558907423),(1165,1540282755446382614),(1166,114860497212360430753292365),(1167,1720444882952806462),(1168,3383639),(1169,3383607),(1170,14093884498192760234015),(1171,3416445),(1172,1715924790651093072),(1173,37783433354953239219109968),(1174,4612235516962065334364),(1175,130857387319462),(1176,1153061708313116883),(1177,1130525566757953671),(1178,9445872508950932054229),(1179,103670074928321627548999702),(1180,1540282755446104086),(1181,11437260579666835972118),(1182,93694961032856553415680031),(1183,9445881522748330311893),(1184,1531274456680013844),(1185,9408839395470833500310),(1186,134155586871460),(1187,3383679),(1188,38388006895683748747452445),(1189,314474552120465855868293079069),(1190,11363464596172743024660),(1191,73752444949314405024301189),(1192,92918531563587),(1193,1067452076055724084),(1194,1067469668241768532),(1195,134702322122872),(1196,141303955292256),(1197,9445872512251077689564),(1198,11363865418738669363250),(1199,8006697641899207491636),(1200,136903760969800),(1201,119305065365576),(1202,119305065463880),(1203,977380080823631924),(1204,1148557009576755388),(1205,1098999269787607221),(1206,616559728475815425344763617342),(1207,227799103071384261606796066828),(1208,141303955308668),(1209,140204712886453),(1210,2892119),(1211,3137889),(1212,4685968444013859700798),(1213,3468379745758919294996),(1214,3121461),(1215,119303454769224),(1216,141295700902008),(1217,36572293687334791633207316),(1218,959370086871089300),(1219,3416405),(1220,2892117),(1221,1855536379099578448),(1222,1139544862318411972),(1223,1544788004811014224),(1224,11363739315200122454036),(1225,3579091739247999860806),(1226,9076838540038265970854),(1227,3514721),(1228,1932097572764876880),(1229,1724931989905834064),(1230,1873550777609060432),(1231,8523368657784919367830),(1232,3449173),(1233,1720444884026638419),(1234,7933005284632488460420),(1235,1535780805556273232),(1236,29319919527918515213860884),(1237,76473561074627897156280521),(1238,9445881522748867313852),(1239,8191327264457543041159),(1240,977381180335259702),(1241,8633913993345218453666),(1242,977380083239551028),(1243,11437233557518980341775),(1244,136905774579798),(1245,756686656652083240),(1246,900801844728102964),(1247,136905640345652),(1248,819737051435286580),(1249,136905573990583),(1250,1116974629257904180),(1251,1153060609002799292),(1252,1153060608666992819),(1253,139104663568468),(1255,1143996227424780340),(1256,1080945831702069300),(1257,23690420280),(1258,2150158270771006118241827568320546),(1259,139104663568436),(1260,9076622340864785694855),(1261,1153058408301519029),(1262,9445881516151260184751),(1263,9445881522748665495727),(1264,117111209394243),(1265,1153060609606779061),(1266,9076901584935490994326),(1267,3088693),(1268,20737630264),(1269,544965795038658580),(1270,9003002018649968648393),(1271,1148522370866495638),(1272,855784545856962695),(1273,5192923329947815094563755007525026),(1274,1108020210789826710),(1275,1098981675453816980),(1276,972890232944377992),(1277,1053947328648847525),(1278,3416373),(1279,2793781),(1280,12580931688989460824084),(1281,119305065381960),(1282,2040023),(1284,571989054014909715107240132740),(1285,855784546259771542),(1286,1107986125795221654),(1287,3579082728199984545812),(1288,3514709),(1289,132502493888648),(1290,93091900341310668878880788),(1291,11342733448),(1292,3449209),(1295,5497674717354818830392),(1296,1720444883154198590),(1297,116010759012502),(1298,1153060609002946736),(1299,14905446625006743552034),(1300,140204444647640),(1301,1143997327339405366),(1302,1144045712428294318),(1303,9445872513899808129203),(1304,1085462629294833800),(1305,99517413531784),(1306,115465033918152339079282710),(1307,4685909891720206073878),(1308,9076870067985174683817),(1309,85838345315539249942134796),(1310,968374537145335958),(1311,3579091739247865643028),(1312,124259109773476),(1313,132502493905032),(1314,1040445326731427912),(1315,1697925787183448124),(1316,309521885637763895933809229853),(1317,14020088513049399885853),(1318,16712122581),(1319,1711489362825265212),(1320,1098997070630109317),(1321,1157562007659987028),(1322,75566940623001156505264311),(1323,139103388934308),(1324,3449175),(1326,1724930340168548422),(1327,9445881522749001547998),(1328,314474552489270129104999727135),(1329,14020088513050473570349),(1330,2150145892881844370974053398265860),(1331,76171329727822176865321156),(1332,9298240007366002417800),(1333,9335106447525834768546),(1334,1878069772278267964),(1335,4612235510914550038588),(1336,4612235510914415722556),(1337,11363464596172743024676),(1338,262470492037476336092465086468),(1339,1121496924677243028),(1340,12618144956902162448454),(1341,140750106255527),(1342,1139544861311606980),(1343,11437260579666835972134),(1344,1589840495638200382),(1345,38388006895682650443800607),(1346,529876724821038440307671826487),(1347,3514711),(1348,215426352397754669868924583958),(1349,8633900483645847994530),(1350,1711437685778645084),(1351,12544222866021097578525),(1352,16980582646),(1353,4612172460519632535612),(1354,187473242865756),(1355,1540282755446382662),(1356,1585329197751697481),(1357,77380144857956366622785709),(1358,4685909894469455069254),(1359,4612235505416387600413),(1360,1148555905367113890),(1361,1585329197751713809),(1362,140754200477877),(1363,3121493),(1364,77380144857966262697427144),(1365,9076798002144061595798),(1366,14020088513049064480837),(1367,17114800343),(1368,1098981675453816996),(1369,4949487369053198098334472266375318),(1370,3547447),(1371,70730683680981960566825122),(1372,9445881522749001416894),(1373,37783433282889047305846804),(1374,37783433354950489835978772),(1375,1711436585126035539),(1376,114860497212369227316109332),(1377,8523296573793340145704),(1378,1053946228801650850),(1379,1711436584052219964),(1380,15385147558010427047996),(1381,1098977826827509908),(1382,109958746873937),(1383,124259109470341),(1384,1720444882952634419),(1385,1153061708783009975),(1386,193529012559964),(1387,1531332181376016466),(1388,9445881522749001547966),(1389,12618144956902162473030),(1390,819708464737198134),(1391,11437233557519181594646),(1392,9002984002601855647837),(1393,3579091736498750930966),(1394,972894631594852533),(1395,38388006873161902185701407),(1396,1878069772278399068),(1397,940927521757099717952000139284),(1398,9002984003701568995476),(1399,9371909852130196578344),(1400,75566940623001156706558099),(1401,226505905651792),(1402,1121500773102297223),(1403,139104933019879),(1404,38386973832974677473402909),(1405,102767992384756315276853301),(1406,136905708437719),(1407,1121531559225753652),(1408,17181909193),(1409,109958746923075),(1410,4612068855185597153309),(1411,1153054011731583152),(1412,309512818251412942844479176724),(1413,116556621946973),(1414,4612235510914549719069),(1415,16711999701),(1416,314474552673922235021151223861),(1417,16711999703),(1418,1139547611433173233),(1419,12544348967910376710164),(1420,14093884496544566927454),(1421,12544348966810663755796),(1422,25942836127355921462632720756362311845709443399697),(1423,135255433986214),(1424,136904701427878),(1425,77077839598069161934553250),(1426,972895730301067411),(1427,3468402264857574031380),(1428,103915996954748),(1429,1099008066618425413),(1430,1107994922022486151),(1431,614092010897345138692159750264),(1432,1144046262788087982),(1433,2576140873485644109582156943425570),(1434,135255904018598),(1435,954832945628569655),(1436,9335025395928628043977),(1438,31133234447846165530722324),(1439,14093884498192089145375),(1440,14429905059),(1441,1080995317645303982),(1442,9076838540034976899143),(1443,16711999704),(1444,1107989974220161047),(1445,841876607301413200737071677508),(1446,1040435979809603759),(1447,3088727),(1448,8633936514641890214050),(1449,70729207927950213058437282),(1450,4686035992510107934751),(1451,140200014921894),(1452,1108012517093662791),(1453,126457259958313),(1454,1153060609606951100),(1455,8855473099851636269140),(1456,1035945576267300947),(1457,1117021912418426921),(1458,102767844923409111796326482),(1459,1108012517093875847),(1460,188188649182078803550041849860),(1461,124807187701924),(1462,1153054011597389993),(1463,1099008064068427940),(1464,124806717800596),(1465,118211795779765),(1466,77380661420849018577494191),(1467,1148548762367180966),(1468,127008023036070),(1469,1040432131183132807),(1470,1080963973643952151),(1471,74958086852117661016039479),(1472,42540468498609103542788855944636022918),(1473,1040435979809628310),(1474,8523368653936024158343),(1475,117659959222405),(1476,74357940935336641697374386),(1477,77077654900917355112841366),(1478,1724930340168548374),(1479,140200014946454),(1481,5192928284428498160191071216640162),(1482,1139528917520589001),(1483,12618036868861838041110),(1484,1139539361270186146),(1485,12544348966810663952413),(1486,77380661402830222021550246),(1487,135255904018630),(1488,73752444949314401467441285),(1489,4686035992510107918365),(1490,1116992775226073129),(1491,1116992766971650089),(1492,77078097884013042943230114),(1493,9445881521099733975103),(1494,131954818097193),(1495,1135007169977704471),(1496,1130537662727880868),(1497,14093884498192089202719),(1498,1121500773102297238),(1499,140754199961781),(1500,9261373529272213880982),(1501,1585320401255964703),(1502,12544276913065118244884),(1503,572010485097603134),(1504,11437260579666835718163),(1505,1585336894333083677),(1506,14093884489946423025695),(1508,38386973864503724162400276),(1509,77078171589914098054824056),(1510,5192928284428571947153069450952824),(1511,77380587633871627382005948),(1512,5192928284428571947151971013066872),(1513,633890286592349050706877874230),(1514,9076798002144061571095),(1515,93693817303195486557224967),(1516,1144034165945630846),(1517,1148557009710989502),(1518,14093884496543291498527),(1519,208924121587772),(1520,311992928758700115104102629406),(1521,208915598762076),(1522,9003002018100078518420),(1523,1711436584052031547),(1524,1711436584052023325),(1525,8523364146486831284358),(1526,1148557009576886460),(1527,9408979020803647135934),(1528,77380661402826373730853039),(1529,9408924967160140701858),(1530,103915996545052),(1531,139100503318676),(1532,9445881516150924902576),(1533,1153061709319864501),(1534,139100503318692),(1535,1157525168114761782),(1537,141295700902000),(1538,9445881516150925017278),(1539,134702322122836),(1540,9076870067985174945993),(1541,9408924972110828986569),(1542,14094897809210108289103),(1543,108312969494662),(1544,968378385771700374),(1545,7969952822025367494803),(1546,1720480069539807326),(1547,14610325770565971460142),(1548,76171329628733088586154132),(1549,579421832775745762476176982148),(1550,277331515939624790701357154348),(1551,277331515939624790701357154365),(1552,15053047628335000698926),(1553,633902378359595186578936660130),(1554,9076883578784056795311),(1555,1148557009375109293),(1556,981902380337037398),(1557,1153024870982221999),(1558,7969961829224622252167),(1559,1531274456948449348),(1560,9408924973760431661218),(1561,9445881516150924878000),(1562,77078097884013043547480226),(1563,1000293939048353528887267131426),(1564,1585381974309847132),(1565,9150670547930928717944),(1566,9445872510601608528059),(1567,1144052852139499615),(1568,77380587633871627650302125),(1569,4686035998008270356540),(1570,4686035998008135876639),(1571,70730204155725630730969234),(1572,122408425186410819356295234),(1573,119688342092277903713206338),(1574,1085496165540438178),(1575,1153056760309465214),(1576,134153036538019),(1577,1130537659036631188),(1578,92365352788008),(1579,9297978721614351212598),(1580,8855419053362740494448),(1582,74357461319984127709347974),(1583,8855410046163284967560),(1585,972891882211819653),(1586,1711471770639106140),(1587,5192928284428498142170624588177614),(1588,1144052860663341242),(1589,1035923583082487959),(1590,968389929234120836),(1591,4686022494356415168604),(1592,1720444885033402462),(1593,77380661420849022000152751),(1594,9445881522748665798861),(1596,12101960372664677203976),(1597,56494461720633270579879148039428415549),(1598,1585320400517718047),(1599,9076653868811560542377),(1600,1711498158918041660),(1601,77078097784923955066978502),(1602,9408947495606859612358),(1603,1076486768202145926),(1604,122608969900183),(1605,1121499673456427156),(1606,1153058410315284695),(1607,140754200461527),(1608,756658070088245288),(1609,1121515615501860904),(1610,1080956277666422824),(1611,3088737),(1612,207264452165724),(1613,1098995419684708530),(1614,1720444882952634427),(1615,16712081624),(1616,1585320401457192977),(1617,9408924975409900544162),(1618,1153054009718317232),(1619,15975150612950527803412),(1620,15975623494759893843988),(1621,756658069148606504),(1622,756673463385301032),(1623,16711852215),(1624,17114800344),(1625,4686035998008270037021),(1626,9076798002144061571255),(1627,314470925933356883129806602257),(1628,37783433305411993916276796),(1629,309521886228244376420044210193),(1630,38386973864499874327928852),(1631,74356907723996135181942919),(1632,1134999471584419880),(1633,7932856639454627004456),(1634,3579091739247999860758),(1635,139104933036248),(1636,16980582616),(1637,37782510954696409709248534),(1638,38386973864499874328125469),(1639,4612122919274464043068),(1640,207264452165712),(1641,4612122919273994035229),(1642,4686035998005518393373),(1643,756674562896945192),(1644,4686022487209388245054),(1645,42540427918933105754469548990692835390),(1646,136905171460193),(1647,131404995559591),(1648,1724947384947671100),(1649,1148557009711120574),(1650,3579091739247999885334),(1651,14093884496544566853711),(1652,1139547611433148632),(1653,9076770979995400462502),(1654,140204444623064),(1655,3579082729299831414806),(1656,115458614451231731256582184),(1657,1153060609539842268),(1658,7785431311700773118084),(1659,1035950523265114246),(1660,31133418946813199999639574),(1661,4990042280206309504225034221305990),(1662,14093884491596093440062),(1664,12618009843415648559126),(1665,27649843256),(1666,1121531563521794249),(1667,12617996332616766644255),(1668,118209647952019),(1669,73753108933009770930413745),(1670,1035925232349929606),(1671,1035937876733272104),(1672,1396149973103861795),(1673,23019331640),(1674,22885113912),(1675,20871847992),(1676,9224480056519031406770),(1677,9003002018649834406021),(1678,9445881516150320775343),(1679,9445818463005886242992),(1680,9002898420463094104198),(1681,9335183037310359183522),(1682,1153058410315284681),(1683,4612231007314318483512),(1684,4538444011776080535574),(1686,999917878962151559),(1687,38386973832974677473517621),(1688,136904700715105),(1689,8523368657784314970259),(1691,77380144857966262831538351),(1693,3579082729299630284831),(1694,9076870067985174880457),(1695,1148544913740783817),(1696,103366241099924),(1697,9445881521099398504670),(1698,4686017983609290907704),(1699,1071983720075550921),(1700,1135039063399170189),(1701,972894630990479507),(1703,93090424327065744601137181),(1704,99517144924307),(1705,134155922342052),(1706,206716306645045),(1707,628947897750357090497287733383),(1708,4464503924089967542294),(1710,1067452079008948356),(1712,27986133059),(1714,1153061706366836926),(1716,77380587498748243787522253),(1718,972888031773245588),(1719,5497553120164879843396),(1720,140754603188397),(1722,1139544862318411940),(1723,17181909205),(1724,9076770979996205965462),(1725,16980582613),(1726,9002984002601856114836),(1728,628947897123109239697912250518),(1729,73752813879688980986101892),(1730,16980582615),(1731,139104933036245),(1732,74356907868128918665224327),(1733,314474552673877197924359233589),(1734,7969930299079227113605),(1735,1153058410315055285),(1736,1135039063399170237),(1737,9076798003793396162695),(1738,16712081609),(1739,53332690001987),(1740,1153054011597381808),(1741,16712122609),(1742,2597141),(1743,968391031363379333),(1744,193529012559952),(1747,8892303539259311775945),(1748,15839297573),(1749,9445818463005751771311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136c286813d1059 0xb2416281af0a5a 0x273604388910ff6 0x11426e802b05cd) (w 0x9642ca85a70436 0x141c44b89cd04ba 0x273604385d301b2 0x2544503c21b04bd)) (q (w 0x1434446882d02ca 0x218a50dc0870a02 0x226c04b887d139a 0x25e04385d30e66) (w 0x106426b839b0929 0x2dc2d283fb17ee 0x261c37b85bd15ca 0x365c3d784250e32))) (q (q (w 0x221404382ed05d6 0x25ea37bc889012e 0xba417580a51b2e 0x2212431c097110a) (w 0x1eba50ec0971b2e 0x222437b884910c6 0x106423989928def 0x25c44282ed05d6)) (q (w 0x164286887c90c7 0x2d44a882e7105a 0x222450e8863015e 0x21f237bc6f71102) (w 0x132c1e283d706be 0x248439686f70f1a 0xbac4448a1d084a 0x25e04b888505da)))) (q (q (q (w 0x63a37bc5d11119 0x22340a1878d82ca 0x21c2868501105a 0x28760578d4a90c7) (w 0x226c52dc5c70e65 0x32fa04bc087012e 0xb6c12c4b3b81aa 0x2f1e16588a29723)) (q (w 0x177a600c0e7012d 0x1a0c3a84c5b8c92 0x318604388910ff6 0x31de1358b8f1091) (w 0x4f412f859509b9 0x33fe6cb8888997f 0x225c4c6c5b51319 0x21f46938507113e))) (q (q (w 0x25c224844d1102 0x33fc68984249a57 0xbb41758d2b110a 0x318267fc88909a2) (w 0x17446008165197e 0x33fa65fc4d1010e 0x21c65f882d18ee 0x71c26e4c779802)) (q (w 0x226c2d786c518c2 0x31de2688c0118ee 0x1d4444b82b112d9 0x177c21a81c70ae2) (w 0x1b1426e8889110a 0x25c44885af089e 0x134404385d11802 0x20b24b6cc771146))))) (q (q (q (q (w 0x13c444b81650a12 0x18b444f853d0a52 0x128c543877d04c2 0x174417682eb14f2) (w 0xa0a65fc4d1010e 0x2736226887d139a 0x300404b8cbf110a 0x31dc45180870ba2)) (q (w 0xa0a65fc96d1136 0x32fc44442839436 0x300444887510562 0x135c26e81c7010e) (w 0x273404b4a1b89a2 0x226c04385d11802 0x362c442496d92da 0x227c440884912da))) (q (q (w 0x286c2da85bb0b7a 0x31dc45184e305d6 0x14a4321861892db 0x10924e6c5b50bea) (w 0x286e17682eb1b2e 0x286c600cd610e31 0x11342298889110a 0x223404b850110fa)) (q (w 0x40450d4c7792da 0x16bc04385c7162a 0x40458188968203 0x115444488851102) (w 0x31dc44d844f08ae 0x25e04b896d111a 0x290a080c6491661 0x11542f0496d80c6)))) (q (q (q (w 0xb2c12c4a1b8b62 0x2c560b2825e9607 0x31de05b85bf0479 0x3bc60783491649) (w 0x32fe06c85d31676 0x33fe016803301dd 0x174c022804719d5 0x34ae1b684be9a27)) (q (w 0xa0a555c5d31555 0xa0e04385010dee 0x26b237bc0b717ed 0xa0c4f041c38386) (w 0x25c52689e19136 0x34d42e389e09a6b 0x1db24f0c097010e 0x1fec04389e1061e))) (q (q (w 0x115c52d49e1812e 0x8640f681ae9a6b 0x59409e825f04b2 0x34e604388910ff6) (w 0x226c141c28310f9 0x142444b4d4b868a 0x35361a2889b0a96 0x11344cf85a9197d)) (q (w 0x102c53c8099110a 0x1d643ab89871242 0x21c17482ed05d6 0x32fe4f08881012e) (w 0x21242a78b530481 0x175c284826b112e 0x352c6a688a3197e 0x21c2e888910ff6)))))) (q (q (q (q (q (w 0x35ba5a9c3451136 0xd2444280ef0946 0xbac6a58347064e 0x2784440809705d2) (w 0x221450f80ee997f 0xba41a383270692 0x226c4f08881012e 0x32fc5e34347868a)) (q (w 0x5bc173821b04ba 0x17445a984ef09e2 0x1fec043876d09a2 0x221250fc889012e) (w 0x2acc45184011a8a 0x224452b85b518c2 0x227a5a9c08709a2 0x5bc1738b531a4e))) (q (q (w 0x2784440834709ea 0x25c3fd876d09a2 0x21c2e88889143e 0x1db414183451136) (w 0x226c04380970ff6 0x28345624283868a 0x9ac42485bd1562 0x226c4488a1f0506)) (q (w 0x21c3b685d1068a 0x63a141c0970ff6 0x97c69c821b12a2 0xa0c416816509e2) (w 0x174404b87fb0eda 0x352a141c4d1010e 0xa0e04b82830612 0x3644428c010851)))) (q (q (q (w 0xbb41758283017a 0x8f2141c9e1010e 0x226a1a3c2130b7a 0x21f244fc3450a06) (w 0x1db44a8830910c6 0x25c04387fb01a2 0xa0c446889f105a 0x8f2431c3451136)) (q (w 0x21f62de8141015a 0x4f44258d2f1145 0x21f442482050326 0x290c0b182e70436) (w 0x1fec17584fb112e 0x278444080871122 0x352c03180970612 0x20b41a2889b10c6))) (q (q (w 0x1fee141888d113e 0x1ebc451c4990cb1 0x58c1738401087a 0x1cbc27d88971486) (w 0x3bc04c840b130e 0x1fec44285d3089a 0x218c6a5830900c6 0x25c04382e905da)) (q (w 0xd1444d89e11102 0xa0c446889f105a 0x5041a340979112 0xd16030818e8507) (w 0x1c8a3d7c939049d 0x230c00a800f0032 0x2b405987228ff7 0x10f41998c6c90c7))))) (q (q (q (q (w 0x8e2440c5cf0876 0x26ca44fc141042a 0x174412d495183f2 0x27861f68d589367) (w 0x287e2408a95151d 0x6d254ac5c909dd 0x174452a41b58b9e 0x152c2e484f694ab)) (q (w 0xad415d89d496a7 0x11fc2f5892c978f 0x318601a814c9803 0x31b60c981e3031d) (w 0x1e3a65fca6b046a 0x17ac6374d2789a2 0x199269cc47f1a5f 0x2b226a2c09f014e))) (q (q (w 0x141c4774ac988fe 0x9f40d74d4b8a02 0x353630e86190392 0x316647c800f18b1) (w 0x320a4f6c5bb13d9 0x292a641c5cb07fe 0x182a6acc5eb0532 0xc9c58f4d5b852e)) (q (w 0x32c5eb8134963f 0x289c35186630d22 0x89c0dd860c9abf 0x358649389fd052e) (w 0x2484127803f0851 0x32c3b18757156a 0x359e1d283209ac7 0x128c23f874f1315)))) (q (q (q (w 0x201c40183d507da 0x115c22784550ffe 0x262e2f581250246 0x15c02e882f0e05) (w 0x140c14187ec905f 0x35be05987109ad7 0x84c06a80d10e06 0x171c0758cc69ae7)) (q (w 0x29ac2d982130476 0x35fe08e88130592 0x193c2f080e317ed 0x171c2d98d7f176a) (w 0x31fe1648c7e8bc3 0x2eda6bfc4ab098d 0x194c40c4d8b8c92 0x16cc2f185df1316))) (q (q (w 0x20942f088210b8e 0x10fa2f0c80b1b16 0x11343ff4d8b81b2 0x276606e89d89b2f) (w 0x368e0b180d504bd 0x369606a80d10e05 0x6440c782351a15 0x1c0c0b1805704b2)) (q (w 0x163440980ad0166 0x203c2f0881d1ad6 0x2cc44742358ba2 0x84c2c682351b4a) (w 0x63c0ae8ac4846b 0x2cc09f805d046e 0x223e409811d1b4a 0x204c08e8ac5046d))))))) (q (q (q (q (q (q (w 0x342e11a888f141a 0x474685813916a1 0x223c1208a0d1026 0x2cc3814b51846a) (w 0x58c5a88d0b815a 0x84c11a888f04be 0x17446b5880e846b 0x2832447c5e1103a)) (q (w 0x2cd2447c88f1ae6 0xb2412d4a0d82d6 0x96259ac5d102d6 0x223c05982c91b4a) (w 0x2d440b48d0a96a3 0x1b943a3488f911e 0x97c0b78d0a8e8f 0x16f46b98ac513ee))) (q (q (w 0x474281880f0ba2 0x178440e82131026 0x8d644782350fda 0x109a2f0c4ab1791) (w 0x1344605488f9346 0x2d4600787029347 0x140c3ff8beb101d 0x17625f5c7ed0a1a)) (q (w 0x203c6b5c1410a52 0x8f26b9c5b90a02 0x342c6904dad8b52 0x18c65f4daf94d6) (w 0x13643ff8b7116d6 0x204c08e85291ae6 0x36ba65fc1410b72 0x63c26e816102ce)))) (q (q (q (w 0x643814daf89a2 0x20626d8c00f002a 0x29026b9c5071ae6 0x14343f64db38282) (w 0x5840c64d739ae6 0x50444f81af12a2 0x142427d87ed101e 0x47429485371032)) (q (w 0x36d615485b91026 0x13f40a08d751031 0x170c22b880f0ffe 0x16e455285e70b32) (w 0x141422b87fe9b6f 0x179c2ef85c3101e 0x36ee0a38a569b73 0x36dc3f685b91b71))) (q (q (w 0xfe422282869b6f 0x152c2e48ad89b73 0x36fe1548b5c9b7b 0x4746df8d2305c9) (w 0x1fb2691c2a91026 0x8d43fa8269197e 0x344265fcdb7103a 0x348c1588cbf1a2e)) (q (w 0x36dc40e82350fea 0x348e2eb881c997f 0x203c03181411b5d 0x142427d87ff0fda) (w 0x16e4409811d1ae6 0x32fc40c8db7103a 0x35ce15e87c8997f 0x2dba6d7c53f1789))))) (q (q (q (q (w 0x13446044b6f8282 0x34466b98d109813 0x14243f68db516dd 0x19443278819103a) (w 0x2dbe65f85b90552 0x32fe4018db30ffd 0xc426d9c5b3191d 0x545a84db5872e)) (q (w 0x17142d98afc96a3 0x48c1f686fe9b6f 0x115c5144dbf824a 0x93c06487c89b83) (w 0x17ac2518b189b87 0x17042e18825101e 0x17ac25186269b8b 0x37263248aa49b8f))) (q (q (w 0x20842d9898b0bc5 0x1fb24c5c80b16de 0x13fc27e8dbf197e 0x170c6e2880f0ef2) (w 0x20842f5898b0b32 0x202c6db880716de 0x32fe2e08dc89317 0x20624c5c98b104a)) (q (w 0x2a5a6e4c98b1b2a 0x11544018dbf0e32 0x203c2f584a3062e 0x179c2e085c3104a) (w 0x2dbc41086530bbe 0x1ffc4c588190b66 0x36dc403880b1b92 0x250623f89409317)))) (q (q (q (w 0x2b1416e81610315 0x16f46a08141105e 0xccc6858813023a 0x207411a833317d6) (w 0x143440e4beb9316 0x342c4174dbf9316 0x5040c98167105f 0x20641028b790b7a)) (q (w 0x20746df87ed0a0e 0x3a6dfcbeb1316 0x209425b84b913f2 0x196439689471232) (w 0x367c40187a51016 0x12643e4870300be 0x267c21c80d701a6 0x2fac6df87ff089a))) (q (q (w 0x208411a87f51026 0x525f5c5cf16de 0x10ec4fc8d9f8782 0x8ec68580d700b2) (w 0x13bc27a81eb158a 0x164c2e78813023a 0x2fac1ff85a50b52 0x342a6dfc327089a)) (q (w 0x5040c6823d02ce 0x143440c87ed040a 0x16a46df87ff0a0e 0x262c40e8beb0b26) (w 0x2b1444f81ae97d7 0x13640b0852d1a17 0x16f42688141031a 0x143440c87ed040a)))))) (q (q (q (q (q (w 0x2074409811d0a0e 0x5846854dbf9316 0x474102852d031a 0x16f40a084d91026) (w 0x2ad46e14d0b89a2 0x48c09085d70ec6 0x262c40e82350fea 0x304a5f5cbeb100e)) (q (w 0xe5c5344c1387fa 0x1fb26e1c4d909ba 0x1fd45f582691a16 0x342e4c5881d046a) (w 0x16f426881411b85 0x36fc3ff80631a16 0x1fd45f582690fda 0x262c40e8b6f046a))) (q (q (w 0x16f4150889e846b 0x2fae031819296df 0x64c2de8057105d 0x4740a08b6f12a2) (w 0x140c3f6482f9026 0x8d4407882f1a17 0x1e9211ac98b103a 0x264116882f8532)) (q (w 0x8d43f8811f0246 0x207413387f49317 0x106c18385b11b4a 0x114c11a87f10832) (w 0x370e22982869b7f 0x200c4fe898b0ffe 0x1154527841a9b93 0x27f44c589270b62)))) (q (q (q (w 0x1cfc2838526949f 0x202c24380ab0cf6 0x2074304860b071a 0x14000822d149e) (w 0x27f44018197023e 0x1bfc1f58dc9124e 0x48c09282350fe2 0x13c41de8336824b)) (q (w 0x19ee10286f1071b 0x8d43f8882f0249 0x1cfe4178226824b 0x349a417c0150e05) (w 0x1fb426881650cf6 0x141c286880f1032 0x1e3a33dc33d0a02 0x328c4414a4f871a))) (q (q (w 0x371440c4ca3914a 0x22626e2c6531016 0x36fc3e4880b08e6 0x114c03180ef017a) (w 0x1fc408f81230e7e 0x1ec26dfc585046a 0x50c41747b18aa2 0x204c2c18a410a56)) (q (w 0x1ec41fe83fb0b4a 0x20bc1ef8b50905f 0x204c102864b0f62 0x13d2417c3fd07f6) (w 0x50c38181670656 0x206427d880f1482 0x166c2d283fd105e 0x20bc4c58dbe905f))))) (q (q (q (q (w 0x28a2417c5eb104a 0x20744c5c5b108a2 0x20be2f58825105e 0x135c296864b1845) (w 0x152c2dd830509a2 0x142440788190b92 0x1fb44c5881d0a06 0x17a4409811d105e)) (q (w 0x328a417c5eb104a 0x1fb440c8c310c96 0x14042868507101e 0x316a4c5c813023a) (w 0x262c40e85c10b62 0x17ac412882f0ffe 0x17409d8192905f 0x254438181af1317))) (q (q (w 0x86c10c816302ba 0x204c08e89ef04b2 0xcec1ad4b518596 0x20bc0924c238f62) (w 0x1fd2092c9fd1006 0x1d642eb482f849e 0x33543d24c5b824a 0x8d43f8880b0f92)) (q (w 0xc1c44a8c229947 0x369407380e50ffe 0x17345a8867b01aa 0x81465188250c96) (w 0x9ac13387ed0fea 0x8d43f8881318b6 0xd7a33dc8030846 0x18c53384d70726)))) (q (q (q (w 0x114c2dd830509a2 0x141c27d87ff101e 0x9ac3f688191026 0x1fc4301867b18b6) (w 0x179a33dc803046a 0x207422a8a4d1b8a 0x200c09287790cf6 0x1e942528cd2824b)) (q (w 0x8d43f8880b0f92 0x2942458b088cf7 0x1fc408f81230532 0x19ec0924895846a) (w 0x1d8c3378226824b 0x175c4f3822a8cf7 0x8d43f8811f0246 0x202c54787a493cf))) (q (q (w 0x2c2611a87f107da 0x1962611c0a50f49 0x1e9440587c9094a 0x2c2658489870e5e) (w 0x193c5848d771005 0x2e6262dc1251042 0x316c6914da58aa6 0xa7c6ce80aa9a47)) (q (w 0x66c0cb80050002 0x131c25287c88003 0x49458480010212 0x19bc4cb82270456) (w 0x48c69187630ec2 0x202c11a87f1023e 0x162e88a0c8003 0x54449848d082d)))))))) (q (q (q (q (q (q (q (w 0xed419d800901aa 0xc1450e835b06be 0x14043ff845300c6 0x108c409811d09c6) (w 0x208458488030b6e 0x1fd413587ed024a 0x316c40e800104ce 0x1c0a084c2350fe2)) (q (w 0x28741958a410286 0x25420cbc4d108a6 0xcdc59686f10432 0x59427883bd032e) (w 0x4742e88d2709a2 0x1f4c4d541979026 0xc2c29a87ff08a6 0x65c40781090a02))) (q (q (w 0x2c2440185b70846 0x9ac3f681251042 0x207400082670fea 0x611a87f118b6) (w 0x1740728a070e05 0x17440b281910de2 0x16442f24109840a 0x496323854b0bbe)) (q (w 0x65e0008a05100d 0x20ba0cdc8131b61 0xd6a405c0bd01b2 0x34ca417c30900be) (w 0xffc6cf489381a6 0x2d9c4cf843b13f2 0x20bc449870301ae 0x173c268832709de)))) (q (q (q (w 0x20be00088071026 0x20bc4d5c4fb101d 0x202a506c197103a 0x440381230242) (w 0x24bc16485629017 0x33ac12f8259065a 0x2c2606c85d302ca 0x206450685070ffd)) (q (w 0x1592506c197103a 0x316e2bd85830772 0xb2416281af0a62 0x2e62675c813023a) (w 0x33ac172825902ba 0x2d44102810919d7 0x99c3f687f501b2 0x1fc4409811d04d6))) (q (q (w 0x20740008807046a 0x2d446754d23832e 0x342c409811d040a 0x65c40e8a0d101e) (w 0x143441787fe96a3 0x1fb4417c197103a 0x4265068b510212 0xac46de8d731049)) (q (w 0x10fc1dd801896a3 0x35f424687031102 0x15c02e83f90836 0x26405280ef1006) (w 0x1fb43d28b511306 0x47409085cf105e 0x8d43f8811f1026 0x65c40e8001100e))))) (q (q (q (q (w 0x4243fa8a0d0b6a 0x18c28087fe96a3 0x65c40e809901de 0x15d2675cb51101e) (w 0x1f2415e88250b96 0x48467589830562 0x1fc408f8813023a 0x20740008807046a)) (q (w 0x1fd450685b5032e 0x2d444078d0b0212 0x253a084c197103a 0x345c405412187f2) (w 0x20745068d230212 0xd41884109832e 0x202e24084cc8f93 0x1ffc409c5071031))) (q (q (w 0x20740008807089a 0x279a3ffc109032e 0x200c3ff8d231846 0x440381090892) (w 0x8d43f88197103a 0x1ffe226899e8213 0x328c084c1091041 0x267e05a8c18929f)) (q (w 0x86c25b804f0e06 0x9744a1843f0b2a 0x172c16580d904b2 0x4403844907f2) (w 0x99c33d85d68e07 0x225440187030fea 0x47c09187a50532 0x8d43f88197103a)))) (q (q (q (w 0x253c41281090c06 0x19ee44a87a48213 0x19440cb88131039 0x19ec41047038212) (w 0x201c22488030e06 0x44038d970002 0x206458489aa8cf7 0x201c65188210ca2)) (q (w 0x189433d81090002 0x3442381c197103a 0x1c0c3fa82671246 0x8d43f88197103a) (w 0x1c0c3fa82671a06 0x65c40e82350fe2 0x204e16589ee8e07 0x16a4381882501b2))) (q (q (w 0x208240cc001100e 0x1e9440188950c8a 0xdac02e80ef016a 0x9640cd821b02c6) (w 0x18c425b84b913de 0x47440c80d91286 0x19ec0848001100e 0x422000c703104a)) (q (w 0x42638188250c8a 0x1fc408ec26713d1 0x207400087f5046a 0x99c39f419b832e) (w 0x48c08f80010fea 0x20740cd82350fe2 0x60848821032e 0x203a084c6710d59)))))) (q (q (q (q (q (w 0x65c40e8503105e 0x600087ed0cf6 0x133a08fc2ef0dd5 0xe7c6a4412385de) (w 0x66e3228d70832f 0x218a11ac6431b79 0x11144f642ef816e 0x18c62298a1c899f)) (q (w 0x492338c5bf12d5 0x113444941258b92 0x10d62e184348cf7 0x30f2375c3911ad1) (w 0x193467947038b6a 0x1e962e989d88e7f 0x227a3f6c4451b4d 0x123449a47f18b7a))) (q (q (w 0x200e2db8bd08feb 0x30d2403cbff17a5 0x172c633480f8b92 0xab632582ac9033) (w 0x2fc2123c4a3048d 0x12bc1d7481d8ba2 0x20863258b92875f 0xf9a2bac6450ae9)) (q (w 0x13021f3c3e906d2 0x13da1f4c4bd06e6 0x23225ec4f30b32 0x85c43e408d8b82) (w 0x13ce1b7880e8983 0x247227bc2d11039 0x128c273480f8912 0xebe1e483ae89cf)))) (q (q (q (w 0x311a1e4c5b91041 0x2d6c687481d8032 0x1a8c599811e9043 0x189c0de81df04ea) (w 0x1df45f1860704c2 0x2a1c49386ff0d56 0x30c03e891b0e32 0xfb412180870422)) (q (w 0x9d4351407d8002 0x98431381bd03be 0x249c3be8be30c0e 0x32c2148719150e) (w 0x19dc33c86570632 0x20960008243010e 0x9840de8275186d 0x249c3be8be30c0e))) (q (q (w 0x20be0008719150e 0x145c30381bd0d45 0x1bfc3a787790ed2 0x412482750576) (w 0x2a408186c890c7 0x1bfc5f1822106ce 0x18ac3bc877d124e 0xc5418b812310c6)) (q (w 0x198c332882f084a 0x90c04380cb0cba 0x3da054c001104a 0x1504350845f0206) (w 0xaec330873d0a4e 0x98431381bd04ea 0x1df43408be30c0e 0x2a1c52c882f124e))))) (q (q (q (q (w 0x1f4054891b0e32 0x2d541f68243010e 0x1f600082fb05fa 0x92433281230e9d) (w 0x98418c83170186 0x24844a38425084e 0x2a60008243010e 0x1c34305807d0811)) (q (w 0xfb417e80a90ed2 0x162c354812280fb 0x92413a82bb037a 0x145c303860b062e) (w 0x1dc4212842704c2 0x1c345088921128e 0x41f6807d080e 0x29c051829c80fb))) (q (q (w 0x3de0008b688153 0x8ba091c5c70bbd 0xe5c30f422193fe 0x248c49087ae8493) (w 0x117e1ca87c8862b 0x14a439f84d709b2 0x182c5538b1a8b17 0x16aa340c5870b12)) (q (w 0x63a3a7c5f50b9a 0x1c9a3d7c05702c6 0x2ea412c0d701a6 0x101a417c0110012) (w 0x199407b836708f6 0x84412748638002 0x2ab4203487d8186 0x122649389870912)))) (q (q (q (w 0x174449c2dd0325 0x4fe05b813f046e 0xddc1788495083d 0x129446d489586d6) (w 0x128c3f5489f8956 0x2b9a44fc89f0fb6 0x121c549491d890e 0x225402b8892926b)) (q (w 0x50411e812b0b52 0x4fc05b85bf0982 0xcd4028413f8552 0x1e7a19ac1ef0aaa) (w 0x3312449c781090e 0x4fc6a048958192 0x121c3e1413f816e 0x12c415e8a34929f))) (q (q (w 0x146c591496b8192 0x22ca4d5c5c909f2 0x2c524ecc3d907ae 0x246a4f3c5950b1a) (w 0x11fc4bac4c312ea 0x27b62c28ce693d3 0xfda4ffc16516ad 0x291c2eb43f788ba)) (q (w 0x12c027843a88bb 0x10c023843a941b 0x17c42568626943b 0x17c63778320895b) (w 0xe062658381098d 0x2cca523c0011639 0x432b4aad8002 0x1e00080068caf))))))) (q (q (q (q (q (q (w 0x299232dc0010cb5 0x43324a658002 0x1976000865c8ccb 0x289a331c0010cc5) (w 0x40384a278002 0x1aa600086a880e3 0x1982351c0010d45 0x433a46618002)) (q (w 0x676000819c8ceb 0x2752443c001110d 0x45f049d58002 0x2c760008bc69613) (w 0x357a591c0011a89 0x112446b40018002 0x58c0c84b3388aa 0x170c4374b5180ae))) (q (q (w 0x22ea5b4c9c30bc6 0x11544624b93889e 0x198c34d815a978f 0x2f4623084be8d37) (w 0x36025e9c663144d 0x31c2134be1891a 0x17545998b9297e3 0x308e05a82f29727)) (q (w 0x28e261ac92f04bd 0x198c3494c3789a2 0x170c47a4c3d826a 0x5439d4c478b82) (w 0x319e4708019001e 0x328e29783df0af1 0x10f2673c66506cd 0x33ae20085d301b6)))) (q (q (q (w 0x922679c5290b05 0x17dc2484249872a 0x338a681c61b0c3e 0xe441ab4d0b9b4a) (w 0x644015818c9a1f 0x28be2d18a2e9a23 0x12f455bc129156d 0x166c06c825c9a2f)) (q (w 0x3645554d238b52 0x8a40118c3c9557 0x196c0664c3d844e 0x59c19984f4819b) (w 0x126c37e465b8b9e 0x574545449b8942 0x171c12c825d1517 0x964545884a9a67))) (q (q (w 0x122c0528aea9517 0x1ba575c92713fa 0xbec67341cb8396 0x2c562e88b1499cf) (w 0x1062674c5c719d1 0xc1c05a8d4588a6 0x23e4102883c9a93 0x135c3e484d89abf)) (q (w 0x1f2628e851906de 0x23e26b4c14f09e1 0x141c6af4d71840a 0x174461b4d738a1a) (w 0x11fc30f89009b03 0x19026cbc51908e6 0x190628e85190b76 0x35c26cec047066d))))) (q (q (q (q (w 0x135c4588c610a0e 0x6942dd864109b2 0x28e26b8c51d0a32 0x146c0c34a398ba2) (w 0x13c27741878a3a 0x367e28e851b09e2 0x369637e86e50641 0x369e28181411079)) (q (w 0x1f62f584a300f9 0xde41ba84bb189d 0x34406a86dc989f 0x36f62d6861a9b63) (w 0x313a6dfc15514fd 0xfb427389050b82 0x230c4588c6711a6 0xdbc22a8457089e))) (q (q (w 0x139e158837906ea 0xdd41b7851b1551 0x140c6af4aa98a32 0x164c2214c4f89f6) (w 0x146428f8dbc9abf 0x179c1a78aa89b7b 0x146c329866b0af2 0x23f21a7c51d0a32)) (q (w 0xd3e1a78579989e 0x2aa62e285af1a09 0xd3c0d581a5040d 0xd3e2518d38840f) (w 0x14944ea4d0591a6 0x19242e086369b8b 0x36f63278dbc9b93 0x31ae12d8c6b04b9)))) (q (q (q (w 0x15e26e5c0d904b1 0x147c28d82d71b92 0x23f416e8dbc9b9b 0x230a627c901189e) (w 0x11442258c671a0a 0xdbc2f384fd1162 0x15e429f837906ea 0x81447c8dcd120a)) (q (w 0x81e1718c4f040e 0x17c2225c5c90c6d 0x10d463345798cca 0x135c2c681868be3) (w 0x313e28e851909b6 0xb8c16e8d9718cd 0x230c62782f9080e 0xde410388ed0c82))) (q (q (w 0x1862627c36f06ea 0x341628c851f0b5a 0x174442c826710e5 0x21620c3c1870282) (w 0x136443985bd04ce 0x146403181870f1a 0x1a9c12041878a3a 0x174442c85bd0426)) (q (w 0x61c41e8b6304d6 0x35cc45886410bae 0x175410388ed05ae 0x17c447e41878846) (w 0xdd41b7851b030e 0x81c476851d06f2 0x147428d85f0830f 0x23b41b7837506f2)))))) (q (q (q (q (q (w 0x302445846a7840e 0x30a42e7851b1ae6 0x23b41b7837506f2 0x61c35388fd040e) (w 0x1a9e6a388b0830f 0x23b42f88d7311f9 0xdd41bc851d040e 0x135a5b1c51b06de)) (q (w 0x6946cbc4d918c2 0x27820d2c51d0a32 0x367c18981711692 0x16342ca84f109de) (w 0x234c6b888c3034a 0x9ac5b188b11a8e 0xb5c0d58205107a 0x23b42f888fd043e))) (q (q (w 0xdd41bc851d040e 0x234a0d2c51b06de 0x230c6a38c4f07da 0x14246b888b1107a) (w 0x61c3ac89871ae6 0x81c47685f111fa 0xdbc1ba83790a3a 0x69447c821f0a36)) (q (w 0x12c431f8904834b 0x109a5a4c42b0932 0x17246714c4f8186 0x13bc1898b4899c7) (w 0x2f406c88d30fc6 0x146c28f85d10482 0x81c47682d70a3a 0x21640c387571242)))) (q (q (q (w 0x12ec31f4b49834a 0x147c4b589050b92 0x108c1bc83750a36 0x1d5c4398921128e) (w 0xb5c46981871692 0x2d263f1820711da 0x2d241938b631161 0x5c25a4c20711da)) (q (w 0x146c2774b638096 0x2d2410388ed0a3a 0x182c24388e09ae3 0xa3459487bf0bd6) (w 0x16742e4823b120a 0x16fc05b89271ae2 0x6940c388590eb2 0x35c610388ed0356))) (q (q (w 0xa3459485eb0e1d 0x11cc31089009ae7 0x8ec04c8409162e 0x234c3df83ed1ae6) (w 0x16742e485cf120a 0x14640d5851f0b1a 0x1d644c3892709de 0x146c0d2818710b2)) (q (w 0x2d2410388ed0a3a 0x3ba0c3cd711186 0x1f8a0d2c0d3015e 0x128c4824207894a) (w 0x14640a084d88fc7 0x146c51c4b498a3a 0x2b441254a398a3a 0x1d8c3ab8ab5128e))))) (q (q (q (q (w 0x2d262de8b4895a3 0x96a682cd051201 0x19943774d718b2a 0x11cc23f8d048ccb) (w 0x17b423d86069a0b 0x16342ce82389ae7 0x36260278d889b3f 0x131a6dec04f0671)) (q (w 0x17ac3044dcd88fe 0x372454e89049b9f 0x139c68283ed062e 0x238446188d31162) (w 0x1154227845711da 0xdd41b7851f0be2 0x15ec47c851d06f2 0x179c28c851b030e))) (q (q (w 0x11542cd8c1889cf 0xd3a2f8ca4d016e 0x146c21a88ed0a7e 0x241432988f90a3a) (w 0x193c48088e10c92 0x171457e434f89ce 0x21646ac87be95fb 0x1de446189270be2)) (q (w 0x2bf44698dc7069e 0x14fc327890106f2 0x146c470843511da 0x241432988f90a3a) (w 0xd3e2d784e70c92 0x130a273c06306b5 0x2bf61ea85f18946 0x2c623fcc9390ff1)))) (q (q (q (w 0x12419c4a5d94ba 0x3726018814c9a0b 0x89a5a4cb491079 0x15143134dd1841a) (w 0x16dc5f24545894e 0xe944f6842497cb 0x1a8c0a9865c9ba7 0x375e2da86209bab)) (q (w 0x18262f782910c11 0x2c626ecc04d066d 0x351c4764ddb8bd6 0x23f428e851b09f6) (w 0x19d434b4ddd869e 0xfb4244469782b6 0xd261a484da9bbf 0x2d22694cd2908b9))) (q (q (w 0x37861a788fd0a1a 0x19726f1c3c50995 0x2d40774de58196 0x37a62268d6c9bcf) (w 0x37ae47086590f7d 0x124414c8dd71201 0xde41b7851f0f7e 0x218a28fc28d0a32)) (q (w 0x1ec012803d075a 0x101c2048a791b8e 0x261c6ef8921128e 0x130c4f4872f0e5a) (w 0x24142f5847f0946 0xf14328864b1202 0x143447c857d0af6 0x1464287851b0a12))))))))) (q (q (q (q (q (q (q (q (w 0x23f447081871122 0x2d24287c3ed069e 0x37aa482c8d31123 0x2a3c4c3872f040e) (w 0x23841f687bf10b2 0x23e2103c8d3120a 0x22c41f185070afa 0x23b24f4c063120b)) (q (w 0x146c281850d0d4e 0x1a9e1a788fd0a3a 0x20bc25f8ceb02ed 0xc46d3864b0176) (w 0x6440c988ed0af6 0x351c2268de911f2 0x6ac28d8ddd00c6 0x147428c837906ea))) (q (q (w 0x20f41a788fd030e 0x197c48043798d4e 0x29443985b504ce 0x216451c87c90a3e) (w 0x22c42808de111da 0x20f43df848106f2 0x23f420282070d4e 0x20f2103c8e1069e)) (q (w 0x50c6d843798a1e 0x2a543f184268a1f 0x2a2435e8313150e 0x5dc133820b049e) (w 0x224442c850f10e6 0x6440c9814f0096 0x61c28e81ab0a36 0x23f410380bd11c2)))) (q (q (q (w 0x27a41bc83ed069e 0xdd41b7851b06f2 0xd3c47e81870a32 0xde60a181928357) (w 0x34c41e86dd00ba 0x6ac46986a701ae 0x230a0d5c187040e 0x146c48281ab0c82)) (q (w 0x61c28c837506de 0x359a0c3c34f11fa 0xeb463841ab8cca 0x1092103c4af084a) (w 0x17b422e434f9ace 0x1b54161436f88f6 0xa7c0ce86ce86eb 0x12be02c8724853f))) (q (q (w 0x132a287c651138d 0x12043d54519874a 0x146628c8da48a37 0x97228ec16f09e9) (w 0x147e2cb85e9182a 0xb141648129035d 0x19060c3825d04be 0x2f720fac1f50d45)) (q (w 0xad464e45f38be6 0x82c09884e08ccb 0x152c2688a9489c3 0x7d60fb81f48d4f) (w 0x3da0fbc2911ba1 0xe1e204840b070e 0x181a367c0c90fb9 0x1efe12586dd8b0e))))) (q (q (q (q (w 0x2f6a3e4c9970cb1 0x23a23f1c5cd0596 0x4a412d483d8c8a 0xa5411748598256) (w 0x30c041422f8262 0x21ce2da84dc8107 0x13c2448c54b0895 0x22c62e484d10a96)) (q (w 0x230e2e682cb0c71 0x1c92469c4b10fb9 0x167c26b48e181aa 0x23e625287ce91db) (w 0x216a47ec0c31781 0x240643088551162 0x135a482c5370299 0x254c2da89e989a2))) (q (q (w 0x61c1634a3990aa 0x6be0c381ae858f 0x2aca3a8c1870ea1 0x61c2bb4ab3830e) (w 0x299e0c38a668aef 0x27ea562c1871589 0x61c34149fb830e 0x2d260c38b988d07)) (q (w 0x2e2a535c18714d5 0x61c4254b8b830e 0x3e0c3800e9097 0x524f9c18713e5) (w 0x61c00c4015830e 0x2e660c38ba88033 0x15d21e4c1870791 0x61c6264575830e)))) (q (q (q (w 0xab60c382ac9753 0x306a5e0c1871861 0x61c6a64bdd830e 0x25460c38950982b) (w 0x34ca40ec1871039 0x61c68b4c1b830e 0x2ade0c38ab69863 0x2a2a626c1871a15)) (q (w 0x2f8c47f4187830e 0x25c03d80cc9517 0x206c4588810819b 0x1d2264ec129104e) (w 0x2d5c39a4d0b801e 0x1b2e33086ca9a2f 0x34ce00780190e69 0x1ce26a3c0190e49))) (q (q (w 0x35360078019002a 0x238a6d3c5531589 0x369c1724db18c96 0x374629088829b4f) (w 0x342a6ebc15d1589 0x1362685c019002a 0x18e26eec13d0a5a 0x2943e04de185c2)) (q (w 0x220c02b81769bd7 0x4f42968193031a 0x81432587f3058e 0x136a6f6c2cd0596) (w 0x345a6f7c13d0a5a 0x4ac00680130252 0x1740c94d17802e 0x643844df18622)))))) (q (q (q (q (q (w 0x161c1134df3801e 0x3c00a8d469beb 0x37d66fa860a9a8f 0x37de2de81411aa5) (w 0x27c247cc8f910a5 0x8040d749f181aa 0x5045584df983f6 0x349c47a4dfb8b7a)) (q (w 0x37fe05e8b269bfb 0x12ea066c0a70199 0x380655c8ad90782 0x29aa0c3c683030d) (w 0x328c30d858303ce 0x328e2dc852f07be 0x6a701c3d90f15 0x38160078019002a))) (q (q (w 0x21e2355c5ed0d55 0xf941af48e191c2 0x382610d8b149c0f 0x34ca6f9c0151be5) (w 0xb140d74d33802a 0x383650f87c69c17 0x383e58a85a70f1d 0x56a708c6590f51)) (q (w 0x56e43e88fd03ae 0x26ca47ec78f0e71 0x2143a44e1382ca 0x49c5fe88229c2b) (w 0x385e14581ae97fb 0x5045b789510325 0x382e1648e0a9c33 0x57e0af80570315)))) (q (q (q (w 0x23f2673c2fd19cd 0x150c31448fd85ee 0x349c5988c369c37 0x16d44764c378ba2) (w 0x383a70ec6f50a52 0xf742b24a099412 0x387e05287ac8acb 0x13c21c6c38d09e9)) (q (w 0x65c01b4e219662 0x12943f3419789b6 0x9640f68b309c47 0x5947078b15125e) (w 0x389e3bb8b8a9c4b 0x1902714c0bd1989 0x1b2a715c2131596 0x128c4294e2d837a))) (q (q (w 0x84c63f8ac49c5f 0x38c66ce819098ff 0x2152719c01d0cc5 0x38d658c86271a62) (w 0x13c271bc13d14ad 0x3246804e398a9e 0x8146d3863a9a03 0x34ec3f34da78c96)) (q (w 0x38f62aa857e9c77 0x1f0a71fc0571139 0x3243f34e418902 0x295e52b81ae9c87) (w 0x295a722c3950621 0x78c53587f116d6 0x18c3f8c18f0326 0x38a40774a578282))))) (q (q (q (q (w 0x1f623f807c9c53 0x1c92723c0eb1451 0x1362724c05d00ae 0x13c0bb4e4b9b6a) (w 0x393e17181909c9b 0x2bf2728cd3b0fad 0x120472849899312 0x1f7a729c7b31156)) (q (w 0x394c4334e559a76 0x50450b87f09ca7 0x193632685e68fe3 0x36d272bc5c30bc5) (w 0x36d626e84d90066 0x39662cc859d047a 0x15da72dc64911e9 0x148c6e2457786a6))) (q (q (w 0x19ac0a18e448a47 0x1cfc16f85991aea 0x16b4301885b12a6 0x18a60ed86289b8b) (w 0x299a72ec3d90f39 0x50c1884e5f8622 0x50472c8aa49cc3 0x17402b82f69cb3)) (q (w 0x50426087f11aea 0x33fe5c38cfe8fe3 0x398e295830309b5 0x36d2732c4610921) (w 0x399e0a08d4116d6 0x195272cc5b31cb1 0x37e471846558b82 0x383c10c892f077a)))) (q (q (q (w 0xcea734c165162a 0x39ae1ad835f076a 0x1372736c53d0979 0xbca737c58d0b32) (w 0x1745344b2d965a 0x78c0bb4a69872e 0x39ce0eb8b089ce3 0x129473aca1f0f85)) (q (w 0x244a73bc3ed0fce 0x2af273cc3d5131e 0xfb42f58dc70ad6 0x251c39784c308fe) (w 0xfb4204870d130e 0x261c57d456b88fe 0x15ae251856a957b 0x1f7415e894b0f71))) (q (q (w 0x367257dc86d1297 0xd3c2614e7b877a 0x2a3c1eb89a6869f 0x1f0a73ec7c30f3a) (w 0x269c2044e7f99aa 0x3a0671d8876934f 0x1c2a741c3df0b05 0x1f92742c0d101aa)) (q (w 0x33543d94e879a76 0x2b4c0ae8b429d13 0x16542c78b571186 0x49c094818c9687) (w 0x1e3c1a681909d17 0x27fc5a1434d82ca 0x1f5a4ffc1230b2a 0x5645e94b4396aa))))))) (q (q (q (q (q (q (w 0x39b61898e6c82b3 0x1f0a746c3ed1ce9 0x246c38c8987151e 0xe1c013840a9d1f) (w 0xe1e4fe89870456 0xb664f882d916a1 0x2392205c7211235 0x1c8630189810946)) (q (w 0x33ca747c3ed1d1d 0xf141ec8907040a 0x261c252872f098a 0x2a3c24087e70f3a) (w 0x2192679c3ed0f86 0x23b430c4865894a 0x23b62da85350606 0x3372748c1b7053d))) (q (q (w 0x2c044334e939662 0x3a5e05287c69d2b 0x1c644c38a8f0f65 0x1f5c06484a5084e) (w 0x2f1274cc3ed1602 0x2e3625180c9171a 0x3492270c13309c1 0x120451f4d258b86)) (q (w 0xfb44c484089d37 0x66e0cd82c69313 0xf0455c4e9d8c72 0x2a3a74fc5f50c6e) (w 0x2622500c0a51402 0x339a4c4c0a50902 0xaf42054ce785d2 0x29ec635440b8962)))) (q (q (q (w 0x14f421a4ea184b6 0x3a962a684bc9d47 0x1a0a753c531058d 0x20c2754c2350a62) (w 0x16b42c54eab88ae 0x21544c487ba8b17 0x23bc28588391cb2 0x311c58088ad0b16)) (q (w 0x193c2e18599080a 0x115c2c588b29313 0x179c2cc84ff0a0a 0x162c41f4ead8c9e) (w 0x3abe755845709fa 0x175474a8e991369 0x2be43e049b58bce 0x13f418b8dc51216))) (q (q (w 0x115c72c858b136a 0x26242f38ead1d5e 0x171c2e08599080a 0x238a4c4c64f1522) (w 0x259419e84fd0b16 0x10144c488dd0bce 0x2a442e185990baa 0x3a9c4d649898c9e)) (q (w 0x15342c049b5846a 0x102e064840a9523 0x318418882ab0491 0x14a426b84d9006a) (w 0x39f2630c4d10b6a 0x340a6e2ce231c82 0x39f62da84d70606 0x25d606483d712e9))))) (q (q (q (q (w 0x82c2054e958f3a 0x3a662a189d48817 0x207c1f68e0b1d01 0x15b42568da49d5b) (w 0x12b626183d11ba6 0x241626b890509b9 0x3a3625189891d19 0x24844a3872f0959)) (q (w 0x2c9c3868987007a 0xfb40528a8f15f2 0x16d448244ad8946 0x12b624084ac920b) (w 0x3a364c48e8d11c9 0x152c11a8ea70af5 0xf644ce4eaf9782 0x1e74758c4a5130e))) (q (q (w 0x1f0c3f38a8f0902 0x207c757890707da 0x260448788e51312 0x262447886031d1a) (w 0x13442948e7c9d1b 0x2fdc0708b829cfb 0x38ec6dd88771d5a 0x1f0c24083ed09a2)) (q (w 0x52c26e4ead91ca 0x12c27a4eb38612 0x217475688f09d6b 0xc42746c9891d1a) (w 0x3ade0a58ead8492 0xb92205c2670815 0x3ae661b8e0b03f2 0x10241a78b230ddd)))) (q (q (q (w 0x11d428c434f87da 0x246c01e834f08fa 0x261c490899714f2 0x175c3ac87570ec2) (w 0x160a1a7c3ed0946 0x2ea4181881d07ba 0x11d626c84d70bee 0x2a3a23ec54f1449)) (q (w 0x9ac13745199a2a 0x3aee2da8d748ddf 0x318275ec127025a 0x101410f8e7d9cfa) (w 0x2d245d4847c9d7f 0x3af475f82a308fb 0x3b065d688309d7f 0x3b0e3ee840b10d9))) (q (q (w 0x3b164718509106d 0x3afc3778097069e 0x14243e04ebf9d1a 0x287c3d64ec78f52) (w 0x18c0728e689d93 0x3b2e74581650322 0x128c1a782671d91 0x108c7658ec307da)) (q (w 0x26ca761c205012e 0x254416b8ecd8432 0x285c76481650322 0x1d2a764c4a307da) (w 0x30dc6c0821b0ba2 0x15c02e870b10ce 0xd3c1338ec900c6 0x50c445434f8c4a)))))) (q (q (q (q (q (w 0x21b4712878d01ce 0x18c50b87dd0816 0xd3c455878d8c4a 0x3a3475f8ec3012e) (w 0x285c4a88190869f 0x1ecc25688aa9d7f 0x1c0c2cf84749d87 0x11d629485b516ba)) (q (w 0x12c43dd8a1f11b9 0xd3e1f6834f0fbe 0x3b3e42285091215 0x3b463f785091939) (w 0x6400782f11209 0x2ae474f8461002a 0x26b41cd8ed10336 0x134476785c912d2))) (q (q (w 0x11f273ece7d0b6a 0x338a769c2a31d7a 0x338e0cd8b490ab2 0x39f47698ecf1da2) (w 0x3b4623a88b89cfb 0x129450f4ed39d5e 0x108c44f8e0c9dab 0x11847004e0d87da)) (q (w 0x66c4b48ab99572 0x383476bc5b50b92 0x3b5c4744e0d8846 0x285a706c4231c1a) (w 0x3b664008a1780c6 0x172476dc55909e1 0x64403184d11172 0xa8c5a48951156e)))) (q (q (q (w 0x39f476c8e0d0556 0x2772706c21f080a 0x2d741518b491752 0x204428488ef0a52) (w 0x3b5446e49dd8bea 0xd3c70687bb0fbe 0x21321a7ce8d07da 0x11d426c84d71d6e)) (q (w 0x3af42da84d10a52 0x20a2706c34f080a 0x2fda76ac85b0a12 0x28fc5be8edd8132) (w 0x3b7e25183ed198a 0x1ec01e8dd30af1 0x29e448d84c3004a 0x251c4cb8b4b0812))) (q (q (w 0x1d5c3b089871242 0x142413785d70eb2 0xfb425184811dbe 0x383476a8ec51d8e) (w 0x2d2e1a78e8d012e 0x374e5d4854f0af5 0xaa43f9847d1da9 0xd3c7468b4b0546)) (q (w 0x120469d884688fb 0x1eac4298ecb1697 0x8141f684230f9e 0x38342de8d6a9c1b) (w 0x22526b5c47d069e 0x30dc4f9884708e6 0x2d2a44ac5b503f2 0x225417287ab1c16))))) (q (q (q (q (w 0x12c442987cf07da 0x189426887cf1c6e 0x254455b818c912b 0x13445b781411c6e) (w 0x28fc76e887493e7 0x1f943e084811a76 0x27cc44a4b4b87da 0x11f476c834f1ad6)) (q (w 0x21340318ebe912b 0xaac15182a9156e 0x11f61a7847d112a 0x2044284847511dd) (w 0x225452b8838912b 0x204445688550552 0x11f61a78e8d08fa 0x66c2e48ab912e5))) (q (q (w 0x16e46288ed31d9e 0x277441c48959cfa 0xaa444a49dd91ea 0x218244ac9dd1cfa) (w 0x2ae621189f31dae 0x35ae4568a5710a9 0x2adc42680630321 0xaac15182a912a2)) (q (w 0x225476c8d6b1572 0x108c202834f08fa 0xaa475b434f9d1a 0x14a463084d909ae) (w 0x208441f85b509a2 0x50c75684d688fb 0x16d42688d750a52 0x21d255cc405112b)))) (q (q (q (w 0x38dc3f2840b1d72 0x189455c881b09a2 0x216c40d89f298c3 0x242a55ccc611572) (w 0x2ae464e88951dae 0xf8a55cc423080a 0x160c2bd83910772 0x352c1028529138e)) (q (w 0x1434283847d1572 0x38c255cc405067a 0x153c2c08c31076a 0x2adc1028e8b1692) (w 0x1d42618c2a30556 0x238a630ce0b01a2 0x21d4133820b1402 0x1bc4394812f18c2))) (q (q (w 0x216c4a88d11031a 0x2adc618881b0f82 0xa8c15583ed0846 0x9644374a018552) (w 0x23d475f840b01ca 0x15ec2a981eb03da 0x8145a485290fbe 0x28046a5881110aa)) (q (w 0x11f455c82a30552 0xd3c19e850d0a0e 0x1f021a7ce8d080a 0x19441f688e30a32) (w 0x14643d4447d8dde 0x1bbc23e8509106e 0xf40d5447d87da 0x246c261807b0146)))))))) (q (q (q (q (q (q (q (w 0x24844cb840914f2 0x1d643ab8761130e 0x6ae24084a307da 0x3b3c47184a31695) (w 0x1ea255cc6510c8a 0x9bc41b85d70356 0x6ac2848ab88357 0x1914767847d1daa)) (q (w 0x142447741ab8ca2 0x25c0d5447d9072 0x354a0d5c34f1d1a 0x1ca255cc3090286) (w 0x1e8a5a5c2d918c2 0x2ffc133840b0a32 0x22cc4718ab91696 0x4140414b4b87da))) (q (q (w 0x29420483870452 0x1e8c4c3820b07da 0x1d8c3ac87610cde 0x82c20585d71ac6) (w 0x1cea041c3ed04ce 0x41643682d918c2 0x1eb416c8c610035 0x2ae40418105095a)) (q (w 0x3b0c2688e370b6a 0x16d42688e371696 0x3892041c6510c06 0x34ec44c8847017a) (w 0x214c3d584810f9e 0x191432883ed0106 0x1fac44f8d068107 0x28ac71241058846)))) (q (q (q (w 0x1d642eb826710f6 0x2ae43e38a8f130e 0x20f445c88610b6a 0x191432883ed0106) (w 0xe1e55b8ebe8107 0x3a3404b89f30105 0x20e0d58ed9069e 0x386442a84ad0f75)) (q (w 0x23bc46e88f500c6 0x20c76c8097115a 0xd3c32286510356 0x261c1a0899c8107) (w 0xfb45478af90902 0x27cc42d87c10946 0x300c41f881b11c6 0x20c28685071a96))) (q (q (w 0x180c746834f0ca2 0x142423a88f68107 0x2e3446f41ab902a 0x3abc0b2890310e2) (w 0x1f8403185131486 0x102c764434f902a 0x27cc48188570f1a 0x18c3f0834f1dae)) (q (w 0xfb421181ab1076 0x262447d88eb102a 0x1ef20d5c083115e 0x27cc4c38857151e) (w 0x128c28b883b0ef2 0x23dc46f89030a12 0xfb40d586510c8a 0x262447d88eb102a))))) (q (q (q (q (w 0x18c1c341ab8106 0x14a43288dd2869f 0xd3c41d850911ee 0x6ac15582a31692) (w 0x23ec4758815115e 0x22520d5c9890106 0x20ec47b86511402 0x6ac19e850d0a0e)) (q (w 0x101404188fb11d6 0xfb469d40839312 0xfb42408e3a8357 0xe1e43b88e50f86) (w 0x207c27f8475120d 0x1e3674788e4895b 0x295c42e8cf311c9 0x207c04184ad1082))) (q (q (w 0x2172256c989116a 0x13fc4208a571cea 0x1944390890711ca 0xfb440f88b5095a) (w 0x20fa256c0831312 0x1c8641887ef08ea 0x160a3f0c4750fad 0x14a44e38d030722)) (q (w 0x205620282050b6a 0x216c3e08a1f11c5 0x20f63f28a570962 0x215e1f688151166) (w 0x2940a7812f1305 0x11844618b7c912b 0xe6c0528491164e 0x26b44b4885b0902)))) (q (q (q (w 0x16d452b84a50f82 0x242c3f288e30bea 0x3b6442b88151166 0x20f2390c4050e42) (w 0x300c459883f1036 0x140c27d87210ca2 0x20c30183ed095a 0x261c1e2899c895b)) (q (w 0x128c2408a8f0b06 0x241c5d488e50a52 0x1c8640f83ed09fe 0x57443b80c90f19) (w 0x18c3f38ebf0962 0x1c8645a87211082 0x13fc4838ba913bd 0x1204432478d903e))) (q (q (w 0x3afc0ae88e510ee 0x1e3442080630fce 0xa8c0418721121e 0x29440f8b49116a) (w 0x12b4154885d0f86 0x1c8625682e11312 0x1e3675f81eb0af5 0x18c5a488158a52)) (q (w 0x1f043d387b312a2 0x3a6a41ec2a30f52 0x215e05283ed0946 0x230e45580631029) (w 0x215e5d48857106e 0x1f940ae840b122d 0x22cc41f80631d7e 0x102e1518b4910ae)))))) (q (q (q (q (q (w 0x102c42bced90fdd 0x140c25684e3107a 0x102e041872109f6 0x291a4c1c9df1089) (w 0x1f5c4cec10f00d6 0x20540318791115e 0x1c343438921122a 0xfb42408a8f0e2a)) (q (w 0x260c46181cf014a 0x2c9a38ac5031752 0x12040ae84a516fa 0x18c4718ebf0fca) (w 0x2d2438a88b3107e 0x13ec28182a3051a 0x102c41e8857014a 0x13ec28184ad012e))) (q (q (w 0x1e32205c0830e42 0x254c0318b4912a2 0x21343f9882910b6 0xaa415186030816) (w 0x1c8427d8503095a 0x5745ff440b8106 0x2d2428c8ebf04ce 0x1f0442d88e300c6)) (q (w 0x1944459883f1036 0x1c8428184fb0816 0xfb425682a30552 0x2392205c0830c06) (w 0x262420583ed1b8a 0x13f43f88906895b 0x275c42e85051082 0x26242058083095a)))) (q (q (q (w 0x146627e8906895b 0x20c20585010959 0x79e0f380048107 0x22aa205ce2109e9) (w 0x206a256c8e308ea 0x1c8628487159d7a 0x6400780150e15 0x15ec2a78b488f1b)) (q (w 0x20563818ba88fe3 0x2532192c3251d49 0x2adc76d483d84ce 0x29f2461c5c9035e) (w 0xf7454849158606 0x262609e8a309307 0x30d24ebc531035d 0x153469e4a018ba2))) (q (q (w 0x7ac0f1857a94af 0x365c0e284d883c7 0x2a4602c805094fb 0x6ba57cc14f1cd9) (w 0x2c9e2cf85f9184a 0x365a2b0c56115b1 0x33f25a5c6190b3e 0x21ba35dcdbf0d76)) (q (w 0x2e3629e853f19ba 0x122b0ce9f0ac1 0x4c41134c358ab2 0x254237840298c3) (w 0x72e1cf81ca812b 0x2aaa1cfc5cf1811 0x84c6b7446f8892 0x69622481a49557))))) (q (q (q (q (w 0x3092604c5bd1d65 0xbb45324c258ba2 0x3de17480f694cb 0x15e251cc6031471) (w 0x19244ff457985d6 0x33ce3258eae93ff 0x29d2340c48b0d01 0xbac6d242e985d2)) (q (w 0x148e288852294eb 0xcd2688c5bd1ccd 0x168c28f43358a9e 0xe001815a8a3f) (w 0x218a0adc26509c1 0x9946df44e194ca 0x299614c8aea90c7 0x1aea19ac1eb0669))) (q (q (w 0x170c16f46bb84ca 0xb7c2cc858a95d7 0x34f60e3861a8b17 0x187430f85f913ad) (w 0xf742aa858093af 0x35be0a08eba9ad7 0x349c73483bd1bb1 0x14fc2bc4d759b02)) (q (w 0x1d1c2a44da58a82 0x26b26e2cd671b7f 0x171c6634bcf979e 0x794230863a9ba7) (w 0x14a4651857b0922 0x2d7453585530dea 0x389a651c6430bea 0x207c1098aab1596)))) (q (q (q (w 0x13442ab85e49597 0x376670f88468bcb 0x38363d980a51099 0x1eea710ce9710c1) (w 0x140c46e4e27814a 0x20fa71dc8371c63 0x23d2733c4fb0a06 0x3b02734c8450a06)) (q (w 0x1fba64acbad192a 0x2be431647218e42 0x24842518a7915a2 0x972736c757128e) (w 0x365a73ec5990b4e 0x3a3626885d9038a 0x35d2747c32b05e5 0x28c2504c76d1412))) (q (q (w 0x26240c34a3180c6 0x139421249899142 0x209c2a58b7689cb 0xbda5bbc129025a) (w 0x3a6e00a8019001e 0x26cc2d382191185 0x30da461c1650d06 0x13ec42a4c3783da)) (q (w 0x18c4594ea590b6 0x22cc27d88ac9d5b 0x12342478df29d5f 0x3ade1658e9e9d67) (w 0x106275ccce312d1 0x4a412f4ebd8062 0x161453c4ec18256 0x2902606c3a5181a))))))) (q (q (q (q (q (w 0x123c3b34ec389a2 0x7940d74ec9891a 0x12342478d3283cb 0x5942e88a4e9a67) (w 0x13440a18ace949f 0xbdc179878e9db7 0x30de61b8d809dbb 0x3b7e1478295144d)) (q (w 0xac427c85a71365 0x223c48f83130a7a 0x24844a384270856 0x2be44474ee18ba2) (w 0x251c48f8e6c95f3 0x10aa736c4a30eae 0xfe065824f007e 0x5ac771c0bd1dc1))) (q (q (w 0x5400c82f09dcb 0x3b9e187830b06f6 0x223c44383ad182d 0x77c48f48878856) (w 0x221e443888f084e 0x29e2000c1310001 0x221a175c2eb05da 0x2443c921128e)) (q (w 0x612180870416 0x223e246848f1a15 0x25c32b86770155 0xfd61fa8c4e8cef) (w 0x29e615d815114fd 0x38225a2cb450849 0x2d143164c1781a2 0x1f74258862d923e)))) (q (q (q (w 0x97c12c85a70562 0x5947624b458ba2 0x251c4908b45189f 0x3b825a2c5d70eae) (w 0x2f43ee84b1189e 0x23a42eb8757168a 0x141c4554b4591ca 0x35476d873a989f)) (q (w 0x23943778c171c4a 0x38fa5a2c853168a 0x32c5eb4e0980ba 0x389640b87dc97af) (w 0x21b42eb8763156a 0x2d1442988e511d2 0x2394133886c9c7f 0x2d165a28e3f10a6))) (q (q (w 0x1d42610c6a91841 0x186c2988e3f9c16 0x3b943a84ee98a3e 0x3b9616982ab1692) (w 0x1cec00e88870959 0x3ba405e80d501a2 0x19443ee84b11dca 0x159c2db809709c6)) (q (w 0x175c3ab8947101a 0x26c05086629dcb 0x3b94712886c9dd3 0x23942eb8763156a) (w 0x814765886c9c4b 0x23a471286ef04ce 0x214c5a2842311ca 0x11542e18cc6968b))))) (q (q (q (w 0x3ba476f4b45968a 0x3b2e2da85d89c4b 0x3b962e682cb0ae9 0x66c1828d6506bd) (w 0x3ade2e68eb69dd3 0x14a418287d3050d 0x1bac1f247d38b6e 0x3ba61828ee906be)) (q (w 0x16dc24683fb082d 0x3bb605787289dd7 0x26d2777c1550629 0xedc2bf49b599c6) (w 0x3bce15c86969de3 0x248418a84e90855 0x25a2274c2670d5a 0x3a9c1724ef5891a))) (q (q (w 0xd441f14ea797da 0x166c20e81931aca 0x15d404c812f0b02 0xb4c41e82270aa6) (w 0x814753828d1692 0x99c1058c750b6e 0x17d41468b5c86a3 0x2643e988208aeb)) (w 0x13a41a88575107a 0x2d222bac4a50192 0x16dc1028ea713be 0xfa7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3456759799952352037430425803351889702669139972),(1,767611684168205080676144578579),(2,130857387352239),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(20,103366240837765),(31,846844682090599971607034609671),(56,389300641935232441916208542080267184160785),(62,38388006895679902000422967),(65,16979255381),(67,1491011),(70,17114800369),(73,9445872513900345131181),(74,117661972979867),(75,67),(84,95508275970799701485330437),(88,7859128219301800099880),(102,25691666153878105062809606),(111,963869838073323654),(123,2804229396311381688324),(124,9445881516150320914622),(127,633902378027517763353822347440),(128,9482747982151360766126),(130,103372529090547124091396151),(132,11400340069371561164822),(137,309516142871316460355549650973),(139,633902378359595187678180262094),(142,169882667114549),(143,26643054691),(144,73752444958323253546483845),(145,140754200461495),(146,140204444623079),(154,1315075283132653572),(155,1315079681447600132),(159,14295670953),(166,810742502202318980),(172,17614360195764928077432756408097587204),(173,421971238626495623837783361260723659489286),(175,792729753027379335),(184,819750800968704134),(185,1035927981531660455),(186,1035923583082487942),(187,1035927981531652230),(195,9408663730893022838934),(203,76171181955672715442585733),(205,140204712648866),(206,1806001728584532012),(210,118211795378312),(213,3579082729299831611423),(215,102266259734690),(217,1711436584051941421),(218,1040449725718405270),(225,77380661434358717948068013),(229,1941645),(232,115463853326510728799461423),(234,2271892346101135253292025345753104),(240,128452426897000134244352014),(241,1153054011597119655),(242,860289795288826018),(243,127005875380399),(250,14610298719827592028177),(251,11363757331797856657444),(259,115465033918169381509677135),(270,76473634987712128721838227),(272,12580949705037439074324),(279,93089354384378223936118804),(282,1148557009375518910),(283,103366241058964),(288,1107989974220185750),(290,8523368650087397916807),(291,314474552489409757186391203893),(292,1153060606586691772),(299,77077913371529712034717864),(300,104465886920854),(304,1720444885033271358),(311,11274756136),(312,9076798003793396162710),(317,124826092160020613624643610),(319,132502493905031),(321,100617462030484),(323,972894631594893460),(324,9076798002144061571207),(335,37480611392548597035008028),(342,9408979020801566482594),(343,138551150149807),(355,140200551743650),(364,141299526475911),(367,139104933036273),(371,80273342496835),(372,32039854985043498058162180),(373,1540300898059345987),(375,99515802632276),(376,887298196832829572),(377,896305396087570564),(378,950348591616016516),(379,124804368744580),(383,1459208065542299652),(392,954875284611965060),(394,124825059254940277282226198),(400,12027736546106405347334),(402,1085494517682479270),(410,596759340149382546285063635079),(411,963883583378350214),(412,1035941177416278150),(413,1035945575865442438),(418,905316444975431813),(419,100617461989524),(420,1062960026334036105),(422,69823804988457783896965289),(423,1040442027324833961),(424,3434663252091717416809393219898621786249945141),(435,15053020595190753755202),(437,923326993851793540),(439,4612231004015783542840),(440,932334193106534532),(442,14462814841979846115358),(443,986377388634980484),(444,96768365756549),(445,119860593524899),(448,193520556818509),(451,1116992771199787093),(454,74357461319992925010313350),(463,130857387614409),(471,15237582624165011775561),(472,1153054008510218409),(473,124825649582289029129879566),(484,9408979023553700995234),(499,16107839688),(500,17047478486),(506,1540282755446136851),(507,14757823148216879308818),(513,981902380739747986),(517,76775866424604137023193254),(522,76473561092642294189170836),(524,990910679573102740),(528,77380587570808037050065044),(538,1121527164602957921),(541,999917878962077846),(544,135802303979668),(547,16711868629),(549,9445881521099197178046),(558,4612235524108555092024),(559,995412079304810661),(567,122060220833975),(568,12580949705037439189012),(570,9445872508949656731810),(574,1080990365681393766),(580,15385147574503101579341),(585,8523368657784919343254),(587,16913244372),(589,119687567288493311217205314),(598,77380587354603362118795336),(599,9298064316948259307644),(606,130857387475110),(608,12148088979),(615,120960709206217),(617,954855486489600040),(621,15839297700),(624,462804790350056340991316879557594156417028),(626,12618072902607129206866),(627,972888033719779497),(628,765083518084861017801781321750),(629,1121523314164293729),(633,1148550411634450594),(635,1153061707843035311),(647,139104395952316),(650,1040442026653720711),(651,210015244607582),(652,1117024657037123657),(653,810701265482457140),(654,9076838540037124972679),(655,14094442976435948740702),(657,309519165997544756919495245870),(659,1639371844329504812),(669,1135039063399170220),(674,14093884496543895789647),(676,13503521126143398363182),(687,1144046262788341966),(688,633902378470275652120437309614),(689,1144046262788145326),(690,76775681952659249403863214),(693,38388006967742993730805780),(698,1569466270613122306830944406781951352528529171938892226591),(699,5213203265182250307336608861823145),(700,30830486416546749686530052),(709,1139547611097366728),(748,134156258173092),(750,17114800359),(752,38386973855492675073204244),(754,140204444541135),(755,17181909208),(760,12987079838376689066064),(761,1720444882952609823),(767,74357940935341591244529842),(768,1144052860663316666),(772,1711436585125765173),(783,1153060608667254972),(785,9408812373322977894598),(788,14093884496541143916583),(790,63477573991950504935607605853692813374),(792,14295834771),(797,1153061708313116862),(798,1035927976699158551),(800,1107986125593870486),(806,139104932995288),(810,140204444647665),(811,1751936540138848260),(812,1585320401457291293),(813,1040455773166313607),(814,1787965337157812228),(815,37782326446705681700921364),(816,1751958533056086060),(817,1823994134176776196),(818,1720444882952609847),(819,120960574890165),(820,126035128795207673676472340),(821,136905037201604),(822,11400650838089163833364),(823,3547445),(824,120960709206197),(825,3547409),(826,1769972931565568044),(827,3099179116718851145732),(828,3252501),(829,127008023060627),(830,81919253839900),(832,4612068857384486019092),(833,1148522920622260386),(834,3514653),(835,3547421),(836,3383583),(837,3547423),(838,1108016365720461478),(839,3219749),(840,3252517),(842,3350821),(843,262474118076930293647676858374),(844,3252519),(845,252559716987521837668862312452),(846,3547433),(847,1040453574143418569),(848,14942340130748496445506),(849,1783483730447679532),(850,14647120165776485146642),(851,140203907670214),(852,1842030525603495980),(853,126035128804232467466305562),(855,4612235510914549776413),(856,227806659853984634505198206984),(858,1098981675453817005),(859,9076770979996205047831),(861,314470925933343354736255344681),(863,1080917242319282206),(865,3252537),(866,136905037242564),(867,1099010815397634221),(868,129661795582611912733114394),(869,32038784983802034472189980),(871,52782397054999),(872,3350845),(873,3187007),(878,1711436585126035507),(879,3252549),(881,3219781),(882,3252551),(883,33853944681730844303654916),(885,9445872495206566863053),(886,3285319),(887,92367097372725),(888,96768366002311),(889,3449161),(890,1153060609606951132),(891,139102516601013),(892,3318097),(893,2271904730338006202848682145497134),(894,14610298737421724516418),(895,1878068121400131634),(896,3318111),(897,1153060609002537147),(898,9408979023553701462238),(899,80273342496875),(900,756685010740740136),(901,900800198816596040),(903,14020088513048594579485),(904,99517748904069),(905,38386973855493776128655380),(906,16979878000),(907,17181909238),(909,1080981564085051433),(910,1148544912062750855),(911,136905708208309),(912,139099496538233),(913,954843394345042004),(914,1134987379439861884),(915,1143994578694602878),(916,1080944183911415920),(917,963850593599782998),(921,16712122584),(922,819735405523927094),(924,1035908187637710950),(925,80273342496864),(927,139104932995292),(931,3006791),(932,810728206269186100),(933,1108016912255041711),(934,80273342496784),(935,77078356151936474907336882),(936,1040435979809554582),(937,69521204589670400959856808),(938,1085494515534733448),(941,3121529),(942,9076770979996407218326),(946,940899719710366487994025615420),(947,1117012568181407864),(949,17181909223),(950,887309742778802308),(954,4686035998008270356542),(955,1116993323036344440),(962,1040455772025577638),(966,981897982156275784),(967,1040455772025577641),(978,968374537145360519),(983,100616656683143),(984,9445881516149314232496),(991,7708083209994908470912730255515686),(996,1932097572764819485),(1001,77380661434357070223974562),(1002,80273342496798),(1008,77380587593308439375839262),(1009,140204712902839),(1014,1085485721992159433),(1016,633901773564598946089993109666),(1018,1153060609002791125),(1020,948365436718558074480762478614),(1021,981901280825409620),(1022,38388007003766291043885087),(1023,1040449725517078678),(1025,633902378470284644474674446456),(1027,64986478234349958526271542),(1029,1585320400853270557),(1031,14021056788617746849869),(1033,140200014921878),(1034,9445872508948784226466),(1035,93696437038111870624899103),(1036,633902378470248625024578281678),(1038,981897982156251301),(1040,126457260343417),(1042,1144032512986611838),(1047,116560313360519),(1054,11363739317949035880468),(1061,9408663734191759048854),(1067,10939334696),(1068,135252682399907),(1073,11437445230550093045801),(1074,29319845718424220560777236),(1081,139103389122724),(1086,11437373169657520111635),(1087,959359089606967336),(1088,69823657410009289765077124),(1089,9445881516151260635312),(1091,68623971425745345577507974570825662468),(1093,65289410674555409059086468),(1095,9335047913926496256052),(1096,9445881521099398504638),(1097,138544975421456),(1098,413521845775871021164353986589),(1100,3579082729299630088214),(1102,1116972980930379896),(1103,139652338819167),(1104,824257697989820468),(1105,1585389670891167773),(1106,633902378027486212865582768290),(1112,140203907670182),(1121,9408879909722651959458),(1129,69825431593047),(1136,9297839136966555172918),(1142,1153060607593390281),(1148,98962422554676),(1150,59848580340443732211957862),(1152,6641575533350331662388),(1154,9335070422577039343748),(1161,12618036868861838114889),(1162,1139544861311606985),(1163,1080990366620917814),(1164,14093884498192558907423),(1165,1540282755446382614),(1166,314474552489409743442361442333),(1167,1720444882952806462),(1168,3383639),(1169,3383607),(1170,14093884498192760234015),(1171,3416445),(1172,1715924790651093072),(1173,37783433354953239219109968),(1174,4612235516962065334364),(1175,130857387319462),(1176,1153061708313116883),(1177,1130525566757953671),(1178,4612172460518827065373),(1179,103670074928321627548999702),(1180,1540282755446104086),(1181,11437260579666835972118),(1182,93694961032856553415680031),(1183,9445881522748330311893),(1184,12544348973408069525524),(1185,9408839395470833500310),(1186,134155586871460),(1187,3383679),(1188,38388006895683748747452445),(1189,38388006891176302372905013),(1190,11363464596172743024660),(1191,1116961435118477405),(1192,102266461036706),(1193,1067452076055724084),(1194,1067469668241768532),(1195,134702322122872),(1196,141303955292256),(1197,9445872512251077689564),(1198,11363865418738669363250),(1199,8006697641899207491636),(1200,136903760969800),(1201,119305065365576),(1202,119305065463880),(1203,977380080823631924),(1204,1148557009576755388),(1205,14094852773211485429791),(1206,132504641413286),(1207,227799103071384261606796066828),(1208,141303955308668),(1209,140204712886453),(1210,1967626492090101650065965082468369),(1211,3137889),(1212,4685968444013859700798),(1213,3468379745758919294996),(1214,3121461),(1215,119303454769224),(1216,141295700902008),(1217,9445818460256972906672),(1218,959370086871089300),(1219,3416405),(1220,5172611191345109347832277232549940),(1221,96768634462341),(1222,139104396001476),(1223,1544788004811014224),(1224,11363739315200122454036),(1225,3579091739247999860806),(1226,9076838540038265970854),(1227,3514721),(1228,1932097572764876880),(1229,1724931989905834064),(1230,386578382959305066761281567924922548912145),(1231,76171329628733088586154117),(1232,3449173),(1233,1148550411634532553),(1234,7933005284632488460420),(1235,29319919527918515348176916),(1236,29319919527918515213860884),(1237,631419243840446821342454792354),(1238,9445881522748867313852),(1239,8191327264457543041159),(1240,977381180335259702),(1241,1040435979809603750),(1242,77380661434358721370972322),(1243,11437233557518980341775),(1244,136905774579798),(1245,756686656652083240),(1246,900801844728102964),(1247,136905640345652),(1248,819737051435286580),(1249,136905573990583),(1250,1116974629257904180),(1251,1153060609002799292),(1252,1153060608666992819),(1253,139104663568468),(1254,140204713058524),(1255,1143996227424780340),(1256,1080945831702069300),(1257,23690420280),(1258,262470492037476332793191841836),(1259,633901773675301922483006193826),(1260,1080973868241920017),(1261,1153058408301519029),(1262,77380587543757845942968422),(1264,4464503925739234983958),(1265,1153060609606779061),(1266,9076901584935490994326),(1267,1103508914581086358),(1268,134156258173124),(1269,544965795038658580),(1270,14093884491595489370191),(1271,1148522370866495638),(1272,104465886945415),(1273,1139537711465832610),(1274,1108020210789826710),(1275,1098981675453816980),(1276,972890232944377992),(1277,105015844151461),(1278,3416373),(1279,1148554810284761257),(1280,1071983717189468310),(1281,119305065381960),(1282,2040023),(1283,1107986124788383891),(1284,596756922297729810627153903748),(1285,855784546259771542),(1286,999917878961823879),(1287,3579082728199984545812),(1288,3514709),(1289,132502493888648),(1290,93091900341310668878880788),(1291,13490266275),(1292,3449209),(1293,140754200477909),(1294,999917878961578119),(1295,3579091735399373381661),(1296,1720444883154198590),(1297,116010759012502),(1298,1153060609002946736),(1299,1819512527466643500),(1300,140204444647640),(1301,1143997327339405366),(1302,1144045712428294318),(1303,1153060608667254963),(1304,1085478022726099108),(1305,99517413531784),(1306,115465033918152339079282710),(1307,4685909891720206073878),(1308,9334935305787561263156),(1309,85838345315539249942134796),(1310,968374537145335958),(1311,3579091739247865643028),(1312,124259109773476),(1313,132502493905032),(1314,1040445326731427912),(1315,3166850113202627131669033295454382120826470417),(1316,309521885637763895933809229853),(1317,14020088513049399885853),(1318,16712122581),(1319,69823804974946435258982534),(1320,1098997070630109317),(1321,1157562007659987028),(1322,75566866777478066511241399),(1323,9076883578784056991945),(1324,3449175),(1325,16711876791),(1326,314473646385412919117069566022),(1327,9445881522749001547998),(1328,314474552489270129104999727135),(1329,14020088513050473570349),(1330,15385147554160190070813),(1331,9298258023415256023236),(1332,9298240007365532655749),(1333,1139514621721690274),(1334,1878069772278267964),(1335,4612235510914550038588),(1336,4612235510914415722556),(1337,11363464596172743024676),(1338,262474119257666047147497807878),(1339,1121496924677243028),(1340,93696436745360302525505577),(1341,140750106255527),(1342,9003074081739819614376),(1343,11437260579666835972134),(1344,1589840495638200382),(1345,38388006895682650443800607),(1346,529876724821038440307671826487),(1347,3514711),(1348,215426352397754669868924583958),(1349,208924121587804),(1350,1711437685778645084),(1351,12544222866021097578525),(1352,7416482921626991706247),(1353,4612172460519632535612),(1354,1148548762367180998),(1355,1540282755446382662),(1356,1585329197751697481),(1357,77380144857956366622785709),(1358,4685909894469455069254),(1359,4612235505416387600413),(1360,1148555905367113890),(1361,1585329197751713809),(1362,140754200477877),(1363,3121493),(1364,16711868617),(1365,12282404997),(1366,314470321470415540720478142508),(1367,17114800343),(1368,1098981675453816996),(1369,604184562976222496840935071894),(1370,3547447),(1371,1040433780048076967),(1372,1099005316161675397),(1373,37783433282889047305846804),(1374,126039814412337926889947189),(1375,1711436585126035539),(1376,114860497212369227316109332),(1377,8523296573793340145704),(1378,103915996954786),(1379,1711436584052219964),(1380,15385147560759206117436),(1381,77078171684472096365379704),(1382,109958746873937),(1383,124259109470341),(1384,113945944395045975534002214),(1385,1153061708783009975),(1386,193529012559964),(1387,1531332181376016466),(1388,9445881522749001547966),(1389,12618144956902162473030),(1390,819708464737198134),(1391,11437233557519181594646),(1392,9002984002601855647837),(1393,3579091736498750930966),(1394,972894631594852533),(1395,38388006873161902185701407),(1396,1878069772278399068),(1397,139104932995303),(1398,9002984003701568995476),(1399,9371909852130196578344),(1400,75566940623001156706558099),(1401,226505905651792),(1402,1121500773102297223),(1403,139104933019879),(1404,7748727289401961281181636551303190),(1405,55010810828463085493854261),(1406,106390158108042179981795401),(1407,1121531559225753652),(1408,17181909193),(1409,140200014823574),(1410,4612068855185597153309),(1411,1153054011731583152),(1412,38085074311364760144543774),(1413,116556621946973),(1414,4612235510914549719069),(1415,16711999701),(1416,314474552673922235021151223861),(1417,16711999703),(1418,1040432131183288470),(1419,12544348967910376710164),(1420,14093884496544566927454),(1421,12544348966810663755796),(1422,2576128490155799620174094440783916),(1423,1108012516356202662),(1424,136904701427878),(1425,15089819494550180372486),(1426,972895730301067411),(1427,626473529050466815860840693922),(1428,103915996954748),(1429,1099008066618425413),(1430,74356280534697629862477956),(1431,614092010897345138692159750264),(1432,1144046262788087982),(1433,119311306784854),(1434,127005875388591),(1435,954832945628569655),(1436,9335025395928628043977),(1437,9076770962401871954055),(1438,31133234447846165530722324),(1439,14093884498192089145375),(1440,14429905059),(1441,60450977016723968843382839),(1442,76776124638478873618284631),(1443,16711999704),(1444,139100905914530),(1445,633901773675279404484332454056),(1446,1040435979809603759),(1447,3088727),(1448,100617126486151),(1449,1148550411634393254),(1450,4686035992510107934751),(1451,140200014921894),(1452,1108012517093662791),(1453,126457259958313),(1454,1153060609606951100),(1455,8855473099851636269140),(1456,1035945576267300947),(1457,819750800968704151),(1458,102767844923409111796326482),(1459,1108012517093875847),(1460,1121530462130192438),(1461,124807187701924),(1462,1153054011597389993),(1463,12550840489),(1464,124806717800596),(1465,118211795779765),(1466,77380661420849018577494191),(1467,132506654630014),(1468,127008023036070),(1469,1040432131183132807),(1470,1080963973643952151),(1471,74958086852117661016039479),(1472,42540468498609103542788855944636022918),(1473,1040435979809628310),(1474,8523368653936024158343),(1475,117659959222405),(1476,74357940935336641697374386),(1477,9408663735841026490518),(1478,75262347457872778935148598),(1479,140200014946454),(1480,141299526451350),(1481,136903760986196),(1482,1139528917520589001),(1483,12618036868861838041110),(1484,9408947495606255190178),(1485,12544348966810663952413),(1486,77380661402830222021550246),(1487,135255904018630),(1488,73752444949314401467441285),(1489,4686035992510107918365),(1490,1116992775226073129),(1491,1116992766971650089),(1492,132503634845858),(1493,9445881521099733975103),(1494,131954818097193),(1495,1135007169977704471),(1496,1130537662727880868),(1497,14093884498192089202719),(1498,1121500773102297238),(1499,140754199961781),(1500,9261373529272213880982),(1501,1585320401255964703),(1502,12544276913065118244884),(1503,572010485097603134),(1504,1148550411634221218),(1505,1585336894333083677),(1506,14093884489946423025695),(1507,1121528263174127700),(1508,38386973864503724162400276),(1509,77078171589914098054824056),(1510,5192928284428571947153069450952824),(1511,77380661434362020106969276),(1512,139652943814862),(1513,262463237744553761983627837444),(1514,9076798002144061571095),(1515,93694961005834405560000519),(1516,1144034165945630846),(1517,1148557009710989502),(1518,65894390187793823386845316),(1519,208924121587772),(1520,42208120924934707934597519956265025686),(1521,208915598762076),(1522,9335043411426850447508),(1523,1711436584052031547),(1524,1711436584052023325),(1525,110512731136164),(1526,1148557009576886460),(1527,9408979020803647135934),(1528,12617996332616565121031),(1529,9408924967160140701858),(1530,103915996545052),(1531,139100503318676),(1532,9445881516150924902576),(1533,1153061709319864501),(1534,100617461981308),(1535,1157525168114761782),(1536,4686036004055785652309),(1537,141295700902000),(1538,9445881516150925017278),(1539,134702322122836),(1540,124258304303237),(1541,9408924972110828986569),(1542,945892588104301574292467490895),(1543,108312969494662),(1544,968378385771700374),(1545,972894630990749843),(1546,633901773896676362166604251298),(1547,127005875314835),(1548,76171329628733088586154132),(1549,75262642858011976906588310),(1550,277331515939624790701357154348),(1551,277331515939624790701357154365),(1552,277332120402588641210264829996),(1553,7859209280796557983878),(1554,1085494518957400239),(1555,1148557009375109293),(1556,981902380337037398),(1557,1153024870982221999),(1558,7969961829224622252167),(1559,1531274456948449348),(1560,633901773564576418746745725097),(1561,9445881516150924878000),(1562,140203236188335),(1563,9372026980361433440425),(1564,1585381974309847132),(1565,9150670547930928717944),(1566,51176616625322833748344866122240245766),(1567,1144052852139499615),(1568,77380587633871627650302125),(1569,4686035998008270356540),(1570,4686035998008135876639),(1571,136905774579814),(1572,122408425186410819356295234),(1573,119688342092277903713206338),(1574,77078356160951919157158050),(1575,109959283875936),(1576,134153036538019),(1577,1130537659036631188),(1578,92365352788008),(1579,9297978721614351212598),(1580,1080983771162443888),(1581,77380624486822979638263982),(1582,74357461319984127709347974),(1583,8855410046163284967560),(1584,93089501971846011145265193),(1585,972891882211819653),(1586,1711471770639106140),(1587,119860593524832),(1588,1144052860663341242),(1589,74357424264358147099312296),(1590,96218610172040),(1591,4686022494356415168604),(1592,1720444885033402462),(1593,77380661420849022000152751),(1594,9445881522748665798861),(1595,117110136520868),(1596,12101960372664677203976),(1597,56494461720633270579879148039428415549),(1598,1585320400517718047),(1599,9076649365212134449314),(1600,1711498158918041660),(1601,1148538315999994054),(1602,9408947495606859612358),(1603,1076486768202145926),(1604,122608969900183),(1605,1121499673456427156),(1606,1153058410315284695),(1607,140754200461527),(1608,756658070088245288),(1609,1121515615501860904),(1610,131954818482297),(1611,3088737),(1612,207264452165724),(1613,1098995419684708530),(1614,89618654298214),(1615,16712081624),(1616,1585320401457192977),(1617,77078356138417978839834786),(1618,1153054009718317232),(1619,15975150612950527803412),(1620,15975623494759893843988),(1621,756658069148606504),(1622,756673463385301032),(1623,16711852215),(1624,17114800344),(1625,4686035998008270037021),(1626,9076798002144061571255),(1627,314470925933356883129806602257),(1628,37783433305411993916276796),(1629,309521886228244376420044210193),(1630,38386973864499874327928852),(1631,17114800309),(1632,1134999471584419880),(1633,7932856639454627004456),(1634,3579091739247999860758),(1635,139104933036248),(1636,16980582616),(1637,37782510954696409709248534),(1638,38386973864499874328125469),(1639,4612122919274464043068),(1640,207264452165712),(1641,4612122919273994035229),(1642,4686035998005518393373),(1643,756674562896945192),(1644,4686022487209388245054),(1645,42540427918933105754469548990692835390),(1646,136905171460193),(1647,131404995559591),(1648,1724947384947671100),(1649,1148557008704086178),(1650,3579091739247999885334),(1651,262470492295739760873408970758),(1652,1139547611097399479),(1653,999917878961954963),(1654,140204444623064),(1655,3579082729299831414806),(1656,115458614451231731256582184),(1657,1148557009375518882),(1658,7785431311700773118084),(1659,1035950523265114246),(1660,31133418946813199999639574),(1661,4990042280206309504225034221305990),(1662,14093884491596093440062),(1663,972895180478136453),(1664,12618009843415648755743),(1665,77380587606845629893542076),(1666,1035941177416278159),(1667,12617996332616766644255),(1668,118209647952019),(1669,981897982156111924),(1670,1035925232349929606),(1671,66801121450496542247518344),(1672,954873084783272105),(1673,972895729294057607),(1674,22885113912),(1675,17114095670),(1676,9224480056519031406770),(1677,9003002018649834406021),(1678,9445881516150320775343),(1679,9445818463005886242992),(1680,9002898420463094104198),(1681,118211661512887),(1682,1153058410180960457),(1683,127006882062505),(1684,309521583221868576985877766166),(1685,139652943691981),(1686,999917878962151559),(1687,4686036005155297280092),(1688,136904700715105),(1689,9335047913926496272438),(1690,16711753911),(1691,77380144857966262831538351),(1692,4686036005155297280085),(1693,3579082729299630284831),(1694,77380587633871624093409445),(1695,1148544913740783817),(1696,103366241099924),(1697,9445881521099398504670),(1698,990909029500354708),(1699,1135026966690889852),(1700,120960574890117),(1701,131956831363145),(1702,1035947774888738918),(1703,93090424327065744601137181),(1704,99517144924307),(1705,134155922342052),(1706,206716306645045),(1707,628947897750357090497287733383),(1708,14020097521897922011165),(1709,14020088513049064284205),(1710,1067452079008948356),(1711,9076901588234025877654),(1712,126035128795205474451865645),(1713,113944468601473584639393799),(1714,1153061706366836926),(1715,12027736547755672788998),(1716,1108016365720846375),(1717,9445818447062430515375),(1718,972888031773245588),(1719,1139543212043968681),(1720,1108020211259728038),(1721,1711436585126027349),(1722,72846303991423745291264162),(1723,17181909205),(1724,9076770979996205965462),(1725,16980582613),(1726,9002984002601856114836),(1727,1585336894333091871),(1728,130857387352233),(1729,73752813879688980986101892),(1730,16980582615),(1731,139104933036245),(1732,9076770979996205637767),(1733,9076770979996205891767),(1734,7969930299079227113605),(1735,1153058410315055285),(1736,1135039063399170237),(1737,9076798003793396162695),(1738,16712081609),(1739,9003074081739215569064),(1740,1153054011597381808),(1741,16712122609),(1742,963883583378350217),(1743,135802303979684),(1744,193529012559952),(1745,1107986125593845895),(1746,314470926228392185669124931588),(1747,77077913330979720920375458),(1748,15839297573),(1749,9445818463005751771311),(1750,1098994319703179412),(1751,115457101755155197662257183),(1752,141304357847136),(1753,140754200223925),(1754,9003029038047702581397),(1755,16711868597),(1756,118211795820692),(1757,139103388999853),(1758,1035941177416278183),(1759,12064675088394053337134),(1760,140204444647625),(1761,117112082866324),(1762,2271904729128305565936462770585606),(1763,14093884498193632993367),(1764,810742502202318997),(1765,118210252169382),(1766,1585335794821480533),(1767,1711437685778645052),(1768,9445881516150924640365),(1769,139104932790455),(1770,17613609726801645310645872814238875652),(1771,6973693518111164391586),(1772,819754093932625941),(1773,14093884498193834369118),(1774,1099010815397568681),(1775,15385147574503235821645),(1776,9408965512753543889085),(1777,193528073035870),(1778,119989097627488584571437060),(1779,972894627567829125),(1780,968384432145875092),(1781,1080925488924762133),(1782,9408924950117509046324),(1783,132504305901737),(1784,64080595611985658938466468),(1785,981897982156013608),(1786,940927521757099717952000139300),(1787,127006747828393),(1788,1085469776657326242),(1789,103366375415977),(1790,9371837802787327950950),(1791,5571340099208631459860),(1792,77380661434359819338956990),(1793,819717261098623030),(1794,119860593524764),(1795,72543519098171279923511432),(1796,1116985626119446648),(1797,105015642783906),(1798,900818887225442325),(1799,1040440377856041110),(1800,12987264485961545457704),(1801,1040435979809603753),(1802,6641507992001781465140),(1803,619027450555899340452879679642),(1804,99517145038984),(1805,14093884496544566591535),(1806,1153060609002799300),(1807,819701865049923605),(1808,1144013269855019029),(1809,1116958684795887703),(1810,262463237855265752723526688774),(1811,1035883995092918293),(1812,534834832244561308931960004690),(1813,9076897063191639670932),(1814,32947139568993738032529436),(1815,810717758291107892),(1816,126451958153257),(1817,1824030971037630470),(1818,7748497017140850126479068299509812),(1819,139103388934313),(1820,9076883578784056729766),(1821,126455112474720),(1822,77380144848943670346776751),(1823,1040432130780577942),(1824,1116958684795871317),(1825,1116958684124471319),(1826,995412079304810628),(1827,140204444647573),(1828,1135000024628928636),(1829,73752813879686781761519748),(1830,1035937327917416615),(1831,141298586927240),(1832,60449870063460758365732919),(1833,7379517332450462810184),(1834,69516998200531961523093559),(1835,136905574113496),(1836,9445854478608161480873),(1837,1157562008867946598),(1838,1116958685869645905),(1839,623995533130283236387110584452),(1840,7822338331541218074789),(1841,132504910110884),(1842,122610379292876),(1843,131952670613607),(1844,1144040760464621689),(1845,69521204585161854402232454),(1846,933476609773169363827777011767),(1847,16577495204),(1848,1035927981732978822),(1849,38085074311364760010285086),(1850,74957828471585545730539573),(1851,9150125545847375175733),(1852,279805582297442758076450619465),(1853,1076477972109123721),(1854,124807321936022),(1855,74958086852117661686865951),(1856,74960115971435126881706066),(1857,9445818463005617758384),(1858,900820540922560584),(1859,72539681684450008650891319),(1860,60450977016729465528950815),(1861,11812544675),(1862,9003074084488598683816),(1863,8523301094991194112132),(1864,37480611392548597034950684),(1865,76775977105068577468563553),(1866,41208501998673611033186379119163007007),(1867,1143983580289343509),(1868,21103786620225480697445307646606786604),(1869,124809201172684),(1870,77380661434362020241326242),(1871,9445881522749001294014),(1872,633899657538379061644565561512),(1873,1121523315975774305),(1874,1080990366486700084),(1875,633902378470266645468119695522),(1876,77078356138431724748464290),(1877,1121515615501746216),(1878,1080956828496298056),(1879,1080990367828877384),(1880,103065095523207542730907665),(1881,9335047913926496157736),(1882,9076838540037124710535),(1883,1153061709319626935),(1884,9408979022453518598306),(1885,139104396001444),(1886,8117540287062857785477),(1887,102265924141192),(1888,135252212474006),(1889,127007888842916),(1890,131952670613600),(1891,131952670613532),(1892,9335169515514951745656),(1893,139104060498084),(1894,1040435980078080166),(1895,1144046258022760569),(1896,633902076238798201873140531272),(1897,633901773564576404450543910984),(1898,1080962877890699316),(1899,77380661434351572733100194),(1900,11342733384),(1901,127007888580741),(1902,69822218352273219801628804),(1903,14905446626656480772125),(1904,1022608294668062850242652594198),(1905,1022608294668062863439006777431),(1906,9408979022454189383842),(1907,119861063303365),(1908,5192928284428276673146001758109832),(1909,1139531116745236676),(1910,8855396504023824629872),(1911,1022569605757958913582919131158),(1912,77380144857966263838302384),(1913,17614339905927684190041041413173665798),(1914,9408979022452713234620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d43e985030f99 0xf0c37880748aeb 0x154c0a7863b03e2 0x1ab45a482d3062a) (w 0x16dc10283511d4e 0x1f7c25289dd04ce 0x90c31285750c7a 0xd46102818c80eb)) (q (w 0x1c842bac129024e 0x26441e407580ea 0x313477a463d851a 0x3fc25d46f19c02) (w 0x273431d848d0c2e 0xb4c5a480ff8aa6 0x1f4e2db82051d4e 0x3b943e985031055))) (q (q (w 0x1f4e2db84231a2e 0x20442e682cb0de1 0x16dc21187d310de 0x2ddc4da407580ea) (w 0x14a474646f18c4a 0x185c6d58bd88fa7 0xbd24efc48d091e 0x106c20c83fd19fe)) (q (w 0x264097815f13be 0x3242748229044e 0x16dc121820b04ce 0x1fac211889f104e) (w 0x16a412d44e9851a 0x303c20e89df8b36 0x34407280e10316 0x382c0ae89f11416)))) (q (q (q (w 0xaac5a484e910f6 0x13a610288270b6e 0x13a441385011da1 0x2f660648eee89d3) (w 0x13a647a84e91cd1 0xb1c5a4842301fd 0x345e15582a312a2 0x345c700cd4b1165)) (q (w 0x15d440d4d1788a6 0x2d747004d179a2e 0x345e2fa8d1708a6 0x38062c08d6507c5) (w 0x1e663cc83d71159 0x345e68b84531041 0x206c746cce31dad 0x16dc2118d170de2))) (q (q (w 0x3a9e28088b89a2f 0x3fc0d74ee588a6 0xa8c3f982c71752 0x3fe21182a90556) (w 0x3fe07f85f516b9 0x3b4641385051da1 0xaa4768813f1089 0x36ec2a781ae9da3)) (q (w 0x134440a87030af6 0x209c76888f50a52 0x8e2768c8610552 0xb1c6264eef8272) (w 0x9941374c4d8556 0x193622a864c9deb 0x1bd470e85f71dcd 0x3bde2fb86f49c3b))))) (q (q (q (q (w 0x38ea77cc4510bcd 0x12b277dc5b70fa6 0x239441b8efb0a1a 0x107a256c567101a) (w 0x38f26e4c4df1b92 0xa8e1518b491752 0xaa45ae85a31935 0x2d244eb4e3d8b6e)) (q (w 0x12342478c6693af 0x6ba77ece1d1df7 0x17e471b8df91b56 0x2ce26d5c5290b3e) (w 0xcc427c4b3988a6 0x3aba6fcc55b02da 0xdec17a4d4b9a96 0x3bfe49e87d89d5f))) (q (q (w 0x159c41b8d1700e9 0x1332780c5b70de2 0x275a781c3cf090a 0x1fe451a4d339a66) (w 0x1fe615e80c9126e 0x3fa49bcdbf0641 0x2d2a51ac8451e02 0x2d2e4e382ab0552)) (q (w 0x131a6dfc5290b6e 0x3c162398f0193a6 0x28d651a84a31b7e 0x1d603a85671a2d) (w 0x87c768821f01fd 0x27743e98ed29b7f 0x36fc281850d0e42 0x14a45a547218b6e)))) (q (q (q (w 0x11cc2518f0093bb 0x16dc51a872113ba 0xc3c3b686408e43 0xaa46e48ba50fe6) (w 0x168413785b70556 0x271c51785970b3e 0x2152517c5290dea 0xaa43e98a358a06)) (q (w 0x21825a5c26f0dde 0xac45404dbf9b7e 0x1fcc5d482e5098e 0x17a46df84a31936) (w 0x2d7438189ad0b46 0x11cc29485b71696 0x1c842ea86ef145e 0x175471e84ac8e07))) (q (q (w 0x2a8c3c344ad8e06 0x1c8664884c68e07 0x338c517ce671071 0x23ba540c7ef108a) (w 0x242c6718b4b9cce 0x105a648c4ad1036 0x14246484dbf88a6 0x19da540c4ad1502)) (q (w 0x17245174c9187ea 0x66c4b48eb31d3e 0x28be2db87ef108a 0x108c40d8ed71695) (w 0x28bc2848a81095a 0x36fa517c4ad1502 0x3b3a540c61d0b42 0x1c0a517c4ad145e)))))) (q (q (q (q (q (w 0x175c3b089970946 0x19725a5c83f04de 0x28404d858917e2 0x2754098822f044e) (w 0x2d245e181cf0dfa 0xbac146881b0f82 0x17cc28484a30702 0x303428b87630cde)) (q (w 0x1d844cb84a30996 0x175c3ab8921128e 0x265c55187828263 0x1f9425185d70ec2) (w 0xaa45a58ed50262 0x4c43778ed48263 0x4c62568a2f0552 0x265c26384731501))) (q (q (w 0xc142db85d70ec2 0x20fc25185071062 0xbae1828dbe845f 0x18742d0879b13b2) (w 0x265c26384cb08e6 0x128c2eb85b70ec2 0x14242568a2f0262 0x4c451784ad045e)) (q (w 0x216c37b88748263 0xe0629084d6845f 0x9a4117c509045d 0x1bde0b789b28a2f) (w 0x4c4377851704dd 0x31443f94131895a 0x12b40988ec48a2f 0x12b625887f88263)))) (q (q (q (w 0x265c3814a2f8fba 0x108c57785d70ec2 0x4c4328883f0c8a 0x2a0632881308e07) (w 0xc143338d491209 0x134426b86131547 0x15f629e857c9697 0x303631381df0a91)) (q (w 0x29d2628c585123e 0x36fe2128427007a 0x325423e83051695 0x1c0c28186510b6e) (w 0x194441f47038262 0x372648f89129697 0x8ba6a2c3051a89 0x1bbc13782691502))) (q (q (w 0x1d447a422f8e06 0x153c4eb47038ca2 0x131c1e284730b02 0x1d271ec6510996) (w 0x3b9427440758ca2 0x13a6381865100ea 0x3bb2381c15d12d9 0x19445b64ec5816a)) (q (w 0x3b3e1e2852916db 0xd7a6fecdfd10f5 0x22cc768c30508a6 0x18c1af4ed39d5a) (w 0x1f3a76bc30508a6 0x251c6e44ee5827e 0x4fc4264dc99242 0x35b62298d6c9ddb))))) (q (q (q (q (w 0x37f26f2c0c31bc9 0x24526fec313062e 0x1d407f49158b4a 0x3ab468b8ee880eb) (w 0x138c32280751a96 0x8bc2808ed909f6 0x2184274890a81ff 0x28da274c4fb09c6)) (q (w 0x8bc15e80c91d9e 0xd6c0f58e4c9a2f 0x289418280631486 0x140427188671362) (w 0x290a4d8c2050ca2 0x14a45a4806303c6 0x26c468b87e10fae 0x1944280822f0106))) (q (q (w 0x13a411785011db2 0xf1466847e181fe 0x21d41338ed30bae 0x1f8428084fb10b6) (w 0x3fc27447e1845e 0x1d207fc7e10946 0x1d632285b70de2 0x206c75c82671e09)) (q (w 0x13a6477885b10ea 0x114c3758d6507c9 0x19146a58ed70336 0x191411784231d1a) (w 0x141c76c46f180ea 0x8bc2db84e90de2 0x66a03ac07501fe 0x1f7c2e48bdb0f96)))) (q (q (q (w 0x3fc03a8499094a 0x13a613387f880eb 0x21bc42a87df11ea 0x21846aa887a8de3) (w 0x25ac6aa8ee48fc3 0x123c40e49b1845e 0x3aec26b87f51b56 0x13442948b5d138e)) (q (w 0x19442db833d1862 0x260c3aa8d32903b 0x26c440e886700c6 0x24844a38a190fc2) (w 0x1bc471e872d0e62 0x8143288e8b113e 0x207611785b70846 0x242c13387f90fc9))) (q (q (w 0x1d440e885b10ea 0x265c6f147f981fe 0x1f8445c87611dae 0x3bb427487d68fc3) (w 0xc14747835a89d3 0x3b6c22980630c62 0x141c11784e9103b 0x13a440e886689d3)) (q (w 0x141c76c87e10de2 0x3fc03a822f0ff2 0x13a628388b881ff 0x108c03a889f01fd) (w 0x21d4283886680eb 0xe4c1c784d681ff 0x3b0c093881c8de3 0x1d409f822e8fc3))))))) (q (q (q (q (q (q (w 0x5448a8b3880eb 0x3bac1ad83b50676 0x16dc22980631dae 0x108c6a587f9860a) (w 0x13a44854915845e 0x260e28387c089d3 0x123c1f149b18f66 0x2db42bd83b91c3a)) (q (w 0x2ce629482050ca2 0x30c611784230ff2 0x3c00a82f709ad 0x1bac1dc80191dce) (w 0x19445b6857b0fea 0x1bae29485b7040a 0x3b6c38a8a0909ad 0x108c618852909a2))) (q (q (w 0x159c03a822f0b6e 0x30c675388f49413 0x334642a85011099 0x3b3248aca091229) (w 0x18c68bcebf058a 0x1a0c61b4d3382ca 0x1f8419b801313e2 0x349c26883bd1c6e)) (q (w 0x1d450489151b02 0x399a03ac423045e 0x8be03a88dd1502 0x238a48ac2bd0fb9) (w 0x1d44558b3909fa 0x8be11784230ff2 0x8145b68d1f1df9 0x23723fcc5290ca2)))) (q (q (q (w 0x29f2117c22f00ea 0x1ec33b4a098c2a 0x8bc3228b448cef 0x105253ec0750262) (w 0x1cea20ac2a90b6e 0x51c0a581af1bf2 0x110411b8217042a 0x3bec40684d11936)) (q (w 0xaa411785b7082a 0x29f405b807514fa 0x29f628388e2882b 0x1cea3fcc0750ff2) (w 0x1fe420a4a8180ae 0x4c203ac0751156 0xc1426b8aa30c26 0x8bc3f084d10b6e))) (q (q (w 0x3643ff407580ea 0x13bc54d81ae8263 0x167c2fd85fd184a 0x192c2a58bc10896) (w 0x27944e1422f8596 0x96220ac5d3089e 0x17c6f347f99b7a 0x2e605c87108fff)) (q (w 0xbc24f2c54d173d 0xa2c5d44a9b98c6 0x5446ea428b85ca 0x2ce61c485269547) (w 0x13c4277804f02e1 0x24345bf8876968b 0x11c45cd4b7f8106 0x13c1314471814a))))) (q (q (q (q (w 0x14c4155861e9737 0x213c04188509937 0x35c62c68d709a3f 0x360603a80830e45) (w 0x36ae1698a0b1691 0x362a6eac3bd0afd 0x20c3fd4d8b8ba6 0x16344ad47fb9852)) (q (w 0x165e2cb8bb892b7 0x10ec21f8469097d 0x2ee618284da88d3 0x155e2ab832d1529) (w 0x50455587af0e15 0x8644a84de38982 0x118c24a4de784be 0x37e62df8419083a))) (q (q (w 0x38f6353804f1161 0x2d6a630c29718c1 0x16a46be4e4d897a 0x16a421c4e8b8b2a) (w 0xbd421c4e8d8b3a 0x20c4344e8f85e6 0xb846454ea790d6 0x2bd2766c9db0426)) (q (w 0x276c76682ef05b6 0x39c0758e2a9d9b 0x171c2d98ecd1d9f 0x3b4e52985de9d9b) (w 0x3b4a772ca530bcd 0x39c4094ed38b8e 0x232c7728ed30b2a 0x16b62d68af69da7)))) (q (q (q (w 0x2bde2d780e71385 0x5ac3a881ed1401 0x3a8c6384ee5833e 0x1da415889471cfa) (w 0x213c3da8d591292 0x3b4c2518af71d9a 0x3b4e2d688c89d47 0x13ac4fa4ea39d46)) (q (w 0x22ec5c984150bc6 0x22f42e38af71d46 0x17ac58688bc882b 0x22ec766884f0962) (w 0x13ae3da87d901b2 0x232a4fac2191751 0x33a2275c4eb011a 0x13ae27588c901ce))) (q (q (w 0xb7e2e382df1191 0x2bde20a8505117d 0x86c100898b0e45 0x20144f8825d1836) (w 0x232a275c4eb0b8e 0xb2c3da87d919aa 0x213c57b883309d6 0x229a16fc2df1d9a)) (q (w 0xb7e45e82df1b2a 0x182c275c5ed0a45 0x13aa2f6c48717d2 0x13f445f44eb8bde) (w 0xb7e16f88c5082a 0xb7e16f8d35114d 0x249c20acd590f69 0x3b724c5cdc70ef2)))))) (q (q (q (q (q (w 0x5940c787af00ba 0x1745404af7982e 0x20c03a88bc9503 0x27c416b8b509837) (w 0x18c182881d1cd6 0x31fc7778e0a903b 0x13d2674cc110426 0xc9c751c129025a)) (q (w 0x342a766c8090b9e 0x3b7612b84b9096e 0x11341aa8d891535 0x2a6e19385cf0cf6) (w 0x3ba642880751a3d 0xfac23984111c51 0x13746ae866a8823 0xc0c29d466b8b5e))) (q (q (w 0x191c5804d5d89b2 0x4a47498b208c8f 0xf545714e29834e 0x14a47654e93862e) (w 0x4a4009838c9d97 0x4ac63b438d825a 0x33dc21f4eed824e 0xfe42e980d908de)) (q (w 0x140c42b4cf78892 0x190c5ae48578a02 0xfc42044eef8bea 0x49c5204efb813e) (w 0x35747374a41825a 0x2c0422b86530bc6 0x2a2418b88010b5e 0x82c09681270342)))) (q (q (q (w 0x3bd40aa83ed0106 0x4c00680170e12 0x1c2c089801a9513 0x20c4118a89142e) (w 0x4c00680170192 0x2a2632487168227 0x203400d8cd50e4e 0x4c0068cc71046)) (q (w 0x1cac22785c5002e 0x5c00687cb0226 0x33543d341138026 0x209c327880d1046) (w 0x1c8c22a85b11452 0x35dc00b8013001a 0x3400b81130e46 0x206a089c7cb0026))) (q (q (w 0x34089889d09f6 0x1c226aec013002e 0x4a46ae896d0a06 0x5c0068113113a) (w 0xce42214d5d8026 0x18e431d85a10aa2 0x14043854efd8b96 0x34089889d1aba)) (q (w 0x1ca2089c013002e 0x3400b84fd1b36 0x20026aec5c70026 0x3439a8d5d1a6a) (w 0x22726aec0170026 0x5c0898d5d10ae 0x145a089c013001a 0x145e3f982a90b72))))) (q (q (q (q (w 0x16cc09681271b69 0x16cc11e8c77067a 0x1fcc0958857103e 0x206a089c1270226) (w 0x285c6ca870909fe 0x215c40f81131002 0x44e009800d002e 0x4ae09681271289)) (q (w 0x1caa42bc4fd0e71 0x1ce24a2cd811682 0x179419b4a178226 0x4a40098e291642) (w 0xcf408988110846 0x141c44e45e58ace 0x4c00680170bca 0x113c5a388108bcb))) (q (q (w 0x1cac283881f0226 0x4c00b800d0bca 0x2c8622484388bcb 0x4c0068017142d) (w 0x24ee133893a942f 0x13d427881010bcd 0x4a408988110b86 0x1c22080c1a7025a)) (q (w 0x44c408834f0a12 0x179440081ad0342 0x4c00b800d113a 0x261c4938ac0825b) (w 0x4020d0c5d70eb2 0x1794400812d08ae 0xaf435d41018ace 0x406080880c825b)))) (q (q (q (w 0x1d3a0d3c5cf0e71 0x12fa1a7c2130b72 0x1894080837706e2 0x13bc0f585628bcb) (w 0x113c74746bb89ea 0x179608085c50bca 0x2b062de856714cd 0x159c27d86bb0e71)) (q (w 0x4041b882f305ee 0x227431284fb034e 0x11fc26141a78bca 0x1e3422684e68bcb) (w 0xbc428485070e12 0xddc1b5837105e6 0x2abc3b34d5d8202 0xdac1bb83711aba))) (q (q (w 0x69e0d387270202 0x299a557c3e506a9 0x159c3fd8d5d8b5e 0xdc40d382f105ee) (w 0x38a6080837706d6 0xdac1bb86030929 0xbc417a85b1082e 0x38a622b8e290202)) (q (w 0x331c2e184ff0e71 0x38a622b8e290e4a 0x1e3471485091139 0x4041b5837106ee) (w 0xddc229878c9c53 0x3c16080836b06e2 0xbcc1788567155d 0xdac1b883770f1a)))))))) (q (q (q (q (q (q (q (w 0x3812557cf050202 0x1cd41058267160a 0x357444e84fb11fa 0xbcc17882f70ace) (w 0x1c943918e290e12 0xddc0d38aaf0ff6 0x1fee080837106d6 0x1e3417982f109cd)) (q (w 0x4041b5837106ee 0xdc41bb878d08ae 0x2b02273c10106d6 0xbdc273889d1b02) (w 0xddc0d38c2905e2 0x1d24080836b06e2 0xd3c35d44e78ff6 0x1ce46ae85c318ba))) (q (q (w 0x1c2428484ff0ece 0x159c3fd874909ce 0xbcc178837705ee 0x40417a836b06e2) (w 0xbdc2b38d5c869f 0x69c614808305e2 0x4041bb836b06e2 0x1c8c587885689cf)) (q (w 0xd3a273c34f09ce 0xd3e273889d0a0e 0x139e2ca858d1b45 0x10723fdc50b120d) (w 0x294417b4857816a 0x112421e828901a6 0x23f62d285910b32 0x84c5c7804b16ad)))) (q (q (q (w 0x34406a872a94a3 0x261605b8984955f 0x2b0602b805d0e55 0x8b42c385891575) (w 0x249c6fa466d8cda 0xa6423849fd93fa 0x11c604183ed1222 0x1bbc6b68dfd1171)) (q (w 0x34ec50c80bd0bae 0x161439888991326 0x1fac44f8b0d098e 0x30c255dc4870846) (w 0x1834290812f1772 0x249c53288cb13fa 0x175c24382990eb2 0x35762dd85d89773))) (q (q (w 0x183409785211772 0x299414c88cb13fa 0x175c3ac8927090e 0x360623f89109773) (w 0x11042f14da38106 0x35da6fac4550b62 0x37d66fa8dfd85c2 0x381643088cb139e)) (q (w 0x316a4f2c32d13c9 0x316e0cf81bf038e 0x2b7a702ce05121d 0xd475e4adf82aa) (w 0x3af62e38d9a9c53 0x23d2782c52b09ad 0x211422a8b4709fe 0x243c6bb86531216))))) (q (q (q (q (w 0x3c262528e929e0f 0x26411682990f8d 0x3c2431888b89e17 0x2e1c727804b0e4e) (w 0x35dc52684471372 0x115472b88f5017a 0x1fac4858caf0b62 0x26643594b8791d2)) (q (w 0x260444f8f0b090e 0xf644878d77088e 0x2e1c07787c70f42 0x4bc657887b0416) (w 0x243c78388e908aa 0x194c6bb49999216 0x26664878999170f 0x227c1eb80c919f1))) (q (q (w 0x1e8445c887b1372 0x18c6578a4d088e 0x395c47a87eb1332 0x3c1c47485b108aa) (w 0x111e4658e05121e 0x26663208219035d 0x1434268865b1089 0x1c9a67cc8b91862)) (q (w 0x143467c88450286 0x175c2234cf99172 0x393e616887a9c0b 0x273c31889910e4e) (w 0x11141fc8447025e 0x232c6dc80310132 0x381670287630cde 0x273c39382671c9d)))) (q (q (q (w 0x36e422283f90c62 0x36e40188e051196 0x33e2702c8cb088e 0x381422388cb015e) (w 0x1bcc63c8b7899f3 0x62426687311862 0x2112029c0531172 0x1e841eb80530a1a)) (q (w 0x11cc17c80ef1172 0x107401a88250836 0x33e42dd83f90892 0x23a422388cb1c0a) (w 0x11841dd8ee680a7 0x173c1fc8881087e 0xef41e0843a8313 0x209675a8c5c8de7))) (q (q (w 0x1e125bcc5d319d1 0x8647094c7989a2 0x38fa674c1651d7e 0x33e64138e69028e) (w 0xf6a702c2911545 0xe9e26684c7074e 0x2642c38ca70e6d 0x121c55d8b0d098e)) (q (w 0x1d448887c70532 0x2184474812f094a 0x111c46587eb027e 0x1f1a1edc05311b6) (w 0x121c2634bb99772 0x218467c887a994f 0x33e642286ef04d2 0x24444e7826b1771)))))) (q (q (q (q (q (w 0x232c02988db00ea 0x273e1ed8845088e 0x9a467c814b1455 0x21843988a190bae) (w 0x227c2438abb098e 0x244447489cf0f8e 0x232c02988db00ea 0x14e1ed8845088e)) (q (w 0x16d47658e6113d1 0x111e2d78d5287b7 0xbca42bc30710ad 0xd7a4e7c0310112) (w 0x274c2664a2b80be 0x2ee623f880f1577 0x10fa299c5331d05 0x128c6214cf981a6))) (q (q (w 0x2f74191800e9887 0x1d2410e8ab697bb 0x196c2e78e37132a 0x3a942da84d11572) (w 0xe44685421d9daa 0x106a4cac461076e 0x101423984870cfa 0x35c06987489573)) (q (w 0x38de1c8835e9aa7 0x323a727c19b1d3d 0x217c647c9bf0c9e 0x10146478d1e9cc3) (w 0x257c6644c8f90be 0x257e647885f0baa 0x215427e864d10b5 0x108c68f895f161e)))) (q (q (q (w 0x12ac3e7495f90be 0x257c7308850991f 0x3b945988a0092bf 0x1a4462544338866) (w 0x48e09188469897 0x213a68fc5c31b35 0x1714428807d1aee 0x214c2d781230bbe)) (q (w 0x1372091c65312be 0x177e0a184d914d2 0x38d2534cc8f10a5 0x323e261872d128e) (w 0xf544af85eb08fe 0x13f442a85c315fe 0x214c091885b14d2 0x1704544412390ba))) (q (q (w 0x2174091886114d3 0x2a2615e87ce8247 0x213257fc4870f55 0xf646474e359552) (w 0x17ac3d58789090e 0x38d442884a312be 0x323e4268d9510b6 0x38d623f83ed147d)) (q (w 0x21740918c8f10a5 0x48c580884c991f 0x217464788610c92 0x323e2f48a6e8247) (w 0x2a8a65cc47f1971 0x27d41724e61841e 0x31c45ac842493eb 0xeb4063857896b3))))) (q (q (q (q (w 0x1f3c3d580a3013a 0x38d469c8a9d198a 0x2184717885308fe 0xfb43f985d1045e) (w 0x2154286808310be 0x24da2bcc1230a06 0x98406583ad0576 0x251c48d842518e2)) (q (w 0x38bc2eb87571242 0x217c1f681230ace 0x17ec31b49378106 0x5c46858e2f859a) (w 0x38f469f8c330a96 0x218448085c91782 0x15e44238ba5126e 0x140c426885509a2))) (q (q (w 0x48c2ea87f30a1a 0x3b722bcc1790ace 0x28d43f98bc11866 0x15e4428886102f2) (w 0x143442645798246 0x32922bcc1230af2 0x2d2440a490187be 0x11ac2d5481583fa)) (q (w 0x2260428089087a 0x11940c4808f0b55 0xfe4044841b083a 0x22626885cf0b76) (w 0x27a2047c5cf13c9 0x24de77381898a56 0x1d24044808f1a16 0x20a442d865b1db6)))) (q (q (q (w 0x3344286850709a2 0x27962dd87f3109a 0x1a7c193899506a9 0x16c70a843a8d3f) (w 0xd541ad899500c2 0x18c405a8376946b 0x1fb43f983df1a16 0x36e42678a350652)) (q (w 0x140c4148ed7060a 0x133c34f88551d4a 0x1a7e22489e5060a 0x107a044c00b0111) (w 0x2a340a684730062 0x137442f85210a5a 0x138c2dd8a3913d2 0x1fd220fc56709a2))) (q (q (w 0x364c19c49e58ca2 0x141c42d4a359906 0xfe45904c33909a 0x3ba41ee821c9643) (w 0x33442e78b9e9b27 0x3ba41dc83b51b26 0x10f40a18d52973f 0x14a40f14d53889a)) (q (w 0x28346a985cf02ee 0x814031896d0326 0x17542eb8ba51052 0x3ba410e8651089a) (w 0x32d62e98cb4941b 0x13343988a19141a 0x265423983c5089a 0xe4468584631dd2))))))) (q (q (q (q (q (q (w 0x20a2231cb9f10a6 0x3344286852907b6 0x118c42683e107b7 0xf865cf888f0722) (w 0x32d21edc3db1099 0x192c6a14463889a 0x1a9c71e8336911f 0x28361f08496932b)) (q (w 0xf845cfc3910929 0x350c1b983e29a87 0x13445334d438722 0x308a6a9c3050b76) (w 0x18c20e835b015e 0xcf420287f312ce 0x1f846a14c2387f6 0x107c4304d93941a))) (q (q (w 0x2e9418285d1045e 0x28642eb8d931052 0x13343978731124e 0x11cc1e287f31aa6) (w 0x214c1f085d50722 0x364e50683fb1a86 0x38564b6804f06b5 0x10144b380631846)) (q (w 0x20a42dd8305067a 0x364c42a8ea50a06 0x3a92611cd43141a 0x308c68583dd1aa6) (w 0xf841c88a0d1a86 0xfc4551824e87c3 0x173c5904a0d8b12 0x308e29689e89643)))) (q (q (q (w 0x13221f0c3e10245 0x2d2423a4d4387b2 0x15c430e4d538ca2 0x3bdc6854d938c42) (w 0x24042c18d6b07c2 0x1fcc32888151aa6 0x2174774821d0a52 0x205210ec60312be)) (q (w 0x9417448158ca2 0x188417086189a17 0x35ae2e58e4e9aa7 0x393e32285cb1d39) (w 0x110a741c6451ad5 0x13d212ac5a904aa 0x173c19384d103d6 0xd5a2afc55f0ac6))) (q (q (w 0x303c1ad4e9d80b2 0x33d602f8cf49d6b 0x1d22107c20f04f5 0xda46954ed7815e) (w 0x12e42e587049a57 0x303431545518aa2 0x129c1e384c28e0b 0x3b6e6688122981b)) (q (w 0x259c42884810355 0x3b6e76d833d089a 0x25ac430864b1d49 0x131c3968921128e) (w 0x214276ec123094a 0x121c0918edd0d3e 0x3bc05d821d10be 0x211c42987cf1db6))))) (q (q (q (q (w 0x12c02b816702c6 0x33443d580110012 0x2ea76dc12302ce 0x446688de90d3e) (w 0x48c02581670012 0xac41d88ea48097 0x29bc55a828d04a6 0x131c2c485850e6e)) (q (w 0x32442f84871132 0x12c4288ee9094a 0x58c4238167029e 0x1f3c76d88530246) (w 0x134432d404b8f56 0x141c38e884c8177 0x644102885b1d4a 0x196e02580570246))) (q (q (w 0x24b4637856910b5 0x64424385eb040a 0x48c2118ee910be 0x37a615e89788e3b) (w 0x3a9438e80bb10a1 0x64443082050956 0x1eac42987cf0cb6 0x12e09180570096)) (q (w 0x101a05dc5cb1731 0xccc249465b99ce 0x86c06d825e8927 0x2d45d0471d8ba6) (w 0x3b6e56a89429743 0x45a76ec69f0245 0x192c60241178bf6 0x31d63218c74980b)))) (q (q (q (w 0x18e460a81ed14bd 0xf1c63e4ef78bea 0x16dc3218ef6878f 0x10bc218863e98fb) (w 0x10c6599841a885f 0xbe01783990621 0x113433d83271d69 0x35406887228733)) (q (w 0x9f40e081e49d6b 0x1744195851c8383 0x13640e48ab083cb 0x16f42688f07828e) (w 0x140f682629e17 0x27da786c5d102d6 0x2445c1427d84fa 0x22e2de808b04fa))) (q (q (w 0xa144fb80851705 0x174404585ab0502 0x22e2de821309a2 0x13440b58f07035d) (w 0x24604580170b7a 0x244109808504bd 0x72411f40858ba2 0x9f62de814709b2)) (q (w 0x21413e874b035d 0x5c045809109e2 0x21610984d10ba2 0x52c6048db50e21) (w 0x5bc1b8408b8b7a 0x22c59684f50d76 0x21410984d10ba2 0x6bc2018b888123)))))) (q (q (q (q (q (w 0x36d42968373047e 0x52c60484d9066e 0x135a140c5bd0012 0x14a45938d931c8a) (w 0xcc4786856314d6 0x5bc3c284f1009a 0x16f410985d103ca 0x206a198c4d11b76)) (q (w 0x2c9e09381011d96 0xcc429482f109ad 0x1344593808b0122 0xcc604285bd0426) (w 0x3c2c3928e0b0ded 0x84c045808517fa 0x11fc6ff46f789a2 0x51c04c8ab30962))) (q (q (w 0xbd4393873b0faa 0x2ac44fb87230e56 0x309427a8ac502de 0x16f42e88091165a) (w 0x1344109808b010a 0x34e2045c3310dee 0x2024402880d0962 0x1bdc04588270f96)) (q (w 0xa940d7408b8662 0xc3413e823f0a76 0xa0426e84d91b6a 0x5bc179814b1812) (w 0x13c427780050252 0x16f410984d10ba2 0x29ac70b4091810a 0x17d42ac8683012a)))) (q (q (q (w 0x13446dd83310e9e 0x25604885bd0426 0x52c60781e50621 0xdb429d8a6709b2) (w 0x174455085ab0806 0x2142de821309a2 0x256048854b012a 0xcc6da81e505e1)) (q (w 0x13440a3827d09ba 0xa0604285bd0426 0x254048853d0115 0x302419b40958502) (w 0x3c343c2804d05e6 0x134404a816b0ab6 0x25604880850426 0x40440d854b0115))) (q (q (w 0x22e048853d012a 0x1b1a048ca410719 0x3c1400a40958b7a 0xa142d583fb1dce) (w 0x13b419b804d04c6 0x2540d785bd0426 0x22c04884d1184a 0xbc2142c54d0ba2)) (q (w 0x2272198c4dd159e 0x1c2c2b88bb70a1a 0xcc40a58d270e12 0x21414284f502de) (w 0x22c04884d10b7a 0xcc460784d70ba2 0x134414284f502de 0x22c04880850b7a))))) (q (q (q (q (w 0x52c19842858ba2 0x13c4277816f05e6 0x24404285bd09a2 0x1ca21c6c5d10116) (w 0xcc40a584ed869e 0x104c26e46c78b7a 0x1a0c2d5814704fa 0x3c341318b310c66)) (q (w 0x1b1c0b78785009a 0x2142de821309a2 0xe342e8808b0122 0x15cc229835484c7) (w 0x302418282f309ae 0xe34131828503ca 0x13442e8808b0122 0x2dca045c0850b7a))) (q (q (w 0x22c0428331181e 0x19c2048c5bd09a2 0x206c59388b118d2 0x24409481ad0202) (w 0x84c04583f90b56 0x2462de85d109a2 0x6b62e883330a39 0x3c152854d0a75)) (q (w 0x303c186823f09b2 0x16f426882f10066 0x98e28687088067 0x1c2a13ec75b1519) (w 0x2edc44e82630262 0x69c17a87290ae2 0xcc26e84d70296 0x5ac14081af0bfe)))) (q (q (q (w 0x13d469384ef1d46 0x2142de82130ba2 0x134404581ad0122 0x38e4307853a8067) (w 0xffc0d785ab02d6 0xc3411f800f0bfe 0x52c26e84d91b6a 0x84c2e8828105e6)) (q (w 0x6b404880850b7a 0xcc196832709a2 0x4ac6c140858116 0xc9c042800d024e) (w 0x22c0d680910066 0x206a019c5bd09a2 0xc3426f40858202 0x158a045c5bd0296))) (q (q (w 0x1ad2048c60106e6 0x4ae2de8e0b158a 0x20d20d3c0d516f5 0x1a0211fc8330106) (w 0x135a131cb05014a 0x2c143db42819dce 0xa1645d885111b2 0x229c45b8b050f65)) (q (w 0xc363fd88b4854b 0xa02198cc951082 0x20c46b42818b76 0x6a4300438d918e) (w 0x11ec35544139662 0x2d41b844ef87de 0x8644fd451d815e 0x2c5412c81910ae3))))))))) (q (q (q (q (q (q (q (q (w 0x1ffa2b9caf700c6 0xc1461145ff88a6 0x28ac0a646018b76 0x114c76183050c02) (w 0xbcc178835a8c1f 0x1a061ef835e8c67 0x5942b946ab8602 0x1ad613a8e2c8ae7)) (q (w 0x14a44f4845f1d95 0x8ec10b834e88bf 0xd3e11b85bd0296 0x18940898b771021) (w 0x206a363c1011036 0xb1a394c10116ee 0x40438a46c78d8e 0x4042808c9c8e2b))) (q (q (w 0x1d6e2dd8d188e9f 0x31c23c2c339087d 0x1fee13087cb83be 0x11f2080c1011939) (w 0x191475b447d9cce 0x15d62ba80848fff 0x273a40dc0d9155d 0xb2450549cf824e)) (q (w 0x27ce59389f293f7 0x33e2175c5bb05d5 0xb240954a0b8802 0x26d632289b48257) (w 0x1f4a23ac65108e9 0x19444eb47d38b6a 0x28ae1328a7893af 0x98a117c5cd045d)))) (q (q (q (w 0x144435a42638532 0x29e62898c208d6b 0xa8a557c5bd1595 0x19444ee42a38ca2) (w 0x18463088a0893bb 0x379a504c1291535 0x114c40e4a9b9d82 0x61328000903b)) (q (w 0x2132506c2ed1419 0x14044794ab19bc6 0x37c46f74ab3916e 0x14044374acb827a) (w 0x2422593c867160b 0x23ca598c8430a12 0x13ec3f24b7789f6 0x2ddc4844b898fbe))) (q (q (w 0x2dbc55b835096ef 0x25626880950282 0x101c2048be31a15 0x626181818886a3) (w 0xdbc6b98c7b185d 0x261c1f6836308f6 0xd8e2eb8759124e 0x1f1c20482990441)) (q (w 0x88648888611c42 0x31c21b7c50311e5 0x261c1a8447b89ca 0x1d3c40044e5924e) (w 0x2ede1028ca48e9f 0x1e366a685010f19 0x2f8e3d985010f75 0x22dc5fec5071211))))) (q (q (q (q (w 0x308668a84069813 0x30cc4c38ad71bed 0xcc42eb82630eb2 0x2b5e2458d4b0baa) (w 0x26c2611c00f09d9 0xfb40418c0915ae 0x37dc0a08e4a95af 0x210a612c4d10b7a)) (q (w 0x2132617c8b70a1a 0x20a2634c8670066 0x31a4286882b0066 0x373c0dd8a7298f7) (w 0x249c3b1866f052e 0x11fc22e41bb8eb2 0x22fc2818832993b 0xbd46c5873499f3))) (q (q (w 0x194c55242f585e6 0x34662558de89a17 0x9d408184ef0a45 0x3364621872f0d6a) (w 0x38d46e685410a86 0x17ac6008d3908fe 0x96e705825a8207 0x1f740418b5511cd)) (q (w 0x148e377826289df 0x150e06980d70e75 0x9de13b82750499 0x8da58fc5cf163d) (w 0x1d445f4d278166 0x174c4374d4d8106 0x99c0dd85d69b07 0x8646ee81ae8377)))) (q (q (q (w 0x12343c64d8b8b4e 0x15ec1dc8e1d091e 0x8142948b6d0ca2 0x1aba3c6cd4b1042) (w 0x84c4c287bb051a 0x6f413a8a788d5f 0x311466c81df075a 0x128c0818d39125a)) (q (w 0x264a081c47f0bd6 0x22fc23f810316c2 0x353447985eb0d5e 0x128c10f888d0846) (w 0x1abe46e8b8f11ea 0x223642180751065 0x6324c9c3370d75 0x364e0a08b6f12a2))) (q (q (w 0xef41a684331b39 0x270c3c789511d7e 0x16542d38219125e 0x22da1a6c16513fe) (w 0x30dc674478f9b2a 0x33a625687e893ff 0x1fa45d784811131 0x239c1f68db58f8a)) (q (w 0x28fc04c82829b77 0x1f142408a1f10be 0x175c55e87589b9f 0x23cc37b885f0dde) (w 0x36ec6e788430a06 0x244425183ed080a 0x61a37bc8e7121a 0x23843d78b51037e)))))) (q (q (q (q (q (w 0x6fe12188230e4a 0x1ebe068821b1025 0x2bdc5598a3116ed 0xde2470c13d1046) (w 0x2ddc72481bf040a 0x23840c388c301a2 0x14b436341bf9046 0x8143258883114a)) (q (w 0xfb40df8db4914b 0x6fe37b890d11ce 0x13cc0b88e2f1a8d 0x1724411864b045e) (w 0x38f44588d3f0a96 0x30bc28188f309a2 0x1bdc0df88431662 0x260469241bf921a))) (q (q (w 0x152c484850b116e 0x175447385af19ba 0x1bde0df86251086 0x14144848647116d) (w 0x6fc37b88f309fe 0x347c0df46f79086 0x23cc282878e91c3 0x242442181bf11c2)) (q (w 0x23cc22b8b468f1f 0x1e3c28584ff116e 0x1f123c7c843037e 0x17c25748e18902) (w 0x28c60738a28895f 0x1e7c2408eb1151d 0x239c1f687c50fd2 0x2d461a084c4957b)))) (q (q (q (w 0x261c490872f15b6 0x2b6a66ec4a30e1a 0x101c19f8343131e 0x263e25183ed19ba) (w 0x2ebc24080a51679 0x39c47988130f8a 0x33b409288b70b2a 0x6fc47386470caa)) (q (w 0x263a092cabd1212 0x365447388b711c2 0x2af448481251222 0x2c0472c4125837e) (w 0x6fc4af84050ca6 0x3092323c78f024a 0x13f447984d10bbe 0x386255ec909116e))) (q (q (w 0x33b64118cdd80c6 0x26fc2028647157a 0x1e3c09281bf12be 0x49409f88c8824b) (w 0x23cc2a789088c8f 0x22dc0f885050a0e 0x10602280590082 0x104392863100c9)) (q (w 0x2e459482dd05a6 0x49460388c90476 0x30ba020c0ef1086 0x85c5d0872500b2) (w 0x232407780410b52 0x7c2020c125180e 0x1260b684bd0092 0x23240208453185d))))) (q (q (q (q (w 0x2432020c647024a 0x232402080b99bea 0xa1c4644041824a 0x104420c454f824a) (w 0x1294072854f060a 0x232402080e70fd2 0x2e461788e7024a 0x2e632381251192)) (q (w 0xa1a208c64b17f1 0x351c39283fb0062 0xd7c1ad83dd0656 0x3b0c2298631095e) (w 0x23242dd8189060a 0x210c28188f3024a 0x1fa20c4cb31185e 0x175c3ab8947178a))) (q (q (w 0xe7c29e887904d2 0x239c2688c0b1222 0x140c479818911b2 0x10666178b311086) (w 0xc0c1ef844d06a9 0x351c1ff813087bf 0xc9c047841907be 0x140c479818911b2)) (q (w 0x6264218b31185e 0xf7e06b80d30e49 0x2dc0778c13095d 0x1942308a1c8833) (w 0x2dcc1fc802d1832 0x16fc02088d90ce2 0x10620c80b701de 0x2dc2608e4901dd)))) (q (q (q (w 0x2e446c40418082 0x2dcc18783de8833 0x10405b80b911b2 0x2e840158dac8083) (w 0x106205cc5bf016e 0x10605b80410892 0xf7e60480951565 0x36b220cc58f18a5)) (q (w 0x33b41ef44af8b26 0x153e6db890c87bf 0x232409288d907be 0xfc467343df8082) (w 0x191e207840907de 0x23624afc2131479 0x10446481250a9e 0x8ec1698de08083))) (q (q (w 0x172c21c8e8d0b42 0x1041ef81888a9f 0xf7e44f84c68313 0x70a4dfca311025) (w 0xcc46741c38556 0x28c6135850310a2 0x10ba51ec1651a2d 0xf64266442f99be)) (q (w 0x2ca657f885e957b 0x3ba2091c5d50245 0x31aa598c85d1dba 0x16145364bf98e96) (w 0x101c19f8a9694db 0x1cbc39689871242 0xd1219fc3ed0986 0x2d9c52743458276))))))) (q (q (q (q (q (q (w 0x27fe2e884d113fe 0x11a2527c5951b15 0x295c06c844d064e 0x2a72603c5d109a2) (w 0x1f3c1f6847f0206 0x301c42888611092 0x217c427885309c6 0x21740bc8ed5043a)) (q (w 0x5e41218c7b0246 0x31ea081c12310ba 0x48c42e8ed50c02 0x38fc08181790486) (w 0xf846a248498fe6 0x217476a8c7b0c1e 0x212445080b50246 0x40e08181790486))) (q (q (w 0x20a4450805d1479 0x362c619460f8206 0x15cc4f38b151dca 0x1fcc08188290c1e) (w 0x2bda081c12310ba 0x2c0c0814573827a 0x15cc461460f82ca 0x5940ff818a8ae7)) (q (w 0x212402e88a09093 0x4ec45048498c1e 0x18fa424c60f1092 0x6bc4d585591912) (w 0x384c2d185a70432 0x17443f988490d06 0x212630781650206 0x212446183451141)))) (q (q (q (w 0x59408187f30c1e 0x6bc5508a54868b 0x48c76a885c8c1f 0xd1408187f3045e) (w 0x189432585788207 0x48c752885c868b 0x130c1c186068af3 0x17fc76b43838906)) (q (w 0x3ba459448499ada 0x131c091885d0846 0x262443048a1894a 0x64c1f6814308f6) (w 0x1fcc40e8063109e 0x8142118ee910be 0x40c42a85031052 0x1404426812310ba))) (q (q (w 0x1cb449089471d4a 0x40c42a84a51142 0x10ba450c12310ba 0x2c0c2218cb50b46) (w 0x174c06c8d231026 0x4f4320442f8596 0x8144fd8193149e 0x140c41480d900c6)) (q (w 0x1fcc7528501109a 0x21442e9810310aa 0x40e091885d1142 0x22864fd8a4f04b9) (w 0x1f3a1bcc06106f1 0xb2c5ce41038206 0x40e08188529187 0x1f3c3c484ab1941))))) (q (q (q (q (w 0x175c3b08789932e 0x48c42e8103174a 0xd14430821d109a 0x1f3a4c4c829109e) (w 0x211c4c4885f124a 0x21842eb8757128e 0x20a45d2884f068a 0x48c42e88530206)) (q (w 0x181c2c28350868b 0xd1476a49899ae6 0x38a21a2c12310ba 0x10440a683e10696) (w 0x180476186a71782 0x48c598434b8fe6 0x21541a5886087c3 0x14344268ed50a06))) (q (q (w 0xd14091885d1052 0x166c1f58b588697 0x21441a5841f0946 0x2154426830509a2) (w 0x1a7c4938921128e 0x1d5c2818ed50a1a 0xf8442f85d70eb2 0x40c4148ba5068a)) (q (w 0xd16091885d10a6 0x2ad452c893904a5 0x249415e877f0ef6 0x21240a780bd0f9e) (w 0x211c102851512da 0x128c10e885f0206 0xd144298edd10a2 0x12c1828e6a8697)))) (q (q (q (w 0x18c202833d12ce 0x3b741a2834b07c3 0xd2c3f085788697 0x12ac66c434b868a) (w 0x1f3c28ac2bd083f 0x11fc2f58103108e 0x217c429834b109e 0x2a24423434b843a)) (q (w 0xb5465245798206 0x2b2c017838f039a 0x814296813d1bde 0x1f3c2f5841e805f) (w 0x2db216ac57910a6 0x254c1ed8a39071e 0x141c28082d510be 0xd14091885d1866))) (q (q (w 0x146c76e834b109a 0xb564298edd109e 0x128c13087890ef9 0x2174774885f109a) (w 0xd2c16a88510246 0x40c4238a8910a6 0x1cb465387aa85ab 0x21742118ee910be)) (q (w 0xd2e42984a10246 0x16144958dd110a9 0x109c24383a50636 0x1f3c06487ab0856) (w 0x40c42382050c96 0x3ba442f82d510c2 0x1284091885d0846 0xd141a5892110a6)))))) (q (q (q (q (q (w 0xc7401280f687b7 0xfb454b8409080e 0x141c61987e1109e 0x130c39789871d4a) (w 0x24841fa8361068a 0x211c091885d0696 0x216c1e584a10206 0x217c1ed8aff10a6)) (q (w 0x48c42e84231dd2 0xe94261431d90a6 0x217c57f88528697 0x48c42e84231dd2) (w 0x21546e8892c874b 0x129444c85010b0a 0x81432587cf0192 0x21841a28103108e))) (q (q (w 0x108c774885f05aa 0xe94429812310ba 0x148444183e08797 0x16141f6892d109e) (w 0xd14102864b1132 0x3ba442f82d510c2 0xe94091885d0846 0x211c06483cb109a)) (q (w 0x214c3e784a50206 0x48c283885c8797 0x26221edc3cb10b6 0x1cb426183d10ade) (w 0x1c644908987124e 0x211c3f0884f1a0e 0x3ba442f83450206 0x214c091885d0846)))) (q (q (q (w 0xf2c42d83a5063a 0x23e43e783db109a 0x48c42e83cb1d4a 0xe9623f8c98863b) (w 0x290c17282af02ed 0x3a946f682050c96 0x40c02582d510c2 0x40e1a2812310ba)) (q (w 0x19ec1ad83090e91 0x11340258103064e 0x21441a2821d00c6 0x2294668404b863a) (w 0x48c42e87f31866 0x12c16a8861068a 0x40e10284108097 0x6340c9804502ed))) (q (q (w 0x48e100813d008b 0x8764ea8b1d1c35 0x341208bc373022d 0x227c32c42d5877e) (w 0xa541d48b1c863b 0x251c41e891f0c4e 0xdfc3b187570cde 0x103c2c283ef0bae)) (q (w 0x28440528a8f04ce 0xd1624089970986 0xdfe46687c90f6d 0x8ec1d4c5a316b9) (w 0xac42dc8bc90132 0xab4466889f11b6 0x1944154881505ca 0xea44c242ad9012))))) (q (q (q (q (w 0x194415482ad1176 0xaa432889c708e6 0x236c44f8774855b 0x8dc07481928753) (w 0x20241d482c70272 0x233424382b1040a 0xec43db82ad0312 0x15ec3b88c808753)) (q (w 0x369c2a9849906fe 0x121c45d8c4511b6 0x233416987db027e 0x2b143db828d040a) (w 0xab40c483a91012 0x19d4360826c8753 0x6f414981df057a 0x34e44e98a6f19b2))) (q (q (w 0x17ac468831d1802 0x227c3ed847f11b6 0x192c0bc821f0f6e 0x4fc45d865311ae) (w 0xea446682ad0312 0xc7656081928527 0x160429083c51525 0xa3456285530af6)) (q (w 0x206c12043a98c96 0xa8c30d43bf9556 0x152c2688b448547 0x14ac26f43cb8b92) (w 0xf86562804a87b7 0x233a156c2ad0095 0x2dbc025441f846a 0x15e6154804a8a37)))) (q (q (q (w 0x18062e485fb0c71 0x189e3da847f17e9 0x189c24384811191 0x247c4f68b1c8c4f) (w 0x22d403a88a88d3f 0x1d2625c8bca8d83 0x5944d98573186d 0x1e2606b84928ef7)) (q (w 0x31da3d5c2111cc1 0x81c6df47c98426 0x161453847cf8946 0x1cbc4c38299151e) (w 0x22e23f0c47f099a 0x1f5a3f9c90b1b2a 0x1f5a414c7e51b2a 0x39c7154847894a))) (q (q (w 0x258404c8e0d0b66 0x3b3a424c4570b8e 0x1952426c5c70b66 0x246c05e88130b2a) (w 0x12c6ac87f3108e 0x28444908771109a 0x1ecc42484090e1a 0x11fc22b88b307da)) (q (w 0x25945018083024a 0x20a232ac9610baa 0x11fc22b8e0d10ca 0x25844b28083024a) (w 0x194c55285d51406 0x1fca423c4571166 0x115c42385c11686 0x17545018083024a)))))))) (q (q (q (q (q (q (w 0x1954433484792c2 0x22ca32ac457108e 0x32c2423c655193e 0xaf44a448498caa) (w 0x238c41487c10956 0x1fcc2f3864f1212 0x211c6ca86551092 0x213e4238d9510ea)) (q (w 0x25c038829b0c15 0xf4c15e84ab0bd6 0x1dfc34584871506 0x1dfe4928779124e) (w 0x1dfc5be8db711a9 0x238c3cd88290f82 0x213c0258cc91212 0x365447b865510ea))) (q (q (w 0x1dfe42487f3108e 0xb8464580e10481 0x171c4ed821305b6 0x242466a88e2909f) (w 0x20a4427804b0f82 0x1dfc6e988490fe6 0x19564238d950caa 0x1dfe46c81251191)) (q (w 0x10223f9c4b7022d 0x2ce4207482988fe 0x21262518e34908f 0x15962c185650af5) (w 0xa440ef803d17a5 0x27c0538cd9052e 0x17ac6218d39198a 0xfb42518849153a)))) (q (q (q (w 0x189c621485188fe 0x189e211877f051a 0x151c0ab81d103c1 0x23120e8c2bb136e) (w 0x31620f0c0750106 0x75c74845478736 0x93c1268277151e 0x10ec21c80bd07d6)) (q (w 0xe2437342778416 0x249c6b0860d10a7 0x16143ac80a71842 0x11fc64e85d70cbe) (w 0x1f0232fc20b04ce 0x2643b24855890e 0x249c5398229025e 0x175c3b187590cde))) (q (q (w 0x22cc32f88c508a6 0x241c484820b04ce 0x9c373485b8caa 0x261c4f581a1081e) (w 0x1b9e13385d70eb2 0x242442d82990f81 0xc9c74e84ec90b7 0x9da42ec44d0cf6)) (q (w 0x23dc2e7832715aa 0x56213bc481089a 0x99c49d824f03ae 0xd1448541598416) (w 0x10fc21d85cb0932 0xfac3b0889711ee 0x175c3ac8987151e 0x15144ea485f84ce))))) (q (q (q (q (w 0x1d8c55a875f03a2 0x242a0e8c757128e 0x56405e81d11db6 0xfbc013827711de) (w 0x103c2c283eb07e2 0x1f04240828f151e 0x37ac4f5883d036e 0x82c44b88f706fa)) (q (w 0x78446a844d0c06 0x261c3b1866f156a 0x175c3b089970eb2 0x19143f9437d84ce) (w 0x39bc138475f8b96 0x1d7c48583450932 0x56405e885f17ba 0x9dc17c802711de))) (q (q (w 0xfc409781b7051e 0x2a3c4f5883d081e 0x23dc04280a50902 0x23542268603112e) (w 0x1d8c3378ab503c2 0x1d844cb8759130e 0xdf43e082670bae 0x3b1409084ec82b3)) (q (w 0x48622680d701a6 0x3bac1ab83b718b1 0x164194843b060a 0x2e540908db91d8a) (w 0x11340ac88c50b6e 0x9c2090c1e111aa 0x216a0acc5cb096e 0x22cc32a89070242)))) (q (q (q (w 0x11fc743412191c6 0x238c1f681e11212 0x6de32a890711aa 0xe0c55c834b14e9) (w 0xfc2c283eb07e6 0x109c215893917b2 0x23dc3f28b7d094a 0x114c02585bf0486)) (q (w 0x249c3b18ab51166 0x265c3ab89210eb2 0x242413485d70ec2 0x231409f883f03c2) (w 0x195448388d5036e 0x6de47181210096 0x9c62df8d2115d9 0x2fb46b584610a8d))) (q (q (w 0x19144b485f51c9e 0x2ee41d34277810a 0x2147568e188697 0x27421bec1210096) (w 0x3c021d3c099197a 0x1d7e46285478902 0xaf425583a71b72 0x11f21d3c9071216)) (q (w 0x196424c854f064e 0x23142eb8761132e 0x16f441f82691b72 0x10ec25c8c5e8a9f) (w 0x2cc05684ed0652 0x113402580e901c2 0x20fc13483a70a9e 0x238c3e0844d120e)))))) (q (q (q (q (q (w 0x56460c43a78096 0x1f941be83a68a9f 0x22cc32a8121036e 0xcc66e847c8243) (w 0x6de0258907010a 0x6da1becdd71b25 0x48443a88b30caa 0x9de2da8276836f)) (q (w 0x4bc2c3895d0ec9 0x19bc49389fd0c16 0x114c2eb87630eb2 0xe9c13188c4874f) (w 0xe9e4848299090e 0x1264255842f1215 0x216e10d84ec8ecb 0x6d42ff8753185a))) (q (q (w 0x217e22680d907f2 0x78446a87650ebe 0x241c37787c1074e 0x48443a88b30caa) (w 0x381a1d3c1b711c6 0x103c13b82f91a56 0x1cbc48489871b56 0x35e424c865919a6)) (q (w 0x1204052806308c6 0x11342e987c111c6 0x242a13bc08501b2 0x348c40982b10bc2) (w 0x29406c82770b52 0x9de3e088e30902 0x7842528e35037d 0x241c052827711aa)))) (q (q (q (w 0x20720dfc7c111c6 0x30b42764277810a 0x3641fc81a50bfe 0x6fc462845304ee) (w 0x19540db83a700c6 0x48609088751166 0x1f920dbc4ab0a8d 0x36c27641218242)) (q (w 0x27d475041bf81ba 0xe9e101853284ef 0x6222f0c2f91b51 0x26470685eb17ee) (w 0x22e42558bc919b2 0xb943eb82b10596 0x2b2a3afc7b30902 0x148c2c18def071e))) (q (q (w 0xa9c0e488b70096 0x1014101875f0556 0x61c45c41c98f66 0x334c3eb80e50956) (w 0x19b4102812f0326 0x12040258e0d0a46 0x61e40081c90f66 0x1f5c62283a91171)) (q (w 0x1204400818705ba 0x6da0c3c28d0f66 0x31344fd88b90dde 0x22a43eb85d301b2) (w 0xaa40418b490096 0x1ecc4008187116e 0x61c1d88820830f 0x61e40081c91c16))))) (q (q (q (q (w 0x3644548cef0fad 0x31a20dbc481017a 0xbca1c7c2430a46 0x28f470782d900ba) (w 0x194445b838f182e 0x1ecc4008e3f0392 0x1014017825c8393 0x20042e989fb1332)) (q (w 0xbc4008a4e805f 0xbe0e4882113f6 0x2ac45478aa71ab1 0xbc45483ed1042) (w 0x194432588b71172 0x1ecc0db81c9030e 0x22da017c8ab0242 0xac416989491882))) (q (q (w 0x2dec12c85a30b2a 0x3a143858e3f02de 0x1f5c25587b31002 0x3645d080ee830f) (w 0x16dc360844907f2 0x335445b41b7816a 0x2e420dbc1b70393 0x3a14385818702de)) (q (w 0x61e3d987d7036e 0x20040c3822f1171 0x2b141698b4c830f 0x22da16cc213130a) (w 0xac4360889f1292 0x204c12e81a51172 0x86c0688c1700ca 0x12c0c3800b0022)))) (q (w 0x19542e887b305b2 0x229c45588010242 0x2f842374187805e 0x174c22483f901b2) (w 0x22dc2db86c113ae 0xb2445c84ab1292 0x22ac40082b10596 0x16cc7b30fae)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,767611684168205080676144578579),(2,130857387352239),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(20,103366240837765),(23,7379521854743599816776),(25,15503646901),(31,846844682090599971607034609671),(32,138550612820088),(34,8486322025807276744868),(36,8781690615065086386311),(37,1474612),(41,139649050722388),(56,389300641935232441916208542080267184160785),(58,139102516093015),(62,38388006895679902000422967),(65,16979255381),(66,1966243),(67,1491011),(68,69823546729544850930417811),(69,1062973770632175749),(70,17114800369),(71,132506655056079),(72,76776087835077566113726638),(73,9445872513900345131181),(74,132506654777513),(75,67),(84,95508275970799701485330437),(88,7859128219301800099880),(92,972894629648212101),(93,9408924967162288111778),(102,25691666153878105062809606),(111,963869838073323654),(123,2804229396311381688324),(124,9445881516150320914622),(127,1080973873946501174),(128,10939777126),(129,1148550411634475177),(130,103372529090547124091396151),(132,11400340069371561164822),(137,1335399),(139,77380661402831324217852123),(142,169882667114549),(143,26643054691),(144,16107044936),(145,8892366571509535580329),(146,138546787311701),(149,105015642857634),(150,314470925933343350887830331423),(152,1040449725517078711),(154,1315075283132653572),(155,1315079681447600132),(159,14295670953),(166,810742502202318980),(172,1148538315999994006),(173,421971238626495623837783361260723659489286),(175,792729753027379335),(184,819750800968704134),(185,1035927981531660455),(186,1035923583082487942),(187,1035927981531652230),(195,8523296582592721977416),(196,16912916604),(203,76171181955672715442585733),(205,140204712648866),(206,1806001728584532012),(208,37783396461462342416662548),(210,118211795378312),(211,127005875388551),(213,3579082729299831611423),(214,1040455773166428295),(215,102266259734690),(217,1711436584051941421),(218,1040449725718405270),(219,337595502737893776126965620475249482260509),(221,4686036011199792324653),(223,1080982120351064196),(224,105016045478050),(225,9445881522748866937005),(228,623982230776722273479950589981),(229,1941645),(232,282116494073896272874981854755299957387859882437656620),(234,2271892346101135253292025345753104),(240,1139542655241158743),(241,1153054011597119655),(242,1040455772226904199),(243,127005875380399),(250,14610298719827592028177),(251,11363757331797856657444),(259,115465033918169381509677135),(263,124826092160020613624684570),(270,4259615216634763967248433322393708887756169260),(272,5152356015513634995883939119693860),(279,1148550411634270370),(282,1148557009375518910),(283,103366241058964),(287,1139528367697362984),(288,1107989974220185750),(290,8523368650087397916807),(291,314474552489409757186391203893),(292,1153060606586691772),(298,74357129229051205103542439),(299,77077913371529712034717864),(300,104465886920854),(301,9076622340864987152546),(304,1720444885033271358),(305,562996686424023069),(311,11274756136),(312,65289927318511757412171910),(315,5192905997880423025468356443832482),(317,124826092160020613624643610),(318,1697926886896533596),(319,132502493905031),(320,1062973771504853198),(321,100617462030484),(322,76170222797047268515446834),(323,972894631594893460),(324,9076798002144061571207),(325,633900866870027045895014727834),(329,1085485170088550486),(335,37480611392548597035008028),(337,5192923331761572853469155495108770),(338,76170148955968402507604018),(342,1139543211237883956),(343,138551150149807),(355,140200551743650),(362,126457260597391),(364,614091105125394198099126714421),(367,136903426236500),(371,80273342496835),(372,32039854985043498058162180),(373,120960574963913),(375,99515802632276),(376,887298196832829572),(377,896305396087570564),(378,65289927088805083517845558),(379,124804368744580),(383,1459208065542299652),(390,1117024662405972009),(392,954875284611965060),(394,124825059254940277282226198),(398,7895999190001844895830),(400,12027736546106405347334),(402,1085494517682479270),(408,136355549610152),(410,596759340149382546285063635079),(411,963883583378350214),(412,1035941177416278150),(413,1035945575865442438),(415,29319919527919615061131337),(418,583945645585197523492733292588763005231133),(419,100617461989524),(420,1062960026334036105),(421,34714589280603734820910517639747030789938330664976),(422,75264487748598177960632482),(423,846776245681176689),(424,63145226128561563966867966945810546760),(433,309521583959868959168806846520),(435,15053020595190753755202),(437,923326993851793540),(439,1135033558257049641),(440,932334193106534532),(442,14462814841979846115358),(443,986377388634980484),(444,110512731136133),(445,119860593524899),(446,851280947035054242),(447,1932161894195052629),(448,134155586797677),(449,114860939934234693262360653),(451,1116992771199787093),(454,1139547059529613432),(460,8523364146485690171526),(463,130857387614409),(466,1697925785505742933),(467,1153054009516957869),(471,15237582624165011775561),(472,1153054008510218409),(473,124825649582289029129879566),(479,1107989974220185686),(483,1585320400450560031),(484,9408979023553700995234),(485,9408924972107875860648),(493,9003096599739030339748),(495,1585406721173233756),(496,103915527094324),(499,16107839688),(500,17047478486),(506,1540282755446136851),(507,14757823148216879308818),(513,981902380739747986),(517,76775866424604137023193254),(520,1148550411634475184),(521,76776087835077566113988807),(522,114855774854902903110008885),(524,138000857333908),(527,77078356138419077612617814),(528,77380587570808037050065044),(535,1148539965200064680),(536,73752592523266991143714902),(537,628946084029523218783045869734),(538,1121527164602957921),(541,999917878962077846),(544,135802303979668),(547,136904701411492),(549,9445881521099197178046),(558,4612235524108555092024),(559,76473561187227784183447752),(561,999917328870744247),(564,76775866316508948531298454),(567,122060220833975),(568,628911624330407346051429580829),(570,1139543210366304418),(573,945889557857643582124173484114),(574,131956831748217),(580,15385147574503101579341),(585,8523368657784918950023),(587,16913244372),(589,119687567288493311217205314),(598,572004985190408223),(599,116010624778388),(606,130857387475110),(608,12148088979),(615,120960709206217),(617,954855486489600040),(621,15839297700),(624,462804790350056340991316879557594156417028),(626,8458074317541182559775520843202632),(627,134702456709255),(628,1144046260170244217),(629,37783470270965980770877486),(630,131951194325124),(631,572009935073353783),(633,1148550411634450594),(635,1153061707843035311),(647,139104395952316),(650,4686022487209253724191),(651,16979877940),(652,1117024657037123657),(653,12550742068),(654,959380530956247174),(655,14094442976435948740702),(659,1639371844329504812),(665,9445818445962918887597),(669,1135039063399170220),(673,118207634505824),(674,14093884496543895789647),(675,4464548966684317646877),(676,13503521126143398363182),(679,5172638444463420748088352387022996),(680,1148557009375387855),(683,1148544913740849359),(687,9372026984761090752713),(688,633902378470275652120437309614),(689,1144046262788145326),(690,633902075796053849198336278702),(693,38388006967742993730805780),(696,860288146155643045),(697,1148544910854791330),(698,1384611),(699,5213203265182250307336608861823145),(700,16980090932),(702,1085497266528452719),(709,1139547611097366728),(715,1130522268155822230),(726,16980582631),(748,134156258173092),(750,17114800359),(751,9298258023415255736453),(752,15838257189),(754,12987070831177568526416),(755,17181909208),(758,63140865380791356107833936900438474781),(760,12987079838376689066064),(761,1720444882952609823),(767,117111478468741),(768,9445881510652762874046),(772,1711436585125765173),(775,5172618633494152180603390147264674),(776,9482765988849933254824),(783,1153060608667254972),(785,9408812373322977894598),(787,76170148906488734755332183),(788,14093884496541143916583),(790,63477573991950504935607605853692813374),(792,14295834771),(793,65289410579971019784634500),(797,1153061708313116862),(798,11364045611656393711669),(800,1107986125593870486),(803,841831266642862133021270769670),(806,139104932995285),(810,16711024712),(811,1751936540138848260),(812,1585320401457291293),(813,56494339984085082871243868794341441542),(814,1787965337157812228),(815,2535600815799467865425403315675189),(816,1751958533056086060),(817,1823994134176776196),(818,1720444882952609847),(819,120960574890165),(820,126035128795207673676472340),(821,9187496469987362930820),(822,37782326446705681499455508),(823,3547445),(824,120960709206197),(825,3547409),(826,1769972931565568044),(827,3099179117818564100100),(828,3252501),(829,127008023060627),(830,81919253839900),(832,8892303533760948240520),(833,1148522920622260386),(834,3514653),(835,3547421),(836,3383583),(837,3547423),(838,1108016365720461478),(839,3219749),(840,3252517),(842,3350821),(843,262474118076930293647676858374),(844,3252519),(845,252559716987521837668862312452),(846,3547433),(847,519972560441801814625563555334750055358508),(848,14942340130748496445506),(849,1783483730447679532),(850,14647120165776485146642),(851,140203907670214),(852,1842030525603495980),(853,8892303538159263228040),(855,569507733105919256892602507295),(856,227806659853984634505198206984),(858,4021673968383801278492),(859,9076770979996205047831),(861,76775866424604137023455430),(863,1080917242319282206),(864,9335169511666660999240),(865,3252537),(866,136905037242564),(867,17114325164),(868,129661795582611912733114394),(869,32038784983802034472189980),(871,52782397054999),(872,3350845),(873,3187007),(878,1711436585126035507),(879,3252549),(881,3219781),(882,3252551),(883,170161290305763160852958467449831540752404),(885,1139543211373142185),(886,3285319),(887,92367097372725),(888,134155586904269),(889,1076479072627450006),(890,1153060609606951132),(891,9408974477065267634261),(892,3318097),(893,2271904730338006202848682145497134),(894,14610298737421724516418),(895,1878068121400131634),(896,3318111),(897,1085478023397236905),(898,945896811412547764048678862926),(899,80273342496875),(900,756685010740740136),(901,900800198816596040),(903,14020088513048594579485),(904,99517748904069),(905,38386973855493776128655380),(906,2072739),(907,17181909238),(909,1080981564085051433),(910,118209782268051),(911,136905708208309),(912,12987264485961411256360),(913,954843394345042004),(914,1134987379439861884),(915,1143994578694602878),(916,15503483006),(917,963850593599782998),(921,16712122584),(922,819735405523927094),(924,1035908187637710950),(925,80273342496864),(927,139104932995292),(931,3006791),(932,9408956492909435781240),(933,1108016912255041711),(934,80273342496784),(935,109962102554745),(936,1040435979809554582),(937,69521204589670400959856808),(938,1085494515534733448),(941,9224480049370997866674),(942,9076770979996407218326),(947,1117012568181407864),(949,17181909223),(950,887309742778802308),(954,4686035998008270356542),(955,1116993323036344440),(957,8855477587511768064162),(959,138552828133500),(962,4990042280206309504228332823298182),(964,1040450275608510599),(966,1139537163857756281),(967,1134999473396310101),(972,1035937872303890513),(978,968374537145360519),(981,262463237633895815541051154436),(983,17114259603),(984,9445881516149314232496),(991,7708083209994908470912730255515686),(996,117110270763172),(997,14093884498192558972975),(999,4259907860301326860611455543664247617861812296),(1001,9335137995813507465384),(1002,80273342496798),(1008,4612122914325856165917),(1009,140204712902839),(1014,1085485721992159433),(1016,633901773564598946089993109666),(1017,77380661402831324217827543),(1018,1153060609002791125),(1020,69520835587228885514117270),(1021,1720444885033271343),(1022,38388007003766291043885087),(1023,140204712779959),(1025,633902378470284644474674446456),(1027,64986478234349958526271542),(1029,1585320400853270557),(1031,14021056788617746849869),(1033,140200014921878),(1034,139104395600034),(1035,93696437038111870624899103),(1036,633902378470248625024578281678),(1037,100615448461398),(1040,126457260343417),(1042,74357461319984127709347991),(1044,12544348973407935283220),(1047,116560313360519),(1054,11363739317949035880468),(1059,901323111426985699059974897684),(1060,4686035998007800537108),(1061,9408663734191759048854),(1062,136903761780917),(1063,136903694672053),(1064,314474552821496187610827604021),(1065,4132561604457372418052),(1066,1080932637562642525),(1067,9002984002601856082053),(1068,135252682399907),(1069,1080964527896445060),(1070,72544072541028086879649924),(1071,8855405546411948171432),(1073,11437445230550093045801),(1081,139103389122724),(1086,11437373169657520111635),(1087,959359089606967336),(1088,69823657410009289765077124),(1089,9445881516151260635312),(1091,68623971425745345577507974570825662468),(1093,65289410674555409059086468),(1094,6198664521646495924264),(1095,1148555360108077278),(1096,9445881521099398504638),(1097,138544975421456),(1098,413521845775871021164353986589),(1100,3579082729299630088214),(1102,1116972980930379896),(1103,139652338819167),(1104,74357830092727768105369750),(1105,1585389670891167773),(1106,1148550411634155682),(1112,140203907670182),(1121,9445881518900173529254),(1129,69825431593047),(1136,1134975282328608853),(1142,1153060607593390281),(1150,124809469681877),(1152,1153054009516957872),(1154,9335070422577039343748),(1161,12618036868861838114889),(1162,69825431330871),(1163,1080990366620917814),(1164,14093884498192558907423),(1165,1540282755446382614),(1166,314474552489409743442361442333),(1167,1720444882952806462),(1168,3383639),(1169,3383607),(1170,14093884498192760234015),(1171,3416445),(1172,1715924790651093072),(1173,37783433354953239219109968),(1174,4612235516962065334364),(1175,130857387319462),(1176,1153061708313116883),(1177,1130525566757953671),(1178,4612172460518827065373),(1179,73753367367587282646843597),(1180,1540282755446104086),(1181,11437526295343385714710),(1182,93694961032856553415680031),(1183,9445881522748330311893),(1184,12544348973408069525524),(1185,9408839395470833500310),(1186,76471310333123285599944825),(1187,3383679),(1188,38388006895683748747452445),(1189,38388006891176302372905013),(1190,11363464596172743024660),(1191,1116961435118477405),(1192,102266461036706),(1194,1067469668241768532),(1195,134702322122872),(1196,141303955292256),(1197,1153060609405583580),(1199,968374537346662550),(1200,136903760969800),(1201,119305065365576),(1202,119305065463880),(1204,1148557009576755388),(1205,14094852773211485429791),(1206,132504641413286),(1207,227799103071384261606796066828),(1208,141303955308668),(1209,140204712886453),(1210,1967626492090101650065965082468369),(1211,3137889),(1212,4685968444013859700798),(1213,3468379745758919294996),(1214,3121461),(1215,119303454769224),(1216,141295700902008),(1217,131949516103708),(1218,117110606307506),(1219,3416405),(1221,524924964663955468752077357109),(1222,139104396001476),(1223,4685909894469455093833),(1224,11363739315200122454036),(1225,5152341178370925285348833846952070),(1226,9408924972110023606472),(1227,3514721),(1228,9076622338665963864214),(1229,1724931989905834064),(1230,386578382959305066761281567924922548912145),(1231,76171329628733088586154117),(1232,3449173),(1233,1148550411634532553),(1234,7933005284632488460420),(1235,29319919527918515348176916),(1236,29319919527918515213860884),(1238,9445881522748867313852),(1239,8191327264457543041159),(1240,131954818097180),(1241,1040435979809603750),(1242,9408979022454189777058),(1244,136905774579798),(1245,756686656652083240),(1246,900801844728102964),(1247,1148554810553196722),(1248,819737051435286580),(1249,136905573990583),(1250,1116974629257904180),(1251,1153060609002799292),(1252,1153060608666992819),(1253,139104663568468),(1254,140204713058524),(1255,896314743211597958),(1256,1080945831702069300),(1258,262470492037476332793191841836),(1259,9335151512112028041378),(1260,1080973868241920017),(1262,1139544862318362792),(1263,116011228913830),(1264,4464503925739234983958),(1265,1153060609606779061),(1266,139104395944149),(1268,134156258173124),(1269,544965795038658580),(1271,1148522370866495638),(1272,104465886945415),(1273,139103724544169),(1275,1098981675453816980),(1276,972890232944377992),(1277,100617059377302),(1278,126035128795207673676472356),(1279,76775645023133508268646569),(1280,1071983717189468310),(1281,119305065381960),(1282,2040023),(1283,1107986124788383891),(1284,8523364151436378710183),(1285,1108004270018969747),(1286,421967748977118176718304515290640926556164),(1287,3579082728199984545812),(1288,3514709),(1289,132502493888648),(1290,93091900341310668878880788),(1291,1884323),(1292,3449209),(1293,140754200477909),(1294,999917878961578119),(1295,3579091735399373381661),(1296,1720444883154198590),(1297,116010759012502),(1298,1153060609002946736),(1299,1819512527466643500),(1300,140204444647640),(1301,11437553313092724973609),(1302,1144045712428294318),(1303,572009935073116215),(1304,7896030688805722202153),(1305,99517413531784),(1306,5172623584951930333818784113606856),(1307,4685909891720206073878),(1309,85838345315539249942134796),(1311,3579091739247865643028),(1312,14295834787),(1314,1040445326731427912),(1315,3166850113202627131669033295454382120826470417),(1316,309521885637763895933809229853),(1317,14020088513049399885853),(1318,16712122581),(1320,140200014946439),(1321,1157562007659987028),(1323,9076883578784056991945),(1325,16711876791),(1326,314473646385412919117069566022),(1327,9445881522749001547998),(1328,314474552489270129104999727135),(1329,14020088513050473570349),(1330,15385147554160190070813),(1331,9298258023415256023236),(1332,2089209),(1333,1139514621721690274),(1334,1878069770264928316),(1335,4612235510914550038588),(1336,4612235510914415722556),(1337,11363464596172743024676),(1339,1121496924677243028),(1340,33854018585804027250196524),(1341,140750106255527),(1342,131949516292169),(1343,11437260579666835972134),(1344,92918531563616),(1345,38388006895682650443800607),(1346,529876724821038440307671826487),(1347,3514711),(1349,208924121587804),(1350,1711437685778645084),(1351,12544222866021097578525),(1352,7416482921626991706247),(1353,4612172460519632535612),(1354,1148548762367180998),(1356,1585329197751697481),(1357,9076622340315030012054),(1358,4685909894469455069254),(1359,4612235505416387600413),(1360,1148555905367113890),(1361,2150098843603716459575852614696964),(1362,140754200477877),(1364,16711868617),(1365,12282404997),(1366,314470321470415540720478142508),(1367,9408956470916921065592),(1369,1135033563357347961),(1370,3547447),(1371,1040433780048076967),(1372,604180029024783564174210605108),(1373,544988887400448056),(1374,1585329197751697425),(1375,1711436585126035539),(1377,8523296573793340145704),(1378,103915996954786),(1379,1711436584052219964),(1380,15385147560759206117436),(1382,109958746873937),(1383,124259109470341),(1384,113945944395045975534002214),(1385,1153061708783009975),(1387,8855337941832351522872),(1388,9445881522749001547966),(1389,12618144956902162473030),(1390,819708464737198134),(1391,93695551301644764466978838),(1392,9002984002601855647837),(1393,3579091736498750930966),(1394,972894631594852533),(1395,38388006873161902185701407),(1396,1878069772278399068),(1397,139104932995303),(1398,9002984003701568995476),(1399,9371909852130196578344),(1400,75566940623001156706558099),(1401,226505905651792),(1402,1121500773102297223),(1404,7748727289401961281181636551303190),(1405,55010810828463085493854261),(1406,106390158108042179981795401),(1408,17181909193),(1409,140200014823574),(1410,1035927977974112310),(1411,1153054011731583152),(1412,38085074311364760144543774),(1413,116556621946973),(1414,4612235510914549719069),(1415,16711999701),(1416,314474552673922235021151223861),(1417,16711999703),(1419,12544348967910376710164),(1420,14093884496544566927454),(1421,12544348966810663755796),(1423,127008023060646),(1424,1040453574143418566),(1425,15089819494550180372486),(1426,972895730301067411),(1427,1035937877672796214),(1429,1099008066618425413),(1430,74356280534697629862477956),(1431,614092010897345138692159750264),(1433,119311306784854),(1434,127005875388591),(1435,954832945628569655),(1437,9076770962401871954055),(1438,31133234447846165530722324),(1439,14093884498192089145375),(1440,14429905059),(1443,16711999704),(1444,139100905914530),(1445,1157564203730337832),(1446,1040435979809603759),(1447,3088727),(1448,12986944728738600394823),(1449,1148550411634393254),(1450,4686035992510107934751),(1451,140200014921894),(1453,126457259958313),(1454,1153060609606951100),(1455,8855473099851636269140),(1456,1035945576267300947),(1457,819750800968704151),(1458,102767844923409111796326482),(1459,1108012517093875847),(1460,1121530462130192438),(1461,124807187701924),(1464,124806717800596),(1465,118211795779765),(1466,77380661420849018577494191),(1467,1135039062928752761),(1468,73752407920702323718111382),(1471,9150404785519161172053),(1472,42540468498609103542788855944636022918),(1473,1040435979809628310),(1474,8523368653936024158343),(1475,16712081621),(1476,131956831363102),(1477,9408663735841026490518),(1478,75262347457872778935148598),(1479,140200014946454),(1480,141299526451350),(1481,136903760986196),(1482,1139528917520589001),(1483,12618036868861838041110),(1484,9408947495606255190178),(1485,74356280566225577106915463),(1487,138553297944785),(1489,4686035992510107918365),(1491,1116992766971650089),(1492,132503634845858),(1493,9445881521099733975103),(1494,131954818097193),(1495,1135007169977704471),(1496,1130537662727880868),(1497,14093884498192089202719),(1498,1121500773102297238),(1499,1153054009718317225),(1500,940937193163787259717503000632),(1501,1585320401255964703),(1502,12544276913065118244884),(1503,572010485097603134),(1504,1148550411634221218),(1505,1585336894333083677),(1506,14093884489946423025695),(1507,1121528263174127700),(1508,38386973864503724162400276),(1510,5192928284428571947153069450952824),(1511,77380661434362020106969276),(1512,139652943814862),(1514,9076798002144061571095),(1515,93694961005834405560000519),(1517,1148557009710989502),(1519,208924121587772),(1521,126457259958300),(1522,9335043411426850447508),(1523,1711436584052031547),(1524,1711436584052023325),(1525,110512731136164),(1526,1148557009576886460),(1527,9408979020803647135934),(1528,12617996332616565121031),(1529,9408924967160140701858),(1531,139100503318676),(1532,74357756485899307592335528),(1533,1153061709319864501),(1534,1135039055815188553),(1535,1157525168114761782),(1536,4686036004055785652309),(1537,141295700902000),(1538,1148550411634589886),(1539,9372031483962671571127),(1540,1135039060915486841),(1542,12987079838376689000521),(1543,108312969494662),(1544,968378385771700374),(1546,633901773896676362166604251298),(1548,76171329628733088586154132),(1549,139096341872727),(1550,277331515939624790701357154348),(1551,277331515939624790701357154365),(1552,4464526443738177241144),(1553,8855419053362740609158),(1554,8523350635138126258308),(1555,1148557009375109293),(1556,981902380337037398),(1557,1153024870982221999),(1558,7969961829224622252167),(1560,1144040762612105337),(1562,140203236188335),(1564,1585381974309847132),(1565,9150670547930928717944),(1566,51176616625322833748344866122240245766),(1567,1144052852139499615),(1569,4686035998008136097852),(1570,4686035998008135876639),(1571,136905774579814),(1572,122408425186410819356295234),(1573,88558502237201202464522306),(1574,9408979023553701060770),(1575,109959283875936),(1576,945896811412502722554310058062),(1578,92365352788008),(1579,9297978721614351212598),(1581,9445877012551230136485),(1582,74357461319984127709347974),(1584,93091900048575593386975273),(1585,972891882211819653),(1586,1711471770639106140),(1587,119860593524832),(1590,96218610172040),(1591,4686022494356415168604),(1592,1720444885033402462),(1593,77380661420849022000152751),(1594,1148557009375371469),(1596,127006882062502),(1598,631425893670518139329705582754),(1599,9076649365212134449314),(1601,1148538315999994054),(1602,9408947495606859612358),(1603,1076486768202145926),(1605,1121499673456427156),(1606,1153058410315284695),(1607,9260828528288239157308),(1608,6936816843473492813817582807203844),(1609,1121515615501860904),(1610,131954818482297),(1611,3088737),(1613,1153060609002799277),(1614,37783433413500033770684472),(1615,16712081624),(1616,1585320401457192977),(1617,77078356138417978839834786),(1618,1153054009718317232),(1620,15975623494759893843988),(1621,756658069148606504),(1622,756673463385301032),(1623,16711852215),(1625,4686035998008270037021),(1626,999917878962176183),(1627,314470925933356883129806602257),(1628,37783433305411993446514748),(1629,309521886228244376420044210193),(1631,17114800309),(1632,1134999471584419880),(1633,7932856639454627004456),(1634,3579091739247999860758),(1635,139104933036248),(1636,16980582616),(1637,37782510954696409709248534),(1638,38386973864499874328125469),(1639,4612122919274464043068),(1641,4612122919273994035229),(1642,4686035998005518393373),(1643,756674562896945192),(1644,4686022487209388245054),(1645,42540427918933105754469548990692835390),(1646,110513066680482),(1647,131404995559591),(1648,1724947384947671100),(1649,1148557008704086178),(1650,3579091739247999885334),(1652,9297731038477849919543),(1653,999917878961954963),(1656,115458614451231731256582184),(1657,1148557009375518882),(1658,950370033166598281),(1659,8486470664937690030214),(1660,1035944473803038804),(1661,4990042280206309504225034221305990),(1662,14093884491596093440062),(1663,972895180478136453),(1664,12618009843415648755743),(1665,77380587606845629893542076),(1668,118209647952019),(1669,136905708413109),(1670,1035925232349929606),(1671,66801121450496542247518344),(1672,954873084783272105),(1673,972895729294057607),(1674,22885113912),(1676,4685968444012919971871),(1677,9003002018649834406021),(1678,9445881516150320775343),(1679,16712081639),(1680,9002898420463094104198),(1681,118211661512887),(1683,103366241058949),(1684,309521583221868576985877766166),(1685,17047478477),(1686,999917878962151559),(1687,4686036005155297280092),(1688,136904700715105),(1689,127007083389097),(1690,16711753911),(1691,77380144857966262831538351),(1692,4686036005155297280085),(1693,3579082729299630284831),(1694,77380587633871624093409445),(1695,1148544913740783817),(1696,103366241099924),(1697,12987016787982040137745),(1700,120960574890117),(1701,131956832010361),(1702,1139537157682937943),(1703,93090424327065744601137181),(1704,99517144924307),(1705,1139548161054703836),(1706,206716306645045),(1707,628947897750357090497287733383),(1708,14020097521897922011165),(1709,14020088513049064284205),(1710,129757875970212),(1711,9076901588234025877654),(1712,126035128795205474451865645),(1713,113944468601473584639393799),(1714,1153061706366836926),(1715,12027736547755672788998),(1716,1108016365720846375),(1719,1139543212043968681),(1720,134702926586022),(1721,1711436585126027349),(1722,72846303991423745291264162),(1723,17181909205),(1724,9076770979996205965462),(1725,16980582613),(1726,9002984002601856114836),(1727,1585336894333091871),(1728,9372080965826292457557),(1729,1112515566226948150),(1730,16980582615),(1731,139104933036245),(1732,9076770979996205637767),(1734,7969930299079227113605),(1735,1153058410315055285),(1736,1135039063399170237),(1737,99517145071778),(1738,16712081609),(1739,9003074081739215569064),(1740,1153054011597381808),(1741,16712122609),(1742,963883583378350217),(1743,135802303979684),(1744,193529012559952),(1745,9371513496330056687701),(1746,314470926228392185669124931588),(1751,115457101755155197662257183),(1752,141304357847136),(1753,140754200223925),(1755,16711868597),(1756,118211795820692),(1758,1035941177416278183),(1760,140204444647625),(1761,117112082866324),(1762,2271904729128305565936462770585606),(1763,14093884498193632993367),(1764,124826276812127629019258942),(1765,118210252169382),(1766,1585335794821480533),(1770,77380144848943670346965168),(1772,819754093932625941),(1773,14093884498193834369118),(1775,15385147574503235821645),(1776,9408965512753543889085),(1778,14647106643980540108804),(1785,981897982156013608),(1787,127006747828393),(1788,76170296588540364503556244),(1789,103366375415977),(1790,16711852221),(1792,633902378027517745761166540976),(1793,819717261098623030),(1794,170158797070203461017491916287379673071620),(1796,1116985626119446648),(1797,105015642783906),(1800,12987264485961545457704),(1802,72845750530552538885849223),(1804,99517145038984),(1807,819701865049923605),(1809,1116958684795887703),(1810,262463237855265752723526688774),(1811,1035883995092918293),(1816,126451958153257),(1817,1824030971037630470),(1819,8154433770812566175880),(1820,9076883578784056729766),(1821,126455112474720),(1822,140203907670151),(1823,1040432130780577942),(1824,1116958684795871317),(1825,1116958684124471319),(1827,140204444647573),(1830,8781551007874012880937),(1831,9408979025751449460898),(1832,60449870063460758365732919),(1833,7379517332450462810184),(1834,69516998200531961523093559),(1835,136905574113496),(1836,9445854478608161480873),(1837,1157562008867946598),(1838,1116958685869645905),(1839,623995533130283236387110584452),(1841,132504910110884),(1842,122610379292876),(1844,1144040760464621689),(1845,69521204585161854402232454),(1846,933476609773169363827777011767),(1847,16577495204),(1848,1035927981732978822),(1849,38085074311364760010285086),(1850,74957828471585545730539573),(1851,9150125545847375175733),(1852,279805582297442758076450619465),(1853,1076477972109123721),(1854,124807321936022),(1855,74958086852117661686865951),(1856,74960115971435126881706066),(1857,1148557007630491810),(1858,900820540922560584),(1860,60450977016729465528950815),(1861,972894631259168916),(1862,999917878962077875),(1863,609133602681357510002217107588),(1865,34155954870293305093595158),(1866,41208501998673611033186379119163007007),(1867,1143983580289343509),(1868,21103786620225480697445307646606786604),(1869,124809201172684),(1871,9445881522749001294014),(1875,1139528367697477686),(1876,77078356138431724748464290),(1877,1121515615501746216),(1879,65894242622850078675615876),(1881,9335047913926496157736),(1882,954863736451006548),(1884,9408979022453518598306),(1885,139104396001444),(1886,16712081591),(1887,102265924141192),(1888,135252212474006),(1889,127007888842916),(1891,131952670613532),(1892,9335169515514951745656),(1893,139104396042404),(1894,127007083225174),(1896,117111948648584),(1897,1121523315036356692),(1900,11342733384),(1903,14905446626656480772125),(1904,1022608294668062850242652594198),(1905,1022608294668062863439006777431),(1906,127005875363990),(1907,119861063303365),(1910,14295670947),(1911,140204713058492),(1912,77380144857966263838302384),(1913,17614339905927684190041041413173665798),(1914,92362802389045),(1915,633902378470275654318923940002),(1916,140754200207561),(1917,1531274456545533971),(1918,42540468476322859470383818767812706438),(1919,767586900635487151066496557109),(1920,544988887534764088),(1921,1585320400316342301),(1922,1099010815397830852),(1924,34155954870289455863029782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c38589f11041 0x1f5c0db8e8504ba 0x1b040e441b78f66 0x1ecc3eb81b70ba6) (w 0x226405e88a0836f 0x129458685851042 0x72624388011152 0x36467b8d891605)) (q (w 0xe3e2e6844907f2 0xe3c36081c9116d 0xb640db88b90b9a 0x6de3d987d71156) (w 0x6dc025813f1041 0x19540178187114e 0xdf46fd402f8242 0x6de33d8174830f))) (q (q (w 0x9020a2c1451a4d 0x174c06c8b410256 0x28c428186ae8393 0x1b0c36a826d0582) (w 0x286435186750bae 0x144c0ef81bd1706 0x29bc15882750e62 0x33642638c6f125a)) (q (w 0x7242f5804b0486 0x199c3da42418096 0x904239847f090e 0x189402581c9113e) (w 0x16f44fb4241805e 0x189c239866684db 0x1caa160c28d1886 0x38413682c11556)))) (q (q (q (w 0x90406880d50392 0x726025802f0312 0x203466e80331c75 0x6de0db82f48483) (w 0x12c01781c90481 0xec45e08d0c8393 0x13dc71d424185ca 0x2d5c1208ac518fe)) (q (w 0x17341658db114a2 0x9b6109880d11d2 0x39c60c8b0b14dd 0x17a4235818901c2) (w 0x2e0456984990b42 0x84c3258bf3171e 0x5741538e0b051a 0x4a456281eb02d2))) (q (q (w 0x382c5a6815d1cd2 0x9b41098129158a 0x333c44c40e1854e 0x236c44f87eb02d3) (w 0x121c12c85d3017a 0x24443e38e0b04b6 0xa9c0708b57104e 0x3861368213051a)) (q (w 0xcc41381871cd1 0x2d5c42c824084b7 0x1734165864b14a2 0x4840e480e104b6) (w 0x11d2070c04b0426 0x12c07085170552 0x30a2070c02f0242 0x160c1ee84bf08de))))) (q (q (q (q (w 0x17dc1628ba90a66 0x382c29880750c36 0x2ea42998d030ca2 0x19447058531058a) (w 0x113409887528393 0xf7a120cc1b119a 0x399423185d7192e 0x382c299824108e6)) (q (w 0xbc32882c51752 0x16dc07086ef0242 0xbc0e485930b2a 0x194470585310c3e) (w 0x34cc2b241c98242 0x382c5d485310392 0xb140908651005e 0x4c4a241c98592))) (q (q (w 0x722120c017001a 0x72616482411692 0x2332136cd4d119d 0x11d401742c19836) (w 0x7f417242c58242 0x16642d38bf885b3 0x14a43e98d970af6 0x1944070821f0b6a)) (q (w 0x2d240fe82ab0392 0x2d243818121058a 0x904090802f058a 0x194c3248562805f) (w 0x2c3c2278ea68393 0x15dc6124241968e 0x3672162c4d11bee 0x6a40b08ebf089e)))) (q (q (q (w 0x170c32481c90d76 0x10d422b831106d2 0x2d1c3b585df10da 0x13442d782411a3e) (w 0x24ac25587d08353 0x21ec36285eb0a42 0x219c1ea86490352 0x1dac68f887508ae)) (q (w 0x21e45a3886908fe 0x2d1c22a886d0482 0x114428588668353 0x219a1bec47f10d2) (w 0x21d41be8afd08ae 0x6a44158b470ca6 0x14f46e3877d132e 0x177443d84d1086a))) (q (q (w 0x1dac436824110f2 0x6a4227886a8353 0x113c3bf41a9968e 0x365a120c9c3195e) (w 0x30d4307437d8a76 0xea666f8432871f 0x270a1efcebd0351 0xd343bd4433889e)) (q (w 0x16bc219434d810a 0x2c69a8e5e8867 0x2442d584330806 0xda41b9837d0346) (w 0xcc2e1874b0392 0x10d41a68b0f0c92 0x16bc3b5864f09a2 0xda400489928123)))))) (q (q (q (q (q (w 0x111c53381c7029a 0x13442d785c30d8a 0x300466987c68347 0xd426c8521113e) (w 0x1344019804b0b5e 0x158a01ac76b0c92 0x397c3b683691dca 0xcc69a81a3006a)) (q (w 0xd345878649010a 0x193c12084d1086a 0x95201ac5af0ed6 0xea427a86bb0782) (w 0x2c3c04882df006a 0x2d1c3b58649069a 0x13442e1843507be 0x2a7c3dc40358352))) (q (q (w 0x32bc22782df119a 0x17ac5a380330096 0x1dac4ac864911d2 0x1f4201ac0350352) (w 0x20c3db4091894a 0x31140c441a38f6a 0x70a0d4c28d0552 0xf46d241c38596)) (q (w 0x128c56d8dc71236 0x1f6c66a87b68393 0x153419684bc8483 0x33601e80cc84ab) (w 0x242c1ea889f067d 0x23a46d1876b0ca6 0x2d1c46d84571172 0xcfe2d98e568553)))) (q (q (q (w 0x4921a6c5c31a15 0x1f1a1bec0831282 0xaa21d4c8db08e2 0x2c3c46542a99626) (w 0x177c16242a98552 0x10aa162c5db09a2 0x2aa1efc0cb0632 0x940e440038006)) (q (w 0x251c4d083f5080e 0x2ae3b4876f1242 0xcfc5528d0b0589 0x371a0e4c5ad0b86) (w 0x35643b489471a62 0x177415481c90096 0x16b446487b51176 0x170c5268b13117a))) (q (q (w 0xfb423f80aa8393 0x2ae03e84a30ad6 0x15a42f889771b8d 0x17ac05586070ade) (w 0xd42ee82a9058b 0x2d1a19fc1c908fe 0x2a12201c5d51406 0xd4154840307aa)) (q (w 0x10142d6877f08fe 0x16b43bf833f0bba 0x235219fc1c9080a 0x1774154807d1b36) (w 0xd42e1833f0caa 0x72420285ad0efe 0x7242778034867f 0x177419f88cd0552))))) (q (q (q (q (w 0x94c35b89188393 0xcfe15e86b90ef2 0x13b20e4cb130391 0x13bc154440381ae) (w 0x233401a876b0c92 0x363c02544339626 0x10cc52688bc886b 0x1eac12844338b86)) (q (w 0x9361218087049a 0x2202223c0bf1545 0x9c402544038806 0x21c14b8e0484e3) (w 0x34c44044518486 0x238446444038806 0x260477a8ce888c7 0x23640208a1b0096))) (q (q (w 0x170c2ea8cc70efe 0x10658981c9006a 0x10602084551da5 0x2bac11f871b1405) (w 0x10143bf8cc70106 0x7242e185d50082 0x2a1415440419626 0xd3446a83d5197e)) (q (w 0x2c4c45d847f006a 0xa121a6c43308aa 0x82c22a8b130c06 0x7241a6804b1dea) (w 0x12b43ec434d806a 0x20cc2858bc688df 0x1dac32482a900fa 0xd42e1834d1b36)))) (q (q (q (w 0x115402084330392 0x11fc1f68e508393 0x115c0e489611406 0x10421980350baa) (w 0x29c2284035968e 0x2d9c5c24041813e 0xaa6645804a8393 0xfec3ad82310c41)) (q (w 0xd6a118c5f7091a 0x3aba1a6c32b16ce 0x546114433801e 0x15044bc44518032) (w 0xcb441286f288e3 0x148e4ec879a897b 0x1142219c0150865 0x3642299c48d091e))) (q (q (w 0x367c1818615193e 0x16bc0a08e6f09b2 0x136639985990bce 0x296c1238dd90ad5) (w 0x296c57d86550096 0xf6454142478096 0x21ac23f87db0f2a 0x2aa452d8247119a)) (q (w 0x262c45e42478caa 0x91c29dcb5f1176 0x12c32786530efe 0xd42f38aa909b2) (w 0xb1623f82c4848f 0xb8c524812f17d5 0x2aa410582c50f6e 0x1382162c5eb0bce))))))) (q (q (q (q (q (q (w 0x29c04f89871bbe 0x15ac3bc831f0636 0x2441f68dc714ba 0x2da4438886b171a) (w 0x296c04385af058a 0x2462f58aa90caa 0x244436894b1199 0x2aa4327877f0a76)) (q (w 0x296c01a8c9f0bce 0x24626c804b048e 0x27e490894708f5 0x91e1f6847f080d) (w 0xb160418b170249 0x20d218dc3071cd5 0x1c5c41585c500fa 0x159c32a86531d7a))) (q (q (w 0x2e1c419808d108a 0x3acc2c5408d906e 0x20542c1857b0772 0x1fbc421873f0a52) (w 0x159c32a833d0ca6 0x2ab4317408d811a 0x11ee4cd8dda880f 0x3aaa26cc4551065)) (q (w 0x210c23f8c551cf2 0xd441c808307da 0x136441b808d107e 0x51c153823889b3) (w 0x136626c8c928473 0x16cc02582630f51 0x138626c826f1452 0x17ac29dccd718dd)))) (q (q (q (w 0x20e427088450a7e 0x11fc046883f006a 0x136451444e1906e 0x138627088330b62) (w 0x20dc3d484870a75 0x17ac01a88390a7e 0x23441f84e1108a 0x138629f8d18811b)) (q (w 0x332229dc58518dd 0x236046884309b2 0x12e431183bd14bd 0x12dc77344d98b96) (w 0x13647598ef7082e 0x16dc41a85cb07f2 0x21043f7864500ea 0x126478044d9811a))) (q (q (w 0x210c243826f0ac7 0x21fc2dd8aec8ad3 0x15de2e583f90512 0x119431c82b11a51) (w 0xa6443f8c190836 0x2f42dd828904de 0x121c2e583f9087a 0xa9c69045999086)) (q (w 0x106c2328639058e 0x166402580b11832 0x21043f785770b76 0x172c14484d9011a) (w 0xc3c57640b187f2 0x20e443f840308cb 0x23442087ef09f6 0x20fc2e583f90512))))) (q (q (q (q (w 0x15a42dd80b10c96 0x211426c808d1082 0x15a6158893a8163 0x161404d8d631879) (w 0xa646b0845d107a 0x1d643b1866f0416 0x121c2528f008137 0x20d42ccc7cd0aef)) (q (w 0x9bc26c88430162 0x2c6422808d1082 0x9bc04185990ded 0x1e1a26cc08d1082) (w 0x19722d6c83f157a 0x31422e8b1b0152 0x9442c385890102 0xae441c81570496))) (q (q (w 0x6c436886a904ae 0x2ec37e83671062 0x126424f84a907ae 0x13345dc87cd0f0e) (w 0x265c5f485ad0cb2 0x1d8455a8987124e 0x20b42eb87630eb2 0x21043f7883b04de)) (q (w 0x136441a8481011a 0xe6c7328e4e8103 0x19143f78bfb12e6 0x2f5449d40a98bea) (w 0x2f6c54782b107d6 0x1d6424c8ab5130e 0x172c2eb85470ec6 0x20442180a90096)))) (q (q (q (w 0x2c441984d9106a 0x234420884504de 0x2a613785d68103 0x20d411f85990f1d) (w 0x1014046884104de 0x120465584cc8163 0x20c20abc761132e 0x175c0588157089a)) (q (w 0x2c6046884104de 0x9bc41a85991119 0x1124058808d1082 0x20604080b11066) (w 0x1ea2058c3d70999 0x8bc41040818102 0x21043f7882b0662 0x1d411f4157811a))) (q (q (w 0x2e54269423f906a 0x1f8c11f84b71be6 0x330404688410ffe 0x348a0abc82b02ae) (w 0x151c419423f8596 0x362443f8e8a8497 0x3642248b031026 0x126412583f90b9a)) (q (w 0x10bc046884104de 0x12e46f9424b8f52 0x20ac125842f096e 0x1d844cb87208497) (w 0x55c04688410152 0x2114040824b106a 0x32b42634081906e 0x21040548761132e)))))) (q (q (q (q (q (w 0x2043128aef011a 0x92e41a888d02af 0x9460468841106e 0x17ac6ef836309c9) (w 0x20c1f6884308fe 0x20d4054875904a2 0x20dc2b3833d04de 0xe8c040808d1082)) (q (w 0x10ec6318cc284a3 0x94422683231a5a 0x2774421425187ba 0x20cc780847308fe) (w 0x1c24505858d0fda 0x1134631835d00b2 0x234420883704de 0x9441dd849907ba))) (q (q (w 0x204312825107d2 0x95e2558e1084a3 0x18745f2863d0095 0x16dc41a89e31056) (w 0x22342f48b4b005e 0x1894130862b1086 0x2344208567067a 0x1d8c33788330102)) (q (w 0x3302191c757128e 0xc8c15e882b005e 0x1894046884108e6 0x20dc2558567067a) (w 0x23442080a90102 0xd9e26788328647 0xc1447e83811519 0x24943bc89270b76)))) (q (q (q (w 0x210c5e88cb51056 0x111419183671d66 0x20dc128862507f2 0x210412588330102) (w 0x175a125c837011a 0x3842128c4ab074a 0x92c2eb8761132e 0x210441b826f0956)) (q (w 0x92e3e68081011a 0xaf44a489bb1b71 0x12ac0ab885f1056 0x20412587a90f9a) (w 0x20920abc837080a 0x3b0c2688031037e 0x36e40da83270b9e 0x55c446883508fa))) (q (q (w 0x92c0468841080a 0x55e04788208063 0x21020dfc45f13b9 0x3cc13d4323811a) (w 0x154c69b863684f7 0xe065da804a86cf 0xe8e1b984b71469 0x178a10bc2170095)) (q (w 0xe962d8841b0b36 0x24da1f4c58f1761 0x1d4460442f8b76 0x194464d447d91fe) (w 0x12c66e888c893f 0x2014301826704d2 0x35c0da44cf8106 0x4e609c804a836b))))) (q (q (q (q (w 0x12a11ec23d0095 0xa84025423b8476 0xa9e153804a8543 0x12a05bc0b70095) (w 0x2b40254237846e 0x2ce059804a815b 0x12a269c5b30095 0x16fc02544d98b72)) (q (w 0x16662de804a89cb 0x12a109c2130095 0x85402542338466 0x5060a0804a842b) (w 0x12a0a3c1470095 0x87c0a6414b8296 0x166e4ab804a829b 0x12a2d6ca330095))) (q (q (w 0x1c7c02545b394ee 0x16f65c7804a8b73 0x12a014c0290095 0x2dcc02545bf95ca) (w 0x176e535804a8b87 0x12a2eecb2f0095 0x1c4402545df9716 0x18565b5804a8bc7)) (q (w 0xaba30ecb710095 0x37c02542af843e 0x188e6a8804a81bf 0x12a313c8070095) (w 0x2fdc025462b9822 0x18e6613804a8c5f 0x12a31ec9f70095 0xf24025465992e6)))) (q (q (q (w 0x1aa657a804a8793 0x12a333c6670095 0x348402546af9a82 0x1ae6684804a8d6f) (w 0x12a360cdb30095 0xa0c02542ef85de 0xd1e1a3804a8507 0x12a338c6710095)) (q (w 0x4fc02544c18982 0x1b0e65f804a827f 0x12a362c21f105d 0x31fc02546d19556) (w 0x1bf670c804a8def 0x12a220c4410095 0x27cc02547039cb2 0x1c4610f89048e13))) (q (q (w 0x12a38dcd110095 0x35bc025471f955e 0x1cc64c2804a8e43 0x184239fcca30095) (w 0x2de40254611843e 0x19ae10f866a8e97 0x12a3a9ceed0095 0x36dc025475b9bf2)) (q (w 0x88610f82208ebf 0x12a095c12b0095 0x342c0254095812a 0x22e045804a8ecb) (w 0xa123b5cc250095 0xd3c025421f843e 0xce019804a850b 0x12a1a7c95f0095)))))))) (q (q (q (q (q (q (q (w 0x624025476d9b26 0x106620c804a8313 0x12a257c4af0095 0x2e4025477b9a4e) (w 0xefe1df804a8173 0x12a3c7c7c90095 0x213c0254187830e 0xa4e149804a8f37)) (q (w 0x12a12dc25b0095 0x33740254145828a 0x1f26426804a8f57 0x12a0d4c1a90095) (w 0x8e402542318462 0x231c01a88be8097 0x1f4e2f5845c8473 0x1f8e46b8b7f121d))) (q (q (w 0x233a3f6c20b1a9d 0xae451347ef8796 0x198c33f80cf0566 0x4cc4f54007800e) (w 0x35d441a40cf814e 0x2024280850d119e 0xad40ad467f867a 0x13c45838e9a82b7)) (q (w 0x1d404187d8856b 0x99c04d8d54900f 0x26e1218087090e 0x20763ec80830fb5) (w 0x209611c8083119d 0x16ae2fe82150b55 0x1372233c46701f9 0xb740f845fd8c3a)))) (q (q (q (w 0x363442e41f1859a 0x338c30f4827864e 0x189440f890d1302 0x10e42d28d3e8c3f) (w 0x1d9a416c3270b9e 0x3562417c4610722 0x10aa41dc4871252 0x251c490831515f2)) (q (w 0x180c4aa861a907b 0x143441948458ace 0x1364422859f0e42 0x1c8423a88a68e43) (w 0x1c863288579100a 0x211646389631991 0x21143ec84cf0959 0x12f435d44cf867a))) (q (q (w 0x173c3d584d1073e 0x18941218805064e 0x12f626788bb089a 0x12f4267c4fb117d) (w 0x12f6462833d108a 0xa9c0e5808b00dd 0xc2411b80370c3a 0x18d201bc14b00be)) (q (w 0x1be2e585fb096e 0x192c46385c10e2d 0x99c12741cb9196 0xd4c21c46358416) (w 0x20c09243498692 0x16342ce823c824b 0x10e614c870e86a7 0x261c0d08bbd0dcd))))) (q (q (q (q (w 0x2545a78d548b3b 0x30c42748d010102 0x4945aa88e90a1a 0xd140d146bb867a) (w 0x25c6aa8761068b 0x1b9e46684ab11a2 0xab4387c50711a9 0xa4c46a46e78dce)) (q (w 0x9a41338507106a 0x233437388d904a2 0x90c3f186bb11b6 0x141c33f88d48d77) (w 0x1aec46b886b0cff 0xd0c1a0897a8d77 0x49423f83ed134e 0x2f8c6ba87a88dcf))) (q (q (w 0x16f412d47178f4e 0x287c44c80bd131e 0x49423f84a507da 0x1f04211871684b7) (w 0x141c286833d04b6 0x238c6ba88dc84b7 0xcf412d880d106e 0x1404283850d0846)) (q (w 0xd041118cb884b7 0x1b9c58885eb04a2 0x2294252809510f6 0x2c9c3fb886d1056) (w 0x1434280825b01fe 0x23c212dc125067a 0x207c211833d1aea 0x91c1a184c28dcf)))) (q (q (q (w 0x1c6449089870e5a 0x49423f83ed1226 0x1b9c2b989fe8e2f 0x108c19e871711e2) (w 0x39d40194573903e 0xfb44838e7911e2 0x1b9e252812508fe 0xcc1178851121d)) (q (w 0x207c44d88fb024a 0x243a373c6e711e2 0x166438f863d0352 0x210428286e68e2f) (w 0x21dc47284a50ae6 0x4ac1df425b84b6 0x96c46b85d3103e 0x17743a543bf90ee))) (q (q (w 0x207c37b82130f4a 0x194448645738ba6 0x12ac66687c28bbb 0x97448782b111ca) (w 0x174c44e821b1026 0xa3c13d46e781b2 0x197403c81f5056e 0x16141f882fd00e6)) (q (w 0x2a3c20786470b12 0x1cbc3968673130e 0xf5c25584c50e6e 0x1e602a8481014a) (w 0x5bc0fac50511e1 0x210403c890f1606 0x1e7401c80d91136 0x243203cc8e50f86)))))) (q (q (q (q (q (w 0x62c66a81c70c36 0x2a6c48782db05a6 0x27c427385a31332 0x27ec0b18e091606) (w 0x23943e180790f4a 0x4406c85d3103e 0xb6c73e40798dce 0x14dc1f4861b09be)) (q (w 0x103c17c85b50292 0x1314486872f130e 0x120405284ab19aa 0x70e32281c28293) (w 0x70c13dc7e11219 0x52448788130b2a 0x23943ce83d70f86 0x524155827a8293))) (q (q (w 0x23943e1879d07ae 0x27ec28288408293 0x52471f899911e2 0x174c40f80d900f2) (w 0x23ec12d887711ae 0x4460888a7e80f3 0x5260a980c5049d 0x4461058111049d)) (q (w 0x23320a9c3031e09 0x1434454425b88fe 0xaae32582d884f7 0x2dc2208a4d11ad) (w 0x8ec2d48dc304f6 0x4fc41a80b70b76 0x22a4286883484f7 0xadc6fe88d6856f)))) (q (q (q (w 0x1d6a15bc27b027e 0x33d4077804d1a1e 0x18c401b8dc30e56 0xadc182866708a6) (w 0x202405b827b0af2 0x13341eb879484f7 0xd427e88ce856f 0xb6e097866c85b3)) (q (w 0x22a21f4c4fd11a9 0x1ccc46b42d985b2 0x280c6cd83e887e3 0x235c01a88cf07e2) (w 0x193c58082d887d3 0xf6446a42d991ae 0x121c4a48a830526 0x19342c543f1857a))) (q (q (w 0x193c16c8b0111aa 0x1f6c44f83f111b2 0x170443587b70f2a 0x235c1f485c71372) (w 0x13fc46a42d9919a 0x159c282865487d3 0x233c1f48035119e 0x235c16c8835006a)) (q (w 0xfa63e4879a85b3 0x70656c81c10af5 0x23521f8cce11249 0x20d428485030fde) (w 0x139e10b823a89bf 0x17ac5468c1f0c15 0xf4c46a82ad11b2 0x129c24e84cd07b2))))) (q (q (q (q (w 0x23443db837f0902 0x1d6449388cd110a 0x382156c761132e 0xcc467850109f6) (w 0x1eac41a449d85b2 0x1aec2eb88a904d2 0x17544048625055a 0x1e5416c827b1176)) (q (w 0xab624e886b0fb6 0x50426089510639 0x175c13488350a36 0x127443582d91012) (w 0x181c14d8c1c863b 0x23641a885850c16 0x22a41e988d50e7e 0x13345dd8abd0952))) (q (q (w 0x249c4cb837f056e 0xc743ac8761130e 0x1f6c24082ad11b6 0x22ec46687950f6e) (w 0x221440488d104f6 0xab6404822e84f7 0x206a13bc3b104ed 0x20d445488a106f2)) (q (w 0xb6416e85030cfe 0x17341568277119e 0x202446a864b0596 0x2c1c2fd8c28855b) (w 0x7f42a98a450896 0x143446786a7059a 0x192c41a850309be 0xa6449a41fd85b2)))) (q (q (q (w 0x33cc1a8c8d9063b 0x40c44183c50a42 0xa4c102864b1012 0x14a41e2835086f3) (w 0x192c2bd85810a42 0xa4c10287b7119a 0xa3408e8a7286a3 0x114363812f0762)) (q (w 0x99c102864b0246 0xde443582d90526 0x7f41a885530f6e 0x11646a82ad119a) (w 0x21e208ec48708b9 0x3b42091c7ad0532 0x7f63188a4119ea 0xa4e14c84870cd1))) (q (q (w 0xd6c1c983b50865 0x114c18285bb09ae 0x290467a83fb0b4a 0xf920fec1fd0c62) (w 0x7f41758391076a 0x18c4276805906b6 0x7f42dd845310ae 0x13b402c835f060a)) (q (w 0x16ec42b83050c62 0xbca156c1fd08a6 0xd461af835500b2 0xbdc1ad80630cd5) (w 0x18c452082f3113a 0x7f442b83050b7e 0xab21aac5bb08a6 0x4244a6435f9b2a))))))) (q (q (q (q (q (q (w 0x2e9c10581550192 0x20ec4878b0310ee 0xa6447287e7094a 0x23c404c88410f86) (w 0xd7c4b6890d05b2 0x1234194804d009e 0x16400a824506b6 0xf1414385bf06aa)) (q (w 0xd441ee82eb0722 0x114c2dd81fd10ae 0xab452083050c62 0x16470a82ac8213) (w 0x2aea143c30508a6 0x9141438e3b0dde 0xbac1e2847300b2 0x18c42dd885706a2))) (q (q (w 0x7f42df81091482 0x1c42084c30508a6 0xbdc1ad849500c6 0xe4408482f306ee) (w 0x16fc175885706a2 0x2904318845303fa 0x175a084c3050b76 0x54c63341fd84fa)) (q (w 0x2e6a0a9c59f0bf6 0x5b471c4245809a 0x6ec30481d084fb 0x17ac12180870416) (w 0x249c0fe84770906 0x31ca0e8c5d70eb2 0x14fc69742878c96 0x49444642ad8946)))) (q (q (q (w 0xd46084882085d7 0x20840ab842f1be5 0x17ac52587a882af 0x84c398828d0102) (w 0x1d6449382eb1056 0x2021aac8370152 0x1d5c4a382eb19e2 0xd561aa88370152)) (q (w 0xd7e3d48d590101 0x2a43ac892706aa 0x3252175c83705d6 0x1f2c510415782ae) (w 0x1d0460e86611892 0x18142938c0d0e7a 0xde625585f286ab 0x2aea1afc35f106d))) (q (q (w 0xc4418878707ae 0x20dc13784491572 0x1394175883507f2 0x55c41a435f86be) (w 0x2864054415785d6 0x8c2054c35f0ede 0x17dc3fa86210c22 0x173c76584d1091a)) (q (w 0x325441081570a52 0x20d405488430b6e 0xc6191803105d6 0x2a604684fb1081) (w 0x1f3401882571065 0x6f41aa4031932e 0x11fc0fe838304ea 0x55e2f58261193a))))) (q (q (q (q (w 0xc63b08031106d 0x92c42085011061 0x236054883f011a 0x210413780310bad) (w 0x2040468839006a 0x2061ea85e48063 0x3582046c14b0ef5 0x2e5c46b40a98b0e)) (q (w 0x14d422841fd916a 0x22d450189ae8463 0x29fa125c0d70846 0xaec49189470c52) (w 0x1f603e812484af 0x682137c15901f9 0x2adc3b642eb88fe 0x315c43443238a36))) (q (q (w 0xd7e585846286ab 0x236a1bfcadd10d1 0x1d621d8c8cb0106 0x30842eb858515d2) (w 0xf9627e896487bb 0xfee3c980830f29 0x11761b483730921 0x462231c53b147d)) (q (w 0x1ae208cc4b300e6 0x1adc17882a108ce 0x170c33884e50ea6 0x15e424a4467816e) (w 0x28743ae84610882 0x2dc06b80ef008e 0x19c42e183950892 0xe541878466872b)))) (q (q (q (w 0x118613d830f8b86 0xc223bc6490d81 0x239428684958326 0x8dc16e82e10d82) (w 0x2cc01b814b1156 0x824493833e893b 0x8f443681550c16 0xd426985b311ba)) (q (w 0x12bc2f5850d11ca 0x39421f420986a6 0x18dc2ae85590672 0x82447482c705c2) (w 0x22ac0c487b90916 0xa342bc82a707c2 0xc4257841906a6 0x2a04015802900be))) (q (q (w 0x3400587dd093a 0x31b2005c8bd0166 0x1434018814b00ba 0x113c472808d07c2) (w 0x118413d800b12fe 0x254018400b801a 0x13b4280850d0e72 0x13642bc823a8053)) (q (w 0x2ec3008116812b 0x83c4ea41178b96 0x464086806b00d2 0x1dcc3b4868b0d0e) (w 0x23a42f582bd0c16 0x116c236886d022e 0xb8407e81cf0c56 0xa9c15083e105a6)))))) (q (q (q (q (q (w 0x3c446f880d051a 0x4362cc823a81e3 0x1ee43cb848b01e2 0x22f42a180970fba) (w 0x85c04a81890d72 0x9ec230873b015a 0x13ec472400b8016 0x9a401840f18ebe)) (q (w 0xccc2d28d56822f 0x23742e788810926 0x24009856701e2 0x11a2078c62501ae) (w 0x18942e78333011e 0x16437e8e3a8233 0x237400985011156 0x239407888e30232))) (q (q (w 0x22aa078c0d70ebe 0x140446e41198a02 0x19641cd8bec8413 0x1644fc420f8af2) (w 0x4421d84b90866 0x35c2e5843f02b2 0x352a19fc0f111d2 0xb4c31b85590aa6)) (q (w 0xd4e00983e105c2 0x36c4145804b0d8d 0x22ac1a9850711c6 0x10fc2c985a9067e) (w 0x3ec2e580130b2e 0x35c07888e902b2 0x3c63af88e50022 0x22aa107c4d9041d)))) (q (q (q (w 0xca4199833f8412 0x2c3af88e501e2 0x1c6c01840f184f6 0x82447243338a1a) (w 0x169c11d42098ebe 0x1d541f043538b22 0x143419988e30062 0x25fc07682090a0e)) (q (w 0x239400980f1089a 0x9ec00584610ebe 0x3c60a080308017 0x8ea05cc0b908cd) (w 0x1e0a104c5930b52 0x1f7a199c7a1124a 0x119c188439b924a 0x176426e852b005a))) (q (q (w 0x166426885cf16ce 0x1424286812116b6 0xc9c17b8c5c805b 0x8f2188c5cf0cf6) (w 0x1ce42cc80ad042e 0xb402f80590622 0x39a2016c0310a06 0x8ec0d482a104de)) (q (w 0x2b410b86b90fbe 0x1ce423f859901a6 0x16405c831119f2 0xac0188503089a) (w 0x2d9c03240b9805a 0x2e45ad84d10b9e 0x9ec121802d0056 0x219a016c0310016))))) (q (q (q (q (w 0x6a6284850d01c2 0xb240db423d8062 0x2d0406c834f0c56 0x17c22680590172) (w 0x2c13d802d047a 0x364095862a805b 0x4ae13d8b410173 0xfac249850310dd)) (q (w 0xca421d8499147e 0x2cc05689c105ea 0x1fdc22680ef0132 0x5161538144836f) (w 0xbd411ec0b3006d 0x121c0db80d301ae 0x113401887f70f5a 0xd5c1e28aba836f))) (q (q (w 0x119c17982f11616 0x9a42268a17047a 0x2c016812b036e 0x9ec06b80d30062) (w 0x9be7668632847b 0x173c62e83990c39 0x8f413780b3064e 0x4ac22680d301ae)) (q (w 0x10ea11ec27b005a 0x113419383118ac6 0xc421a7c03104d2 0x2c2c1a78a17134a) (w 0x3bc05980b7015a 0x4ac0db8269047a 0xc4005827b089a 0x16644f4402d805a)))) (q (q (q (w 0x261c20782f916b6 0x6842eb85210eb2 0x2c2c04c81a904d2 0x229a095c00b016e) (w 0xc405b81a18a1a 0x4ae01680310256 0x686018830f0341 0x22e20dbcacd0a45)) (q (w 0xccc1eb87d704a2 0x8f62eb8757128e 0x80c11b81c70b05 0x2042187c64b054e) (w 0x2ec3638113180a 0x6dc11e830f0623 0x3c0455d8499078a 0x68423f803104d2))) (q (q (w 0x9ec016812b0352 0x242a016c0310016 0x4ae43a87e50a2a 0x2520d0cd7f0fad) (w 0x9c20d4c0ad042e 0x8f605b8449072a 0xc428484750241 0x2af2138c33d0af2)) (q (w 0x145c138430f8902 0x2eb40df8b5a84e3 0x8f426c803104e2 0x9ec01681890af2) (w 0x6fe04286fc805b 0x1c6c15383231a95 0x18c0df4271810a 0x9c609f8271037f))))))))) (q (q (q (q (q (q (q (q (w 0xcf40318ed90df9 0xd3e0a08a128667 0xb21cac0290e15 0x188c1ca4399869e) (w 0x17402b833301d2 0x1eca199c399005a 0x9c21ccc8a70902 0x1f9a016c02d0666)) (q (w 0x15cc2f588770a2a 0xb42cc8a05121e 0x1f9a138c27b0016 0xf5438488f109c2) (w 0x15cc43b8907116a 0x6242cd8d85121e 0x2c01681bf04e2 0x3904463427184f6))) (q (q (w 0x9c41af813f1b0a 0x2c09f802d04f6 0xcce2e2876484e3 0x10ce2408515077d) (w 0x13040a08e090325 0x118621987e68327 0xccc0c9c2050325 0x9c6016827b04e2)) (q (w 0x22d42f484610f85 0x207c328847516ba 0x261c04e865a8667 0x161439785411792) (w 0x10cc6bf8d19177e 0xf5425588fb0902 0x355a1dfc3bf057a 0x269447885cf09a2)))) (q (q (q (w 0xefc45a824b09fe 0xe440f87e70f86 0x241c04681a9113a 0x243c11e88c70666) (w 0x9ec13880310016 0x2b427341a9805a 0xf144d2835c84e3 0x1f9c2198a83116a)) (q (w 0x2e443b80e901d6 0x1f0c2f5847f103e 0x9c411e88c7011a 0x16407743338b32) (w 0x1f0c21988b51406 0x227406b83330fce 0x6a40c485eb04e2 0x9ec11e808d118e))) (q (q (w 0xb42cc890f0016 0x17ac1f887e68353 0x15e40c487c3090e 0x2e443b81a9051a) (w 0x243c40f800b04f6 0x269421f40b9805a 0x35c40f88b51406 0x35c44e41a9913a)) (q (w 0x24943f3433381a6 0x2e21dfc769128e 0x18fa05cc27b0ebe 0x178c2d18e8d190e) (w 0x2cc00485cb006e 0x11dc153881f058e 0x250c2d08de0806f 0xb1c2e580370666))))) (q (q (q (q (w 0xde23b881f054e 0x13f41898a911169 0x18342f680730766 0x350c397872d124e) (w 0x1ce243809707b2 0x1e740398553120d 0x73c29e81eb03de 0x269416a81f080e7)) (q (w 0x18dc2d085971b12 0xccc1b582e100e6 0x6241f0828d0b96 0xa9c16387c30af2) (w 0x1d2424c88f1103e 0x3f435c84770fce 0x1ce01b84b70542 0xac02f84af0f09))) (q (q (w 0x7be059800901de 0x62c0f8c4ff0061 0x18dc2a981eb120e 0xb8416e814b0832) (w 0x1cc05981ef01ca 0x172c47880370972 0x207c15382c707c2 0x167c54a403788ee)) (q (w 0xa9c16382e10896 0x207c1f080370ab2 0x112a039c43708ee 0x3bc170802b0832) (w 0xa9c16380b300e6 0x207c1f080370ab2 0x1684225407388ee 0xccc1b5849305c2)))) (q (q (q (w 0x1d2407e86b900e6 0xa9c16382a1096e 0x207c1f080370ab2 0xb8431d407388ee) (w 0xf8401b855900e6 0x11dc40f82a7058e 0x37842f48a70806f 0x172c05d890707aa)) (q (w 0x207c15382c7051a 0x62423b87c3090e 0x121c64740738af2 0x27432e414b8932) (w 0x2b244d386a305fa 0x1cbc2c285ef0a4a 0xf540408a6f1526 0xe40a58287120e))) (q (q (w 0x121c0e788fb012e 0x169c04540398932 0xf5454985210bc6 0xa1c2d185e28103) (w 0x22740598081120e 0x1d2407e86b90072 0x280c4638073096e 0xb1c24380370892)) (q (w 0xa841f081890f86 0x2c1468579054e 0x2e423b881f0b96 0x9c201bc02d04f6) (w 0xaac0d740398b32 0x16640a385ab058e 0x172c11b8353085a 0x1ce23b881f01d6)))))) (q (q (q (q (q (w 0x8dc03981470175 0x1ce23b881f01d6 0x2d92040c099141d 0x22e4c38927157e) (w 0xcc207eca99120d 0x1134075814b8d5e 0x2e413d847700e6 0x622039c037005a)) (q (w 0x7be239847f0cb2 0xb1c40c81450805 0xf245e6845d0e92 0x166c4c08659041e) (w 0x207c2e586250312 0x20216ac23d08ee 0x14e411b86151656 0x8f446383d5028e))) (q (q (w 0x16a402543b3920e 0x12e3a483b30352 0x34b412583b30ecd 0x12c1388145113a) (w 0x172c0a2833302b2 0x8f446381ef00e6 0x9ec01680b908ee 0x12e01b82710016)) (q (w 0x22d402c89a513f1 0xdc0398271103e 0x2e423b802d0e92 0xc20a2c27b0012) (w 0xf54040850b0d5e 0x22c0a54081920e 0x20417c83a10a42 0x3f439783e700da)))) (q (q (q (w 0x125c0048145067a 0x1d2402582d50c06 0x8f446381ef00e6 0x2e423b800b006e) (w 0xdaa025c02d04f6 0x207c3a4804b011a 0x9ec01680b908ee 0x2d92025c03704e2)) (q (w 0x3bc036c72f130e 0x92c50e83eb01fa 0x9c4025889d1286 0x1cc16a808d0666) (w 0xdc11e88c703de 0xb405c84770016 0x2272025c59904f6 0xe604684770072))) (q (q (w 0x22d44d28c3b06b9 0x5640048011103e 0x1b4262408181ae 0x10ec21f849907d6) (w 0xaac550828a80db 0x192c1198147058e 0x4406b815901f6 0x12c01b80730072)) (q (w 0x9ec05c8477103e 0x16641ed4011805a 0xc402a86b105f2 0xcbc0278767031e) (w 0x35c1eb806d0626 0x4430a80810132 0x1e7416a85cb01d2 0x1cc01c80d702b2))))) (q (q (q (q (w 0xdc11e88c703de 0x2e423b804b0016 0x10fa005c02d04f6 0x2c07780470412) (w 0xdc039803901ae 0x9ec01680b90b96 0x4601181848017 0x1c7a016c2470249)) (q (w 0x34ec51f88770132 0x2c01bc3ed094a 0x12e711800a8073 0x57a02ac16d09f1) (w 0x142c018814103f2 0x16640468271113a 0xe43f3406d920e 0x22d408488c703de))) (q (q (w 0x6bc16382ab00da 0x18f47404039903e 0x269a036c5990016 0xfb423f80990096) (w 0x1b472e804b8016 0x42446383ed08fe 0x168c11d406d8016 0x11fc01b40738b1e)) (q (w 0x2c47287e7024a 0x2dd417240378552 0xe1a040c2c7035e 0x2c01b82130d86) (w 0x23940a38038806f 0xe611b82150d86 0xe41548731118d 0x51c0404037806e)))) (q (q (q (w 0x9a42bb40398c96 0x1cc10a80388117 0x8dc0938441021a 0x21d404587e48073) (w 0x3c02045c8e30f82 0x22f4434835f04d2 0x142401b40b98c06 0xc404586af0062)) (q (w 0x2af43c5408b8d5e 0x22f425287d881f7 0x19140458188828b 0x49c03984410102) (w 0x84c10a800b046e 0x51c01c8037021a 0xf5451b4037846e 0xaf425e80c9114e))) (q (q (w 0x201c03a81e110d2 0xe600584230582 0x20611c84fd1089 0x14f41898055035d) (w 0x34645718147050a 0x110427e83d511e2 0x324251812706a6 0x22e08488b480ab)) (q (w 0x23943f3887700aa 0x85422080811b0e 0xdc0298039012a 0x2c092862f046e) (w 0x361c46240558312 0x14c01c8055120e 0x2c0c481250c5e 0xe601b8441046e))))))) (q (q (q (q (q (q (w 0x1f042f584870255 0x293202ac90b11c6 0x246443b40818882 0x2cfc3ef40958fce) (w 0x25604a803510de 0x121c58580810f85 0x2543be899715fa 0x20600584a309fa)) (q (w 0xd445684570e65 0x4ae22b85b8812b 0x4ac3d984870559 0x2560058441012a) (w 0x2541c3808b118d 0x1cca040c00b0102 0x239401a88dd07ca 0x6aa040c4410102))) (q (q (w 0x14c47487eb1b46 0x2c02a808110f6 0x20601c8037046e 0x20404ac5990c79) (w 0x1abc28480308103 0xe4040809500aa 0x9a42564039806e 0x1f7443688e50103)) (q (w 0x31bc1f1857c8257 0x3a2c55c837309aa 0x16a42ca8c19083a 0x231a0a5c5eb0c06) (w 0x227c0a580b98172 0x108c35780310256 0x8545d482130016 0xdc0298039024e)))) (q (q (q (w 0x14520a5c0e7046e 0x21dc3f387c3090e 0x1245ad416d8bd6 0x1262f58cd90562) (w 0x121c3d680810f45 0xe540d783350092 0x227c0b6808d028e 0x116409f80310256)) (q (w 0x108c029814b01de 0x85c109800b006e 0x8dc09382151752 0x9f40d740498072) (w 0x1abc0a3882101be 0x10143f1845901de 0x110400584230092 0xdc11b812706a6))) (q (q (w 0x12610982150072 0x2360c4865116b9 0x43401c80730092 0x190409c80648093) (w 0xac22082131676 0x2d9c41040df846e 0xd4c22086af00ca 0x19611b80490056)) (q (w 0x194472816d121d 0x3b407280df006e 0xe4039808d0092 0x227c1af8cd88093) (w 0x1d9402440658bd6 0x22f2024c0390882 0x4ac5aa8031027e 0x2c47487dd10da))))) (q (q (q (q (w 0xeb404f8a7881bf 0x6f40ef872d04ea 0x34e46e68c43153a 0x11fc1f687751802) (w 0x1a8c051865c81cb 0x77c13a86b5007a 0x331403d8511037a 0x300469c8c43153a)) (q (w 0x11fc1f687751092 0x159c072800a821b 0x1f64040886881cb 0xc40728109118e) (w 0x365406f889f0d5e 0x108c01b80390092 0x32467240818016 0x21ec02987eb1b46))) (q (q (w 0x108c06f889f0102 0x1246ca800b046e 0x23404a80370072 0x207a01bc03900e6) (w 0x5c0068013072a 0x33fc0af83948073 0x16640a086230bfa 0xf841c3800b0846)) (q (w 0x116401b82dd0072 0xe6202800b0846 0x2ea42a98b071c01 0x129474a40498662) (w 0x21dc585800b0fce 0x15e40c488e5116a 0xf82039c405006e 0x1cc363874f0092)))) (q (q (q (w 0xdc15082a70072 0xe6469d40398c4a 0x12645588670fae 0xe2039c3ed1ca5) (w 0x134c6e040398d86 0x2c28483868103 0xcf409081bf0062 0xf142c0408d8102)) (q (w 0x3404490872d098a 0x154c68e84990fce 0x2c2c1f082c71752 0x2c472881f10ee) (w 0x15e40c482a1054e 0x2060468081080a 0x112c71d8b0b1525 0x1eac29083c50bf6))) (q (q (w 0x34742bd85810976 0x62414683e10aa6 0x1ec400584230af2 0x285a04ac2a70d8e) (w 0x2ea404a40e58e52 0xe4046808101ca 0x189401b82a1080a 0x42405c80308073)) (q (w 0x12646b283e30f56 0x154c68e8b070b02 0x62415383e1058e 0x1b0c01c80370af2) (w 0xdc15080e51752 0x1d4c40240818c4a 0x2560648cca811b 0x21a40a287d91616)))))) (q (q (q (q (q (w 0x624146800b117a 0x42419840b98af2 0x20405c813f1aee 0x32ea01cc0370072) (w 0x1e4c58585eb0946 0x2a0c3f340819196 0xf642848877121e 0x2e62bc8189090e)) (q (w 0x1e843c582690fa5 0xa3424380b90f3a 0x1f0a05cc5790312 0x35dc01880b91d8e) (w 0xa340058081027e 0x2062b385790312 0x35dc018850911c9 0x20604088bd027e))) (q (q (w 0x1ee42458ae70fb9 0xa3400588e910da 0x15e40c480390102 0x2ac70140b9806e) (w 0x17ac251860b1972 0x379466240ab88fe 0xdf401286a30942 0x2b242f784eb0a4a)) (q (w 0x1cbc5388a93130e 0x21ec3d08abd07b2 0x2e423f80ab1206 0x2c04b808107da) (w 0xe42bc8189051a 0x159c04283e1039e 0x34ec3f54081806e 0x45c25640ab90f6)))) (q (q (q (w 0x2c2c3d187ad027e 0x6241468c43090e 0x25205cc00b0af2 0x21ec3e387eb090e) (w 0x2c211889f0172 0x37c2bc8189051a 0xdc01c85790312 0x1f0c48e890e812b)) (q (w 0x2543f388e510ee 0x15e40c4828d0016 0x21a204ac039006e 0x227c0868065166e) (w 0x25d43f540658846 0x19443d88cb0f42 0x196211889f1616 0x237428287030061))) (q (q (w 0x19546ca8d7700ca 0x20402a8095006a 0x62400580970072 0xdc17080370af2) (w 0x2c2c22a83a48073 0x61c71d405588e6 0x1b4439d4081901a 0x23941c086a901a2)) (q (w 0xf847058b350102 0x84c01b82a7101a 0x1c5c3f340818072 0x6240408b0b0072) (w 0xe41f480370af2 0x25614180388103 0xc4284850d01c1 0xe40408095812a))))) (q (q (q (q (w 0x25604a80388103 0x2f43f384a50855 0x84c00589bf0b7a 0x121c02a87c28173) (w 0x17ac38f890e80ab 0xe401b85790312 0x14c6bf87e681bf 0x1dc449089970172)) (q (w 0xa3406f860b0ed2 0xe43c784e5080a 0x624040809500aa 0x2c18b80370af2) (w 0xdc6fe808080ab 0x25404580808173 0x15447840df8172 0x1d4c1f08b350172))) (q (q (w 0xe410980370102 0x2e447280df012a 0x21244874037812a 0xe344e285bd0312) (w 0x108c070877711ca 0x2dc05980990016 0x1f9a01cc655006e 0x1c3449080559a02)) (q (w 0x264472887706fa 0xcf401c8655006e 0x7c401885030016 0x6242bb87d88103) (w 0x21a404ac2690e42 0x2044e2867d117a 0x7c432a81210072 0xdc05b800b0062)))) (q (q (q (w 0x20608987ab067a 0x2044de85011389 0x2042c540b9806e 0x37e05c8037016e) (w 0xd7c2f585150fb1 0x13f44e880df0312 0x21a445e8081137a 0xdc05b80b905be)) (q (w 0x37c72388ca81bf 0xdc05b80b909a6 0x37e27e88aa8173 0x19447481250ad6) (w 0x3ac3cd8a2900e6 0xdc05b8099012e 0x2e404181250102 0x1c4a032c4d30016))) (q (q (w 0x244a039c1251616 0xb14386892111a6 0x2dc04c80730f72 0xc5c05c83ed006e) (w 0x43600580650caa 0x134c01b8e4711d1 0x3ac514889e8227 0x134c01b800b0846)) (q (w 0xdf438689211226 0xdc04c810d0226 0x195400580b907da 0x30c4487406580ca) (w 0x44e02b834e821b 0x22d43858d4b1042 0x138c01b80ad0166 0x3f2040c0650102)))))))) (q (q (q (q (q (q (w 0x141428080310326 0xdf44c3872f00ca 0x49405b8b0b0102 0x2c01b80990172) (w 0x2e428088e48173 0x352a032c0650102 0xa401881130ed6 0x2dc059833d0a1a)) (q (w 0xc8a014c037015a 0x142401880570b5a 0x2043d58d4a8103 0x13b409085090062) (w 0xdc05680b3010a 0x2c2c72a40818052 0xdc05b88dd10de 0xe41f6812500ca))) (q (q (w 0x25b205cc00b0ace 0x212443d40fd82ce 0x1d642eb82690d4e 0xc4092837d130e) (w 0x2c6c1348d148227 0xc408987b910da 0xdc04c832b01fa 0x159c01c83ed024a)) (q (w 0xa404080b90016 0x15e02b80308173 0xdc05b80b90091 0x2042b3803907da) (w 0x1f52024c00b0052 0x1cec39a8b0b1a76 0x2042b380390092 0x2b405b80b30052)))) (q (q (q (w 0x2c09283ed006e 0x15bc632806c8093 0x4943e1848b0096 0xdf450887710092) (w 0x12e01b80990016 0xfb402580391d01 0x49402487c30916 0x124472800b067a)) (q (w 0x12e3b583308073 0x1b603984a316a1 0x243c117805510ed 0x1cbc02588e500da) (w 0xb1438689871242 0x23c42458039116a 0x264024881f0f86 0x19401b80b70166))) (q (q (w 0x69a01cc00b024a 0x142411c40498426 0xdc01c80b700ca 0x12c3d580308097) (w 0x26f2025c039011a 0x19411c804b0a0e 0x12e01b80b70072 0x19411c80291379)) (q (w 0xa601c8037016e 0x3f401880951179 0x21a402589d10052 0xbbc11c88bf0092) (w 0x2dc00580390cfa 0x1f7a014c065006e 0x261c397848b1afe 0x62445f8099058a))))) (q (q (q (q (w 0x175421180b7104a 0x237400580370f76 0x2e014803500ca 0x396c62380eb0869) (w 0x19401480350016 0x3af43e0400b806e 0x1eec3d987ad09fa 0xab43e34029806a)) (q (w 0xa419e86550f76 0x29a401a87b908fe 0x1ba417f82468053 0x1de41e88b23130e) (w 0x297458c847b063e 0x17ac23f83ed09fa 0xde2b580a70946 0x2c5348ba311d1))) (q (q (w 0x3af448540398052 0x28443b88d5910f6 0x2c0148a8f14d2 0x22e2024c03907da) (w 0x21ec0248d3509fa 0x28443b88d5911ea 0xd40148039151e 0xa653483ed0016)) (q (w 0xdc12183ed0155 0xa4534800b012e 0x214447a403788fe 0x2c04b803711d6) (w 0x2cf201bca69006a 0x2c3f580c91d2e 0x195401a807d11ea 0xa4534847f006e)))) (q (q (q (w 0xdc53488e8806f 0xdc4a580288073 0xb62014c0390016 0x17540148037940a) (w 0x1a14088810a8053 0x126255883a8073 0xd7c61f80a508c5 0x1014312853f0f8a)) (q (w 0x239c01a88f30016 0x175409282d91b0a 0x25c42f3404b8052 0x49416c844f0096) (w 0x2422025c0290baa 0x36140258055993e 0xa409282d9089e 0x42445b40298baa))) (q (q (w 0x194c48484fd0097 0x28143bf803511e6 0x196502877f1df2 0x19445b84fd00a9) (w 0xd43bf88f308aa 0x1966bd8055940a 0x1b627e8b01114d 0x1542ea82390c9e)) (q (w 0x162a039c02900ca 0x1cc32a88c5067a 0x156014805500ca 0x22f43da84a31965) (w 0x2c0e58c9f1726 0x175401488c500aa 0x194036823880cb 0x1ce01485d500db)))))) (q (q (q (w 0x13f445389610121 0xa411c807314a6 0x1f62032c0650baa 0x15452988bd14c2) (w 0xc40aa800b1dea 0x21a42ea823900ca 0x1b2032c02905be 0x1962ea80650052)) (q (w 0x35643d9406d8212 0x371c3bc8073924e 0x1b429f800b09fa 0x37c2ea803700aa) (w 0x35643d1403780da 0x1f6084886680db 0xe6a040ccaf00c9 0x2c6ac8769128e))) (q (w 0xd4040886f00aa 0xdc01a87bb006e 0xde01a803711ba 0x20ea040cb8700c9) (w 0x12ac00587c1036e 0x195419e80810fca 0x2ac055006e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,3457015723696180486357195690514553264350076932),(2,130857387352239),(3,17614015394803177156301048845757890564),(5,52),(7,119860593524869),(8,732877429989491827101696851973),(10,119860593524871),(12,119860593524883),(13,80273342496796),(20,2039893),(22,1531277205459083332),(23,9372085500763611988040),(24,1376296),(25,15503646772),(26,2040039),(27,16711147633),(28,583976051087297322060884628677224676171796),(31,846844682090599971607034609671),(32,2535563669436711720926666868187157),(34,140202094755926),(36,38388006895676051561898013),(37,138552760303688),(41,139649050722388),(42,16711147617),(43,9195020328),(50,2040020),(54,14020097521897922011166),(55,1153061708313092311),(56,389300641935232441916208542080267184160785),(57,126037895964480453946703925),(58,139102516093015),(60,74957828417530803249389599),(62,117110202761270),(64,2040049),(65,16979255381),(66,1966243),(67,1491011),(68,69823546729544850930417811),(69,136353737015368),(71,132506655056079),(73,9445872513900345131181),(75,67),(77,309521583406448604964677025821),(79,124826276911211769093611602),(84,126035128934836854311002157),(88,1585320401322975249),(91,14295408692),(93,9408924967162288111778),(102,25692293347692855668432917),(103,4464494902046164852741),(112,824225259779063860),(114,1335422),(120,11073388584),(123,2804229396311381688324),(124,9445881516150320914622),(125,12987327545152623050806),(127,1080973873946501174),(128,10939777126),(129,1148550411634475177),(130,103372529090547124091396151),(132,1745097),(134,1144050660230627454),(140,109959283794016),(142,37783433413500032092930077),(143,26643054691),(144,16107044936),(145,1135007165749575733),(146,8322211925),(150,314470925933343350887830331423),(152,1040449725517078711),(154,1315075283132653572),(155,1315079681447600132),(162,116554608599124),(164,93693817303195486557298695),(166,774711505958502453),(169,77078282364968426138050656),(171,285881050824717964453684224518445599604777285776326712),(172,1148538315999994006),(173,421971238626495625348940635779010127872006),(180,309514329740872988338164064278),(182,9150404785519496986721),(184,819750800968704134),(185,1035927981531660455),(186,1035923583082487942),(187,1035927981531652230),(196,16912449588),(203,76171181955672715442585733),(205,140204712648866),(206,1806001728584532012),(208,12987408617642497114184),(209,139102583947292),(210,118211795378312),(212,5030646713192453766629566257479752),(214,1040455773166428295),(215,102266259734690),(217,1711436584051941421),(218,1040449725718405255),(221,4686036011199792324653),(224,5192928284428498146678623201370274),(225,1148557009576452269),(228,74357461319994025059098759),(232,21104030033900130356516219719782948917),(234,2271892346101135253292025345753104),(240,1139542655241158743),(241,1153054011597119655),(242,1040455772226904199),(243,127005875380399),(250,1117019159478738985),(251,11363757331797856657444),(254,846825948168123464490605592598),(259,115465033918169381509677135),(263,140204712763444),(265,12282388532),(270,4259615216634763967248433322393708887756169260),(271,76170222796995589455650866),(272,5152355999191882020962584607760420),(279,1148550411634270370),(280,1139542663026655438),(282,1148557009375518910),(287,140202162675895),(288,7895778489426351145013),(290,9076694405056833142919),(292,1153060606586691772),(293,9150584977883774517320),(294,6287809439160762819127105703559172),(296,38388007003771790615314463),(298,1085494518219399334),(299,124826276897675129070723119),(300,104465886920854),(301,963839045975851093),(304,1720444885033271358),(305,562996686424023069),(310,1139537163924217958),(311,571993587560353594931449725014),(315,633899657944387576351117729954),(319,132502493905031),(320,1062973771504853198),(323,9408965512754818957487),(324,9076798002144061571207),(329,126035128817723472588546068),(335,37480611392548597035008028),(337,5192923331761572853469155495108770),(338,76170148955968402507604018),(341,1148550408882847919),(343,138551150108725),(346,5192905997880718358037614736834726),(347,12987471651544270291017),(352,139102583201888),(354,1531271707766267924),(365,49872802159499779833765908),(371,80273342496835),(372,32039854985043498058162180),(373,37783396461465091195731988),(376,887298196832829572),(377,896305396087570564),(378,65289927088805083517845558),(379,124804368744580),(383,1459208065542299652),(390,1117024662405972009),(391,12987016787981435641873),(392,1148550411030552748),(394,124825059254940277282226198),(397,569517707961699957207395778693),(398,4612172460518827008029),(400,12027736546106405347334),(402,1085494517682479270),(409,1117010915222388856),(411,963883583378350214),(412,1035941177416278150),(413,1035945575865442438),(415,126457259958368),(418,39189333986519381820540962034229960721844146724917),(419,100616321007668),(420,4990057137300169658210826394566793),(421,34714589280603734820910517639747030789938330664976),(422,74357461319994024589295751),(424,126458132758649),(426,9298113876332685008950),(433,309521583959868959168806846520),(435,633902378359595188228338614447),(437,923326993851793540),(439,1135033558257049641),(440,932334193106534532),(442,14462814841979846115358),(443,986377388634980484),(444,1720444883153936415),(445,119860593524899),(446,1531277205459083284),(447,954863183070994486),(449,114860939934234693262360653),(454,1139547059529613432),(455,631423173033954123608812257442),(460,954873078675644488),(463,130857387614409),(465,77078097834465200302645448),(467,1153054009516957869),(468,76774685319492786333327410),(471,15237582624165011775561),(472,1144053407936053374),(479,115159334475379869035012151),(483,1585320400450560031),(485,9408924972107875860648),(494,37783396461462342416760888),(495,12617996332615961337863),(506,1540282755446136851),(507,14757823148216879308818),(509,139102583947280),(515,519972560624336073418192845337930704044076),(517,76775866424604137023193254),(520,1148550411634475184),(521,76776087835077566113988807),(522,114855774854902903110008885),(527,77078356138419077612617814),(528,77380587570808037050065044),(535,8892371094902989766861),(536,73752592523266991143714902),(540,14020088513048594522141),(541,999917878962077846),(547,17613609726801645236845384620470099972),(549,9445881521099197178046),(552,131956026753228),(558,14832795855),(559,76473561187227784183447752),(561,38387453493361539474432020),(562,9002984003701568602245),(564,76775866316508948531298454),(567,7821991492239919349815),(568,38387564173825980926386238),(570,1139543210366304418),(574,558512881428783188),(580,15385147574503101579341),(585,8523368657784918950023),(586,96768030212136),(589,119687567288493311217205314),(591,139104395952301),(598,572004985190408223),(615,1035944470648856660),(620,16980549684),(621,15839297700),(626,16443416628),(628,1144046260170244217),(630,131951194325124),(631,572009935073353783),(633,1148550411634450594),(635,1153061707843035311),(647,139104395952316),(652,1117024657037123657),(654,959380530956247174),(655,14094442976435948740702),(665,1139542661952872654),(674,14093884496543895789647),(675,4464548966684317646877),(676,13503521126143398363182),(679,5172638444463420748088352387022996),(680,1148557009375387855),(683,1148544913740849359),(687,9372026984761090752713),(688,633902378470275652120437309614),(689,1004369243867414584),(690,633902075796053849198336278702),(692,11437841579752894668822),(696,860288146155643045),(698,1384611),(715,1130522268155822230),(716,2007092),(718,4649875535183940688171050070668623021823328276),(749,1139514621251829812),(750,1157561459850313848),(751,9408663730892552978484),(752,15838257189),(760,12987079838376689066064),(761,1720444882952609823),(767,117111478468741),(775,5172618633494152180603390147264674),(783,77078171648469690242531448),(787,64986477986650878703484980),(790,63477573991950504935607605853692813374),(793,65289410579971019784634500),(794,11437526291494960676886),(796,1148557009375043636),(797,1153061708313116862),(811,1751936540138848260),(815,2535600815799467865425403315675189),(816,1751958533056086060),(817,1823994134176776196),(818,1720444882952609847),(822,37782326446705681499455508),(823,3547445),(825,3547409),(826,1769972931565568044),(827,3099179117818564100100),(828,3252501),(829,127008023060627),(832,8892303533760948240520),(833,1148522920622260386),(834,3514653),(835,3547421),(836,3383583),(837,3547423),(838,1108016365720461478),(839,3219749),(840,3252517),(842,3350821),(843,262474118076930293647676858374),(844,3252519),(845,252559716987521837668862312452),(846,3547433),(847,519972560441801814625563555334750055358508),(848,14942340130748496445506),(849,1783483730447679532),(850,14647120165776485146642),(851,140203907670214),(853,8892303538159263228040),(863,1080917242319282206),(866,116558232870965),(867,17114325164),(868,129661795582611912733114394),(869,32038784983802034472189980),(871,52782397054999),(873,3187007),(878,1711436585126035507),(879,3252549),(881,3219781),(882,3252551),(885,1139543211373142185),(886,3285319),(888,134155586904269),(889,1076479072627450006),(890,1153060609606951132),(892,3318097),(893,2271904730338006202848682145497134),(895,1878068121400131634),(896,3318111),(898,945896811412547764048678862926),(899,80273342496875),(901,900800198816596040),(903,1080981566433968201),(906,2072739),(910,118209782268051),(913,954843394345042004),(914,1134987379439861884),(915,1143994578694602878),(917,963850593599782998),(922,819735405523927094),(924,1035908187637710950),(925,80273342496864),(931,3006791),(932,9408956492909435781240),(934,80273342496784),(936,1040435979809554582),(942,9076770979996407218326),(947,1117012568181407864),(955,1116993323036344440),(959,138552828133500),(964,1040450275608510599),(966,1139537163857756281),(972,1035937872303890513),(983,17114259603),(984,9445881516149314232496),(991,7708083209994908470912730255515686),(999,4259907860301326860611455543664247617861812296),(1002,80273342496798),(1008,4612122914325856165917),(1014,93090424327065744735379485),(1016,633901773564598946089993109666),(1017,77380661402831324217827543),(1018,1153060609002791125),(1020,69520835587228885514117270),(1021,1720444885033271343),(1022,38388007003766291043885087),(1023,140204712779959),(1025,633902378470284644474674446456),(1029,1585320400853270557),(1031,14021056788617746849869),(1033,140200014921878),(1034,139104395600034),(1035,93696437038111870624899103),(1037,100615448461398),(1038,139102583947294),(1042,9335088446873300566118),(1043,72544072545535535267520708),(1044,12544348973407935283220),(1046,77077544396112542662516937),(1047,9150589484786903531640),(1053,38388006895683749955411997),(1054,1022608292601703232821229182998),(1059,901323111426985699059974897684),(1061,9408663734191759048854),(1064,314474552821496187610827604021),(1065,4132561604457372418052),(1066,1080932637562642525),(1067,9002984002601856082053),(1069,1080964527896445060),(1073,11437445230550093045801),(1081,139103389122724),(1086,11437373169657520111635),(1088,69823657410009289765077124),(1089,9445881516151260635312),(1091,68623971425745345577507974570825662468),(1093,65289410674555409059086468),(1095,1148555360108077278),(1096,9445881521099398504638),(1097,138544975421456),(1098,413521845775871021164353986589),(1102,1116972980930379896),(1105,1585389670891167773),(1106,1148550411634155682),(1112,140203907670182),(1121,9445881518900173529254),(1142,1153060607593390281),(1152,1153054009516957872),(1162,69825431330871),(1163,1080990366620917814),(1165,1540282755446382614),(1167,1720444882952806462),(1168,3383639),(1169,3383607),(1170,14093884498192760234015),(1171,3416445),(1175,130857387319462),(1176,1153061708313116883),(1177,1130525566757953671),(1180,1540282755446104086),(1181,11437526295343385714710),(1182,93694961032856553415680031),(1183,9445881522748330311893),(1185,9408839395470833500310),(1187,3383679),(1188,38388006895683748747452445),(1190,11363464596172743024660),(1191,1116961435118477405),(1197,1153060609405583580),(1204,1148557009576755388),(1205,14094852773211485429791),(1207,227799103071384261606796066828),(1212,4685968444013859700798),(1214,3121461),(1216,141295700902008),(1217,131949516103708),(1219,3416405),(1222,139104396001476),(1224,11363739315200122454036),(1226,9408924972110023606472),(1227,3514721),(1228,9076622338665963864214),(1230,386578382959305066761281567924922548912145),(1231,76171329628733088586154117),(1232,3449173),(1233,1148550411634532553),(1234,7933005284632488460420),(1236,29319919527918515213860884),(1238,9445881522748867313852),(1240,131954818097180),(1241,1040435979809603750),(1242,9408979022454189777058),(1251,1153060609002799292),(1252,1153060608666992819),(1253,139104663568468),(1254,140204713058524),(1255,896314743211597958),(1259,9335151512112028041378),(1263,116011228913830),(1264,4464503925739234983958),(1266,139104395944149),(1269,544965795038658580),(1271,1148522370866495638),(1276,972890232944377992),(1278,126035128795207673676472356),(1280,1071983717189468310),(1282,2040023),(1283,1107986124788383891),(1284,8523364151436378710183),(1286,421967748977118176718304515290640926556164),(1287,3579082728199984545812),(1288,3514709),(1290,93091900341310668878880788),(1291,1884323),(1296,1720444883154198590),(1297,116010759012502),(1298,1153060609002946736),(1299,1819512527466643500),(1300,140204444647640),(1301,11437553313092724973609),(1302,1144045712428294318),(1303,572009935073116215),(1309,85838345315539249942134796),(1312,14295834787),(1315,3166850113202627131669033295454382120826470417),(1323,9076883578784056991945),(1329,14020088513050473570349),(1330,15385147554160190070813),(1331,9298258023415256023236),(1334,1878069770264928316),(1337,11363464596172743024676),(1340,33854018585804027250196524),(1341,140750106255527),(1342,131949516292169),(1343,11437260579666835972134),(1347,3514711),(1349,208924121587804),(1350,1711437685778645084),(1351,12544222866021097578525),(1361,2150098843603716459575852614696964),(1369,1135033563357347961),(1370,3547447),(1374,1585329197751697425),(1377,8523296573793340145704),(1379,1711436584052219964),(1380,15385147560759206117436),(1383,124259109470341),(1384,113945944395045975534002214),(1387,8855337941832351522872),(1391,93695551301644764466978838),(1392,9002984002601855647837),(1393,3579091736498750930966),(1400,75566940623001156706558099),(1401,226505905651792),(1406,106390158108042179981795401),(1409,140200014823574),(1410,1035927977974112310),(1411,1153054011731583152),(1412,38085074311364760144543774),(1416,314474552673922235021151223861),(1420,14093884496544566927454),(1423,127008023060646),(1424,1040453574143418566),(1426,972895730301067411),(1427,1035937877672796214),(1430,74356280534697629862477956),(1433,119311306784854),(1440,14429905059),(1444,139100905914530),(1446,1040435979809603759),(1449,1148550411634393254),(1451,140200014921894),(1453,126457259958313),(1456,1035945576267300947),(1457,819750800968704151),(1467,1135039062928752761),(1475,16712081621),(1476,131956831363102),(1480,141299526451350),(1484,9408947495606255190178),(1487,138553297944785),(1491,1116992766971650089),(1492,132503634845858),(1493,9445881521099733975103),(1494,131954818097193),(1495,1135007169977704471),(1497,14093884498192089202719),(1499,1153054009718317225),(1500,940937193163787259717503000632),(1504,1148550411634221218),(1505,1585336894333083677),(1506,14093884489946423025695),(1511,77380661434362020106969276),(1512,139652943814862),(1515,93694961005834405560000519),(1517,1148557009710989502),(1519,208924121587772),(1521,126457259958300),(1523,1711436584052031547),(1525,110512731136164),(1527,9408979020803647135934),(1528,12617996332616565121031),(1534,1135039055815188553),(1535,1157525168114761782),(1537,141295700902000),(1538,1148550411634589886),(1539,9372031483962671571127),(1540,1135039060915486841),(1542,12987079838376689000521),(1543,108312969494662),(1546,633901773896676362166604251298),(1552,4464526443738177241144),(1557,1153024870982221999),(1558,7969961829224622252167),(1560,1144040762612105337),(1564,1585381974309847132),(1565,9150670547930928717944),(1573,88558502237201202464522306),(1574,9408979023553701060770),(1575,109959283875936),(1576,945896811412502722554310058062),(1581,9445877012551230136485),(1584,93091900048575593386975273),(1585,972891882211819653),(1587,119860593524832),(1592,1720444885033402462),(1594,1148557009375371469),(1596,127006882062502),(1598,631425893670518139329705582754),(1601,1148538315999994054),(1602,9408947495606859612358),(1606,1153058410315284695),(1608,6936816843473492813817582807203844),(1614,37783433413500033770684472),(1616,1585320401457192977),(1618,1153054009718317232),(1620,15975623494759893843988),(1625,4686035998008270037021),(1627,314470925933356883129806602257),(1641,4612122919273994035229),(1642,4686035998005518393373),(1645,42540427918933105754469548990692835390),(1649,1148557008704086178),(1653,999917878961954963),(1657,1148557009375518882),(1659,8486470664937690030214),(1661,4990042280206309504225034221305990),(1662,14093884491596093440062),(1664,12618009843415648755743),(1665,77380587606845629893542076),(1673,972895729294057607),(1677,9003002018649834406021),(1681,118211661512887),(1685,17047478477),(1686,999917878962151559),(1694,77380587633871624093409445),(1695,1148544913740783817),(1700,120960574890117),(1701,131956832010361),(1705,1139548161054703836),(1706,206716306645045),(1708,14020097521897922011165),(1709,14020088513049064284205),(1710,129757875970212),(1711,9076901588234025877654),(1712,126035128795205474451865645),(1715,12027736547755672788998),(1716,1108016365720846375),(1720,134702926586022),(1721,1711436585126027349),(1724,9076770979996205965462),(1726,9002984002601856114836),(1727,1585336894333091871),(1728,9372080965826292457557),(1729,1112515566226948150),(1732,9076770979996205637767),(1740,1153054011597381808),(1742,963883583378350217),(1744,193529012559952),(1751,115457101755155197662257183),(1758,1035941177416278183),(1762,2271904729128305565936462770585606),(1763,14093884498193632993367),(1764,124826276812127629019258942),(1765,118210252169382),(1770,77380144848943670346965168),(1775,15385147574503235821645),(1778,14647106643980540108804),(1797,105015642783906),(1807,819701865049923605),(1809,1116958684795887703),(1810,262463237855265752723526688774),(1811,1035883995092918293),(1816,126451958153257),(1817,1824030971037630470),(1819,8154433770812566175880),(1820,9076883578784056729766),(1822,140203907670151),(1823,1040432130780577942),(1824,1116958684795871317),(1825,1116958684124471319),(1830,8781551007874012880937),(1831,9408979025751449460898),(1838,1116958685869645905),(1841,132504910110884),(1842,122610379292876),(1845,69521204585161854402232454),(1846,933476609773169363827777011767),(1848,1035927981732978822),(1849,38085074311364760010285086),(1851,9150125545847375175733),(1852,279805582297442758076450619465),(1853,1076477972109123721),(1854,124807321936022),(1855,74958086852117661686865951),(1857,1148557007630491810),(1860,60450977016729465528950815),(1863,609133602681357510002217107588),(1865,34155954870293305093595158),(1867,1143983580289343509),(1868,21103786620225480697445307646606786604),(1871,9445881522749001294014),(1875,1139528367697477686),(1876,77078356138431724748464290),(1882,954863736451006548),(1884,9408979022453518598306),(1885,139104396001444),(1888,135252212474006),(1889,127007888842916),(1892,9335169515514951745656),(1893,139104396042404),(1894,127007083225174),(1903,14905446626656480772125),(1904,1022608294668062850242652594198),(1905,1022608294668062863439006777431),(1906,127005875363990),(1907,119861063303365),(1911,140204713058492),(1912,77380144857966263838302384),(1913,17614339905927684190041041413173665798),(1914,92362802389045),(1916,140754200207561),(1917,1531274456545533971),(1918,42540468476322859470383818767812706438),(1919,767586900635487151066496557109),(1920,544988887534764088),(1921,1585320400316342301),(1924,34155954870289455863029782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc02a808111c5 0xdc5c3890a806f 0x1942d884551452 0xa64243860c80ab) (w 0x2fac1718ef88103 0x13fc02a408d9172 0x28a401a803711ea 0xc403285b108aa)) (q (w 0x23d427e80548123 0x11545148035006e 0x14c04680650b62 0x16c422a8a29006e) (w 0xa6048802900ca 0x243c43d8c2d1861 0x2c9c43b40378052 0x1d745818055934a))) (q (q (w 0x35c01485cb1b12 0x15fa032ca1705ea 0xb5c5168d4b0a5a 0x2e4412c8e0b0592) (w 0x2432046ca17164e 0x96441d82c9182a 0x1e7447283d71722 0x2343e181a910ee)) (q (w 0x12fc5e883e308d6 0x35e424c8d2b134a 0x2c1448d890eba 0x19401b84230052) (w 0x69450b82f501ae 0x21dc0848b26806f 0xde01480370ba6 0x19639a8b4105e9)))) (q (q (q (w 0x16543ae8b2d00a9 0x35c3c480370b1a 0x69401480650026 0x1566508780806f) (w 0xe2032c64b176d 0x253435686b31246 0x1940188ef502aa 0x105c41784fd120e)) (q (w 0x243c0ac87491dce 0x2c14c84871076 0x1f0c2dd80ef0132 0xdc3c488f10fce) (w 0x1e7447288b507ae 0xeec24c80d70052 0x22d44f285188073 0xe5c49f40658052))) (q (q (w 0x19425f80150c8a 0xe44868ec9082e 0x1e2447885bb0776 0x19425f40398052) (w 0x243402883c300cb 0x1d742e5890f1076 0x239445a83d70f86 0x35c00584990f3a)) (q (w 0x14a428c40518052 0x1462046c8b51aa6 0x185c53d81730dd6 0x243447882430c26) (w 0x22d41eb890f1076 0xa8a048c0290016 0x32dc48340958ca2 0x2342398091012a))))) (q (q (q (q (w 0x24340288065076e 0x172c48782bd1076 0x126401c875d0b2e 0x16ec00980370016) (w 0x1f9c3c488f10f86 0x1e7447288b507ae 0xc201cc0d70052 0x3b240464051831e)) (q (w 0xaf42558949121a 0x250c4998d2d121e 0x23c43f388e50072 0xdc014800b0f86) (w 0xe62dd80d70f12 0x1e241a8827f1a95 0x25f450a40658072 0x2acc6188be31ab2))) (q (q (w 0x1946c485cb0f1a 0x2643c480370016 0x19601c80d701de 0xe40328789067d) (w 0x123c24680148073 0xe6084803880cb 0xe41378a170c65 0x2362268423034a)) (q (w 0x1134211867b04dd 0x2f041da85808123 0x192c353854b132a 0x155c2cf888e812b) (w 0xe4c63380ab8972 0x20345e088830206 0x2b62a5864b00de 0x167c2218b6309f1)))) (q (q (q (w 0x223c49882cd0596 0x152c25c832d180a 0x319a059c64b0b92 0x1bc05680b309e6) (w 0x2b6406854b0c96 0xb3416588a50795 0x34fc0a940b3901a 0x163c056880d012a)) (q (w 0x172405986370b3e 0xc52059c64b0a96 0x17e45d440b98192 0x177a06fc5830c36) (w 0x80c0e640eb81b2 0xaf44a487c281fb 0x40e00584ab0052 0x3d448f82e90819))) (q (q (w 0x28ec08582bf00ce 0x1a1c4a389a1148e 0x1da43b783d3079a 0x356414c883b0ee6) (w 0x40c03c879d0f86 0xa447d809708fe 0x40e00580990956 0x19da049c5310125)) (q (w 0x141c47841118046 0x17d45e7411389fa 0x21ac03a8ea6822f 0xd601a8a168257) (w 0xd440f413985e2 0x4fe2ba8030806b 0xbc4520870b0a1a 0x1f3a01ac2f1006a)))))) (q (q (q (q (q (w 0x251c39787710706 0x1c344c38a111242 0xb41f684a308b6 0xc947318ecd06f6) (w 0x140c28688111002 0x227409f85eb0252 0x1c1c01a87230272 0x1c9439d82f105f2)) (q (w 0x13b417b8c0f1d76 0x13b201ac2f101ca 0x1c9401a82f7131a 0x4e6092847c81cb) (w 0x20920a0c3b7105d 0x1c5423a414784da 0x54e2e587f28297 0xe8a0aac369085d))) (q (q (w 0x12e4416415f8b96 0x61e229885682e7 0xa1a0c7c2cd0555 0x2c440924193859a) (w 0x6a66ef8124834f 0x393a0d5c5b508bd 0x3b044cc41b78bea 0x72e2268826837f)) (q (w 0x1bea0e6c3630249 0x214409241df8a26 0x70632181c083df 0x1a000c1330001) (w 0xbb434f4007812e 0x7fe0ff803083e3 0xc2100c2010061 0x7e4018413b8276)))) (q (q (q (w 0x80e102803083f3 0xc20fdc1fb0061 0x174018406380c6 0x16e02d803080bb) (w 0xc20aec15d0061 0x59c018416182c2 0x5960b2803082cf 0xc209ec13d0061)) (q (w 0x18401841438286 0x58e0b1803080c3 0xc20c6c18d0061 0x644018418b8316) (w 0x5c60bc81708063 0x5320bac17902e9 0x3c426e414d82f2 0x194c27641798b32))) (q (q (w 0x22742d785c5191a 0x135c0e3814c8323 0x80c01841c789ba 0x1c8c131801a840b) (w 0x1ce2104c0e50892 0xbcc35382158a02 0x3a3c25f821789da 0x5e4104837106ee)) (q (w 0xbdc01a8a05113a 0x1ce40e887348413 0x172c2e785d30e4e 0x1c1c26b85210412) (w 0xbdc01a817901ca 0x1c9a0e8ca05113a 0x16ec3918251042e 0x394502889d03a2))))) (q (q (q (q (w 0x59427a41d18faa 0x113438582150413 0x99c39a82f50ba6 0xbcc01a82f702f2) (w 0x9ac00542158322 0x8560c88215042f 0x319c747847f0ac5 0xddc1b580e5089a)) (q (w 0x163410a819106e2 0x1c2a119c5bb0e46 0x2c0e382330a1a 0x6460c8803505ee) (w 0x64410a81d10e75 0x856031835a83a3 0x7443858233889a 0x64617980350322))) (q (q (w 0x632074c0e90929 0x6a093c1270252 0xd641e2873b0fc2 0x1404385817900c6) (w 0xbcc17b803501ca 0x3212093c723024e 0x80c09341298b92 0x1ce427681090a06)) (q (w 0x13b417b82f30252 0x746165827682f3 0x8de2e6864b1185 0x1cec1eb831d0035) (w 0x1c2c26b85210e9a 0xbdc01a81090b76 0x7a40b8401b81ca 0x6e00d800a806b)))) (q (q (q (w 0x406393810102f1 0x1c2c08082510fa9 0x2c13585030a1a 0x1cec072801b0e46) (w 0x1e01d800681cb 0x1c9a01dc5d10411 0x49c39c86a703de 0xb9c0c8872b0406)) (q (w 0x2c00d87230e0e 0x13b4072813f05e6 0xa444e401b8e76 0x59412c401b8036) (w 0x4060a780b881cb 0x31e2093cc791565 0x2ddc28481650656 0x8120bcc9091812))) (q (q (w 0x31e4479850300b6 0x5bc1b7419182f2 0xca43bf41ef82c6 0x6460f781090322) (w 0x826100813d0315 0x6bc10c8e0b0489 0x13440238e390412 0x2acc093850d0ba2)) (q (w 0x5e40f78191116e 0x4f40c641799046 0x6a0c8c2031c7e 0x82601581ef8e3a) (w 0x6420f7c05d03dd 0x13c41de833701b2 0x49c28685d109a2 0x208c45b8c091566))))))) (q (q (q (q (q (q (w 0x140c0318204824f 0x4243bf8b1f11e6 0xe3c2094191824e 0x6c1b68af107fa) (w 0xc140a1813d14ce 0x13c43bf85bb1d86 0x174463c84d1163e 0x6444848b770a12)) (q (w 0x6a093c1271046 0x5e4093419182c6 0x8040fd81ae824f 0x50c184819682f3) (w 0x24229831a832f 0x8060b28b5683f7 0x382c19b804d0ea1 0x99c005403b8076))) (q (q (w 0x1473d8030809b 0x5ac5d68c7903ce 0xac42d3862c800b 0x3b8405e825904be) (w 0x251c49085d102ca 0x14268840a82d7 0x141c4338ac30ba2 0x99c21185670c4a)) (q (w 0xe0c455400584d6 0x1d844cb80970d42 0x1fec5138c710a82 0x12c43ab89470be6) (w 0x175c3ac892714c6 0x229c03a88b70bd6 0x79e457856715ae 0xfcc5f883210849)))) (q (q (q (w 0x1a8c2a086e503ce 0x298c2f98c710ff6 0x1d5c4938921128e 0x12c445785d70eb2) (w 0x229c03a88b70bd6 0x141c3eb856715ae 0x141c4564005800a 0x1d44534005800a)) (q (w 0x1627d800483cf 0x7dc11480230269 0x1a3c33a8291041a 0x13c40f68dca83ef) (w 0x7b60b284d10816 0xe2106c13b0315 0x37412c423980ae 0x35e43fc40dd82c6))) (q (q (w 0x8ee2e983f90eba 0x2b0c2688ee50815 0x159c5d68d4b0a0e 0x916057801a847b) (w 0xee40e48c630035 0x173c1cf84d10abe 0xb440ba41c9864e 0x19ec10d871d13de)) (q (w 0x17c03180590036 0x8ea02cc0d901de 0x8fc098423b81b2 0x3540b18b02847f) (w 0x9be67d875c848f 0x9c62688143159d 0xe213dcb9f06ad 0x9f61fc80091a26))))) (q (q (q (q (w 0xa24696806512b5 0xf04778406587f2 0x14a440a8065097e 0x241fc823880cb) (w 0x4c40b28a228473 0xc0c340413181b2 0x72633d81c884ff 0x9ba141c3bb1b79)) (q (w 0x11c3ae426f87f2 0x5940f740438086 0x9740f48174808f 0x36e10d80db0e3a) (w 0x7a624a8e7100a1 0x96412f85710061 0x9640ae81ae850b 0x86642586830432))) (q (q (w 0x22ac08484ef1179 0xa1e01488e50a02 0x28443b884390015 0xb0447385eb058a) (w 0xa2e211802911ca 0x26405280f1068d 0x22ac08488bd0516 0x140c143886d0a02)) (q (w 0x81204cc02911ca 0x2643dc40f182c6 0x1cec0a180508133 0x23740b280d501a2) (w 0x7fc01840d58132 0x59440680d51c7e 0x281a06ac09911ba 0x15c02e801b01a2)))) (q (q (q (w 0x23742e8816501aa 0x2ecc3ee40d58132 0x9ac2eb8757128e 0x96412f82b10426) (w 0x174421182c111ce 0x9ac019421391ba 0x3b8c10940338bae 0x84e46e80330eae)) (q (w 0x22f453c81090009 0x10ac48d8c61075a 0x24843b1866f1272 0x1fec638800b04d6) (w 0x1d5c4a384b10be6 0x26446e80d50066 0x239421182c111ce 0x38cc39d42878052))) (q (q (w 0x9740d8821b144e 0x2f406380c11c7e 0xac4109816f050e 0x12c45d987fb0be6) (w 0x174446f880d1112 0x3540198757128e 0xb04473809911ba 0x1f7401488e50846)) (q (w 0x21b40268a2e8067 0xce01488e50066 0x46204cc1650061 0x122c33640c18212) (w 0x313a063c299014a 0x35605988e30212 0x23a4059850911c5 0x38c401488e50066)))))) (q (q (q (q (q (w 0x832109c02911ca 0x183c00d81ff00ba 0x16542d385a90436 0x836100824702ca) (w 0x22f2143c67506e9 0x13d418980d513c2 0xcc47485c909a2 0x134367802911ca)) (q (w 0x18d2026c02911ca 0x2ad4026814f0d9e 0x23940058d550ec6 0xeac213404d8052) (w 0x156434640d58852 0x1724106820102ca 0x1344368509041b 0x239440680b311c6))) (q (q (w 0xce01988e90052 0x12543dc812f018d 0x238c0848203117a 0x239416088e709f6) (w 0x237400584230052 0x22ac10980630066 0x239401988dd0a02 0x59463c40338052)) (q (w 0x31e1428050809b 0x2332060c0c111b9 0x13444c642138066 0xa861da8dd48517) (w 0x340c73283391abd 0x58c0b28cf708ba 0x3f44e4839d04be 0xb94705849f0a62)))) (q (q (q (w 0x3f606c85d30406 0xd9a0b1c5cb1899 0x45c30c85db0722 0xa8e26c85f50a5e) (w 0x742153c1631ddd 0xb2c06e42a982c6 0x1bc12a82b48557 0x80c559854b02ce)) (q (w 0x1434202877f0b96 0x16c0784255916e 0x18dc2a5817480b7 0x36440985a30326) (w 0x3c62e582cb1b96 0x63a0bac1091565 0x39c10c418f855e 0x271c0a581aa81cf))) (q (q (w 0x10140c9c5290fe2 0x14c76542ad8406 0x26402b8046855f 0xab615682ae856b) (w 0x6c592828319d5 0x15c02e80ed03de 0x6fc62d80fc81db 0x174c06c815d1692)) (q (w 0x382c1698d3c81fb 0x372c0c585a30b2a 0xcf407680fd04be 0x80c01780d90ba6) (w 0x14a40f1856481db 0x80c61880630062 0x18c0c3808c81fb 0xab407e418b87f2))))) (q (q (q (q (w 0x64e40a819281fb 0x24fa0b0c1611c71 0x6dc29984b70462 0x6400d41ef9d06) (w 0x17ec007c00f002a 0x34009801a802b 0xa643f6400d802e 0x4f42968d5c8027)) (q (w 0x15c02e801a802f 0xa1409d81908033 0x64610d80188277 0x172c47382a910d9) (w 0xaa4433421b8c96 0x8c632585cb116e 0x140447982a910dd 0x4fc32585cb0462))) (q (q (w 0x1e6440542319a96 0xa9c45b42838f76 0x1d844cb82830a02 0x2c118833f1aaa) (w 0x125209fcd4b027e 0x3bf2118c2190276 0xaac06c8cd30932 0x21bc3dd82838596)) (q (w 0x1eca142c64b0016 0xa1428088670506 0x2f8a141c64b0016 0x2c141826704c6) (w 0x4fe19f813f1a96 0xa0e4538501117d 0x6424a413f827e 0x2c9c33687af025e)))) (q (q (q (w 0x2f8c052809b0532 0x494101803308fe 0x4fc6a58567008a 0x167209fc00b0506) (w 0x1d6410582671ac2 0x88c1be42839aaa 0x249c5638828850b 0x2352154c47f130e)) (q (w 0xaae041826d09f6 0x13e028804f03d1 0x18dc0fc81eb0061 0x19142fa819b0ac2) (w 0x13ec09041eb810a 0x23ca156c13f067a 0x7ac71387bb0526 0xa4e46e80630b96))) (q (q (w 0x26c157cd010f45 0xa4c0a388cf0efe 0x35543ac87571242 0xab446e886f04ce) (w 0x265c1874147827e 0xa4e3b087b70f2a 0x86409d81ff01d1 0x1ebc22680d900b2)) (q (w 0x1662e6808500c6 0x862074c147027e 0x125473580e303fe 0x38e0a18309032e) (w 0x18c3d782470e72 0x48427d82ab010a 0x3a40a3813f067a 0x133c09040e98016)))))))) (q (q (q (q (q (q (q (w 0x3a6074813f067a 0x1640f580e30035 0x21403187af048e 0x12dc5cc40598b9a) (w 0x1ec413f813d001e 0x12542e5864b0406 0x80c09f8063089a 0x136a042c00d01d2)) (q (w 0x4f429684950692 0x3c25b83ff0176 0x192c10187b11202 0x48c16d40bb8b96) (w 0xd5403184951c3e 0xabc10940e390da 0x114092826704c6 0x38c6aa87571242))) (q (q (w 0x21402281250106 0x3a4101813f0ace 0x1ebc06c8230828f 0x80c0cbc5cd00c6) (w 0x39c10a41eb801a 0x1ebc24a8c0f038a 0xcec101805b00c6 0x16c3d881eb01cf)) (q (w 0x342e681d1027e 0x51c07482030c96 0x1f640a28100828f 0x1d5c080c0630062) (w 0x4fc04288bb1aaa 0x21a413380e90406 0x65c0734085828e 0x2142e6805b03a2)))) (q (q (q (w 0x4fc10187b1001a 0x21600580e90c96 0x59406c8047018d 0x242073c4d1035a) (w 0xc9c03182330612 0x1142074cb1f02ce 0x1134641817313f2 0x273209fc32700c6)) (q (w 0x7044d641458356 0x152c2e486431d52 0x640bc8098828f 0x28044d980d1059e) (w 0x59e2a58165125e 0x3fc16581651b95 0x2af43c84179810a 0x1f020cbc8b30732))) (q (q (w 0x141c48481b71146 0x35543b08997001a 0x12dc24841c182f2 0x16d40db8eb9022e) (w 0x45e322800d19c6 0x1d844cb81c1032d 0x260a0cbc1791aaa 0x65c0bc826704c6)) (q (w 0x99c0cb8603054a 0x1ee20bcc1790416 0x29f4455419784c6 0x454780417982f2) (w 0x21409f8178822b 0x169c0e1860e82f3 0x80427b8d7113be 0x6de32282cb02ca))))) (q (q (q (q (w 0x6dc43582931aa9 0x4943bf88cd11aa 0x7060bc8085001a 0x48c154872f01f5) (w 0x84c43a847f1c3e 0x5e4042800d041a 0x87a07dc1c10c06 0x180c10982af0416)) (q (w 0x1d5c490826704c6 0x5e40e080fb1aaa 0x1bc055800e81f7 0x252055c54b0c96) (w 0x2ac3bf822f01c6 0x192c0068cf3160e 0x21407d82030a96 0x17a424c888e81c7))) (q (q (w 0x249c4cb86070986 0x38c6aa87590ec2 0x1484055877f08fe 0x15ec5838cf3078a) (w 0x192c2a580b30822 0x21400680fb0406 0xa8c037800e81c7 0x2aa07dc5510c86)) (q (w 0x80c325854b160e 0x38e071800a8157 0x2f6a091c1170109 0x1e4c36383d91b42) (w 0x141c453810103fe 0x1d844cb81231176 0x21a41338d550eae 0x2142e4800d036e)))) (q (q (q (w 0x40607188c5117a 0x231409f8507114d 0x1a6a091c0e3010a 0x2e415c83df07ea) (w 0x5e6490893d094a 0x22ec0dbc09b0f69 0x232410688690246 0x22f4042800d0202)) (q (w 0x214055810181c6 0x706006822e8247 0x23220f5c0850202 0x22f40068cf3036e) (w 0x48c45d80850202 0x38e07181eb10d2 0x2a080c00d0419 0x178420740e381c6))) (q (q (w 0x261c3b1866f0456 0x142407141238eb2 0x7ae13187ba836f 0x3272100c2630f59) (w 0x482106c2910bde 0x6de07181b70a1a 0x93415982b90d45 0xd342ac8170842b)) (q (w 0xc0c1cf8b1f09a2 0x107c3bf41718b96 0x2d6c11a88b6843f 0x8c6071850d036e) (w 0x151c62682770f59 0x3411a8bef0932 0x1142e586251806 0x9ac09281b70ace)))))) (q (q (q (q (q (w 0x113412a423581c6 0x3c46e58d231b12 0x300c071823510f2 0x159c02285cb0c4a) (w 0x86a11ac125036e 0x1140068235015a 0x2b60db8567024a 0x8c44d182a711e5)) (q (w 0x6dc071800d0a06 0x2b615880ac8437 0x189c0c4863901d5 0x18940928045001a) (w 0x2b605681b70ace 0x3ae43389a310dd 0x806071826b0401 0x804281822f0f75))) (q (q (w 0x38c006826b04c6 0x2b6056800b036e 0x38c2100cbb905fd 0x86c02242358166) (w 0xac40db8567024a 0x3bec0678006849b 0x82c6308759130e 0x9a42eb87630cde)) (q (w 0x197c112828284ab 0x18d412a81850a1a 0x83477d8c611546 0x90c04380cf0416) (w 0x1d8c337869d156a 0x180c23f8a8b130e 0x9a42eb8759124e 0x11fc42382ea841b)))) (q (q (q (w 0x84403d824e84ab 0x203c25a84c280f7 0x214a108c2ff06c2 0xaa4564860d004a) (w 0x3082141c47f124e 0x85450686df0402 0x261c3b18ab5022a 0x249c301847f1516)) (q (w 0x9d413485d70eb2 0x41c03b834a8403 0x1d0c3668255053a 0x1a4c34a86910df2) (w 0x143423f8181026e 0xbac429840e80ef 0x214c36e410788fe 0x1c506824f1842))) (q (q (w 0x1dc0c2810700f6 0x804739828703ba 0x1d8c339869d156a 0x2a2c3b08997130e) (w 0x834493860308fe 0x1d64286828304ea 0x952003c2690bae 0x1984365873d0146)) (q (w 0x9c010818480ef 0x103c00f80108043 0x1c03b81510042 0x1d8c34e828304ea) (w 0x180c23f8a8b130e 0x9a42eb8759124e 0x1eea003c50d041a 0x195c0a7809d1162))))) (q (q (q (q (w 0xb0c08a8149049e 0xe2417f86e10da6 0xaa4564860d0b0e 0x21c0db86250c16) (w 0x11fc3b18ab50486 0x9a42eb8759124e 0x46071850d0a06 0x93c00fc14f1161)) (q (w 0x2ad40db81150f76 0x9a42eb847f0ec6 0x842010c0e30a06 0x1b5436d86e30e02) (w 0xf7436e80210586 0x4414d81bd1ae6 0x1d6449389870c4a 0x9a42eb8761132e))) (q (q (w 0x38c286842308fe 0x2b22008c1950332 0xf72010c2a9004a 0x840de82eb004a) (w 0x189421180070022 0x175c3ac81b70ace 0x11fc05680e304d2 0x2ee407b4007849a)) (q (w 0x214c43e86dd17ae 0x159c31282831ce6 0x2a2c3b18ab5036e 0x3404493860308fe) (w 0x9428687571242 0x1d644c3837d005a 0x4607182690bae 0x6a4190858717ad)))) (q (q (q (w 0x379417f80d50852 0x1b6436b86e30dda 0x6640ca82c30daa 0x140c28680250022) (w 0xfb4680837d005a 0x18941268007008a 0x90c04381b70ace 0x1d644c38763156a)) (q (w 0x9a42eb87571242 0x38a003c0ad01c6 0x1c010c1b7046a 0x9e1658878800f) (w 0xd64588e3d0069 0x1de0db89a30461 0x6dc4d18145116d 0x7aa03dc0e30a1a))) (q (q (w 0x38410d808784d6 0x34075822f0596 0x143428181b70ace 0x21c070409d81c6) (w 0x38c286850310de 0x159c04e8045024a 0xeec00a4087836e 0x301427986a71122)) (q (w 0x21c11780350c96 0x5607181b7001a 0xa34020814b11e5 0x29fc0bd8a7313d6) (w 0x175c3b1866f156a 0x140c4758b5b04d2 0x1c0db800b0083 0x29fa04ec01501c6))))))) (q (q (q (q (q (q (w 0x1d8c55a8007003e 0x5407182690bae 0x1e00581b7013a 0x176a00fc29117cd) (w 0x172c77780fb0aa6 0x2741468a72813b 0x49447988cf1dde 0x12dc5d58040813b)) (q (w 0x3c2fd85cb0016 0x7cc32587b11202 0x38c5ad81b7000e 0x9442987be8147) (w 0x1141be802d0022 0x27423f81b30146 0x14340be817f0042 0x19bc4c389270a06))) (q (q (w 0x175c3b18759156a 0x38c006808704d2 0x4600381b70ace 0x21ac3bf85b5028d) (w 0x860db800d00f6 0x962718035043d 0x1dc1588a7f0015 0x175c3b18ab5004a)) (q (w 0x6dc09280210486 0x1c0c1817d0022 0x454584402181c6 0x2ad453f863503a6) (w 0xa0c00585d70ec6 0x1d644938a8b0366 0x180c23f80150bae 0x6dc2b386250042)))) (q (q (q (w 0x1c0c1817d0a1a 0x6dc00880b301c6 0x38c28188be800f 0x13cc0074011800e) (w 0x152c037800d0972 0xd431d40158c96 0x152c32580e3002a 0x3c200ac1b70022)) (q (w 0x38c00a823702de 0x6dc008854b0c96 0x861588efe802b 0xeec52b814f1c99) (w 0x17ec3ec84bb0172 0x301422584990b3e 0x1d8c3ab8ab50042 0x85c325800b1aaa))) (q (q (w 0x442a585c901c6 0x1c00a88bb036e 0x44117800710d2 0x30b2003c1b7001a) (w 0x192c16580f11a46 0x56224823a8023 0x17fc21f81a51349 0x11141fc80d900c6)) (q (w 0x96246800e8043 0x18401ac1430929 0x18614c811c808b 0x2d4037c5bb08c9) (w 0xa24069801b00ef 0xfe42e58449087a 0x19140f7407b800e 0x6a043c00d18ea))))) (q (q (q (q (w 0x32843cf409d816a 0x21e46aa8761132e 0x1264003808711ce 0x1ec25c84b7001e) (w 0x3c04380068147 0x2b603d84b9096e 0x5606c80e50029 0x28c12180ad004e)) (q (w 0x3a013c33d000e 0x1ec25c84b7041e 0x3fa013c0270312 0x141c42a40a3867a) (w 0x9c03d84991e02 0x28e051826714fa 0x2b605180ab1609 0x180c24c8893098d))) (q (q (w 0x1d844cb84991942 0x99c013807b0bae 0x3040034027815a 0x9e05180ab004e) (w 0xcf400382cb0029 0x59c67b4015804e 0x2dc6be4027801a 0x28e27283f90892)) (q (w 0x1ec25c84b7001e 0x562868015000e 0x9ea056c0630d55 0x2ce2ff8d49086e) (w 0x22dc1808063011a 0x1c1fc8449010e 0x1ec25c84b7001e 0x9146be4087802a)))) (q (q (q (w 0x13ec45685bb04e2 0x54090800f07f2 0x12e425b84490472 0x6a046c00700f6) (w 0xc0403181a50166 0x1c2248239011a 0x1ec25c84b7001e 0xc2046c0870c06)) (q (w 0x9bc0bb80d30032 0x8e4056818f004e 0x3c2e580070892 0x180c03d84b9096e) (w 0x21c04680ab0406 0x4240aa8b5a804f 0x3c00385090242 0x5403d84b9096e))) (q (q (w 0x3c00380a3004e 0x9e03d84b9096e 0x1ee006865101f9 0x4f424a40879222) (w 0x28e0ae8b48811b 0x21ec056c5cf01cd 0x1f7a059c0271862 0x1f5c28087d1015a)) (q (w 0x2d6104818c815b 0x3443c8bff0325 0x103c1a187e0816f 0x2e66ac876f1342) (w 0x387c1bf8507016e 0x219c07f8b270f5a 0x174c0738d4a816f 0x9c32880ec81ab)))))) (q (q (q (q (q (w 0x335405640e1801a 0x8f45f180e11566 0x35401385d301b2 0x2dc06a8203056a) (w 0x35a456840ad8166 0x12ac5e282bd0a7a 0x21a059c757128e 0x9c3e384e914ca)) (q (w 0x2b46aa875904ce 0xbe40978872810f 0x299420789911812 0x26c42688481014a) (w 0x1d8c33782671a96 0x2de6aa8759130e 0x299409185291565 0x1d645f18481014a))) (q (q (w 0x16d40d589d681ab 0x58405987e9001a 0x3546aa826709a2 0x99c1058d55016e) (w 0x38e49287a281c3 0x21c07080eb9ab2 0x1d5c4a38759124e 0x355405b80d50b9e)) (q (w 0x21e05682670416 0x6b410180b50409 0x1f62056c4d102ca 0x21a41338d550166) (w 0x22fc2e784d1015a 0x229c2838501118a 0x21e01380871196 0x25e474c84a708e1)))) (q (q (q (w 0x1554378800e8167 0x2d62c1857b0b3e 0x172c63e8c750e91 0x44c04540b7801a) (w 0x2bc3c4801a8117 0x5543b340d587f2 0x142c48380e1811e 0x1bd429480b481db)) (q (w 0x23cc23f88be816b 0x3de6c088ca81e3 0x2d207dc1f91855 0x275c10186f50bee) (w 0x1a5a05ac00d0ca2 0x174c0f640fd83b2 0x346c11c8244820f 0x272c1fc8b330862))) (q (q (w 0x3904089c423118e 0x45648688e508e6 0x7ba08ec4ab0259 0x1f9c08e890f1302) (w 0x6c478827d10ee 0x10c468d80af01aa 0x231c4e583f91666 0x241c48684730846)) (q (w 0x239408a8e41001a 0x3b9c1998d78822b 0x231c5998d1b082e 0x16842fb87c30902) (w 0x16d429486f512b6 0x45432884730846 0x23944a788e5121a 0x366476441158052))))) (q (q (q (q (w 0x194410180b50a52 0x28c17240b58b6e 0x752051c00d04b2 0x151407a8385133a) (w 0x251c15f810b021e 0x1da441d89490d0e 0x35642f584ab0ee6 0x3b2405b411d8532)) (q (w 0x12e407c40b78aa2 0x48e00681ae81f3 0x2f02096c00d1115 0x344404137801a) (w 0x51e0068e0a828b 0x338a0a4c00d1369 0x340cd4151801a 0x59e0068eb882ab))) (q (q (w 0x275a0b7c00d1899 0x3471f417b801a 0x226006808882fb 0x14720bfc00d1029) (w 0x347414181801a 0x61600682768307 0x37a04ac00d0129 0x340e840df801a)) (q (w 0xee006803a8313 0x58a05dc00d0175 0x340c94163801a 0x19600680648327) (w 0x820cac00d0431 0x251c6d7400d801a 0x174c39688f110ee 0x12ac6bc84c90b9e)))) (q (q (q (w 0x60c037890f0666 0x108c59983f9120e 0x8e429981810fce 0x108c46381131666) (w 0x241c45a83d5022a 0x7c462581348043 0x82c116810f0372 0x7c4253821c80df)) (q (w 0xfbc0378295051e 0x261c4a384090b0a 0x1cbc396866f0d0e 0x133417e82fb0e6e) (w 0x21dc05283d5141e 0x1f0c44d88fb022a 0x1be45a88e5120e 0x90c03cc0790fcd))) (q (q (w 0x45c27e88f0826b 0x1014483806f121e 0x22d44728021026a 0x1cbc55e879c8043) (w 0x45e044801a80df 0x8209ac50b1169 0x267c1994021861a 0x2ccc1fc826f02be)) (q (w 0x153a0afc5cb0846 0x57c138833301aa 0x108c59983f90b76 0x8e43f38049121e) (w 0xf543e184231666 0x241c472890d116a 0x3543f088c681ab 0x24343e188b507aa))))))))) (q (q (q (q (q (q (q (q (w 0x8648388e50042 0x8206ac0490fcd 0x6a010c907026a 0xfe411c81a5030e) (w 0x18c22688c71396 0x39f44e784dc826b 0x97417c843f01de 0x37420685d301b2)) (q (w 0xac42c288771a46 0x14fc67e8b19178a 0x4d42da80e911e2 0x113403187e70956) (w 0x1cb44a3872f130e 0x1f9c25581150992 0xc0c71b88ec81bb 0x18c0a98183001e))) (q (q (w 0x243c4c0813f089a 0x4d40528e5d01ba 0x8447289070f86 0x13fc478400f8c06) (w 0x1f9a007c00f120e 0x18940e440dd8956 0x54e010800f089a 0x72c1c983910c3d)) (q (w 0x54464187670492 0x54c487898102e6 0x1134301800f064e 0x10044a1400f8042) (w 0x7a40a183330036 0x18c226833d0496 0x1cdc654804e8287 0x12643a484c913f2)))) (q (q (q (w 0x16443b820b0286 0x3974031844d022a 0x22c46380a5120e 0x39743f38049121e) (w 0x23c427f89070532 0x243a024c9070f86 0x241c09f8e5d01aa 0x16622681c8809f)) (q (w 0x320c3b3823f02e1 0xc9c027805902e6 0x1134007890d0092 0x3e47287c30042) (w 0x86247830b082d 0x1bcc21d81410afd 0x60419982a10842 0x19403b817f0a52))) (q (q (w 0x272c4f280210ece 0xfe4312800f0ca2 0x8621188c71666 0x12648683bf1ab1) (w 0x21dc47287c30042 0x1a42c284068043 0x2a3c07a80f30716 0x251c085810f081e)) (q (w 0x1cbc3968687130e 0x2941eb84c50e6e 0xe4406f404f8956 0x16d4294850f1a06) (w 0x13c3288405051a 0x4543f382bd0f3a 0x23943e1800f1136 0x13c05c890c809f))))) (q (q (q (q (w 0x23943e180a5022a 0x23c443b88b50042 0x57c02180388043 0xfe42e580770b76) (w 0x3c05b84231666 0x3bba01cc021121e 0x15c0bb404382c6 0x3292027c18d092a)) (q (w 0x12643a489971872 0x4f411683110d66 0x82c08a804f025e 0xa64101864b10ee) (w 0x3c021890d031e 0x231c28287c3014a 0x23c4010890f0072 0x2c82010c8e5116a))) (q (q (w 0x153419685810282 0x80c46381131d92 0x10e20281928073 0x12400786510072) (w 0x3c3e180ab121e 0x1fd4076403991ca 0x10c45a800f118e 0x45a021c00f0ca2)) (q (w 0x2ccc3c480e100ee 0x12600783f90846 0x24340248263118d 0x8401c8ba70086) (w 0x33da010c7c310ee 0xe62118b3304fa 0xe4021c079118d 0x10c0248243116a)))) (q (q (q (w 0x8645a80210486 0x1b1451381cf02ed 0x2fc07980ef0cc6 0x1c408580bd018a) (w 0x1ac03386890d0a 0x25bc35686b300d2 0x52a01cc20b045a 0x2943ce8039051a)) (q (w 0x25244868135080a 0x226c08a8877057a 0x1254097803111f6 0x12ac3e1800f0406) (w 0x113403187e7121e 0x177462d40398042 0x3bc46381bf0206 0x3642e9800d02ba))) (q (q (w 0xc424a890f0072 0x18c3f3800f0406 0x3c05d8021089a 0xaf43f3400d8042) (w 0x424010403990c6 0x1ab449180388087 0x231c0a5828d0fda 0x8400787c30086)) (q (w 0x2e9c43b88f1121e 0x231a01cc8e5001a 0x1dcc33781090fda 0xe448682991ab2) (w 0x843e18877174e 0xe648788e5001a 0x9f42ff80db1139 0x1262e980d9089a)))))) (q (q (q (q (q (w 0x159416981e31b95 0x19440bf85290296 0x13e0108039001e 0x13c486811d0fcd) (w 0xe402488c7014a 0x23ec44d8115121e 0xcf400785670f86 0x239400688f10042)) (q (w 0x1260b1814a8073 0x398c13f802b0299 0x3e40ac8767074e 0x218c56f82b1017a) (w 0x243400986ad1246 0x2e9c02188c70092 0xe4008864b10ee 0x113400787c3001a))) (q (q (w 0x3647888e50042 0xfe42db81871139 0x19440c9867b036a 0x21dc15e8949121a) (w 0x243c06e87e70f86 0x3c010800d11ca 0x3c010800d180e 0x169461d8a088023)) (q (w 0x440948b531906 0x1134007800d064e 0xea006c0290042 0x102c278819f0ab6) (w 0x3e26885d102ca 0x7e45a6804510b5 0x13440f2840b0592 0x13c2008c5d102ca)))) (q (q (q (w 0x28a009c4d102ca 0x235a010c2030ca2 0x1f9a015c00d1c46 0x5ac43b803992d6) (w 0x132c3968921128e 0x243c27e84a311e2 0x3446b890707aa 0x55474f403b916a)) (q (w 0x23c40b385c91d92 0xec32287e71e12 0x49448689cb071a 0x241c45a800d11ae) (w 0x994256403b861a 0xe34084803a8087 0xe3201dc00d121a 0x12600680458212))) (q (q (w 0x32843ce404f921a 0x2d41c640578e5a 0x10c3f34059801a 0x4cc050822c8087) (w 0x19bc49088871272 0x2b8c39b872d062e 0x1e743e183d71942 0x128c2b3889b116a)) (q (w 0x126024800d11ae 0x1962e6816f0311 0x2a1c084802b03f9 0x21dc5d38adf0d7a) (w 0x243c0a488f100ca 0xec32880590092 0x2434092838d1396 0x1ba015c00d11ae))))) (q (q (q (q (w 0x231c23f80a50552 0x243a01dc7c30212 0x248402b40499cfe 0x235c25288b503fa) (w 0x121c0b44057801a 0x235c3f384a50f86 0x652015c02b001a 0x1f9c06488770386)) (q (w 0x49448689cb017a 0x3472188d680cb 0x1a60b58af280cf 0x13f4478806710ee) (w 0x388c45a890707aa 0x3446b8065121e 0x5ac6e488f080d7 0x3284010872d0562))) (q (q (w 0x1f9c064879d10ee 0x388c032890f00d6 0x22d401580bd121a 0x1cba010c00d11ae) (w 0xf542618e7914da 0x1ae00688d7129e 0x1ac4788101001d 0x1ae00688b5120e)) (q (w 0x61400c81c50929 0x173416587af032a 0x2f473f890f0c96 0x3446b80c910ee) (w 0x281c00c406f8406 0x1bc04c81650ba2 0x32443b806b0406 0x235c01087e7094a)))) (q (q (q (w 0x8601580bd001a 0x13a022c0451219 0x173409d403b8076 0x21dc02487af032a) (w 0x80c24a87e70192 0x18c027803b120e 0x2f400688d70042 0xee18680218056)) (q (w 0x1414478809302f9 0x328439689470a3e 0x4944e586510f3a 0x12648784a3121a) (w 0xec0338877129e 0xac05e8021116a 0x19d2027c00d11ae 0x1b243a281b104f2))) (q (q (w 0x77c2a4817d07e6 0x30341e7850511e2 0x98463887fb0be2 0x1da43b88947132e) (w 0x1242f5804f0c16 0x23ec44d890f0946 0x3446b88b5017a 0xec03388770ace)) (q (w 0x7d2027c02b0042 0x204c16585a31122 0x19c43b804f0c96 0xac05e88b50076) (w 0x411340218042 0x82c13280c30cca 0x42473b88c68003 0x86010800d11ae))))))) (q (q (q (q (q (q (w 0x132c35083af0e59 0x128c76f848508f2 0xaec059402b87aa 0xa54015848508f2) (w 0x1f0c1ea84a3051e 0x241c01088fb1136 0x22d4487800d11ae 0x24844a380388057)) (q (w 0x241c0158afd0e5a 0x22d4487800d11ae 0x1640b6890c8057 0xae48782430056) (w 0xf5427e806911e1 0x243c25188b5120e 0x14c466d403991ae 0x3ec158814702f6))) (q (q (w 0x4944e5865105ca 0xee10184a3121a 0xec027c2990f85 0xa3401588770072) (w 0x3446b890f0042 0x235c021890e8057 0xaa01cc02b001a 0xee45a89070a16)) (q (w 0x328428288870e59 0x2f43bb879d003a 0x128c45a889b0092 0xec0278567121e) (w 0x84015803910ee 0x46a00ec00d11ae 0x3a7c158825301fa 0x1cdc2e48ab50d16)))) (q (q (q (w 0x3a4c264831911e2 0x19471187e715c6 0x24343ff887711f6 0x22d4483850b07aa) (w 0x4944e5896908e6 0x1f0c14a828f11ae 0x200c3ff88770416 0x8414686251302)) (q (w 0x74486800d071a 0x23c406480568057 0x21dc01581490fce 0xe344e588030ffe) (w 0x235c48681251302 0x1894010828d001a 0x114010804f003a 0x36010804f001a))) (q (q (w 0x59412f8191018d 0x2bc04e401d8ba2 0xae06880188043 0x8aa006c00d11c9) (w 0x3201cc2271c4a 0x42445c400d8052 0x1fa425688788053 0x4e2e880128077)) (q (w 0x23ca007c107001d 0x1d43db404384da 0x173c6c140458f8a 0x237404388ce8093) (w 0x21c45d404f801a 0x21ea02bc00d117a 0x233a02cc86b004e 0x2362032c8f5004e))))) (q (q (q (q (w 0x3142033c911004e 0x1a635283f706ca 0x1ae2898dc711bd 0x1be0e080ad11b5) (w 0x1c6466802711d1 0x5ea03cc12b10f1 0x14a40b08281091a 0x16dc2e7808f09a2)) (q (w 0x1a2045c6510326 0x67408f86ff00fe 0x5c09182730d46 0x9200bc567080a) (w 0xbc4374025891e 0x9c485406991e6 0x494453407f91aa 0x4e446840939152))) (q (q (w 0x28600383b0813b 0x22a2051c0c11179 0x9c45c40ab83ce 0x9c3db40ad9152) (w 0x2a46ad40af8f8e 0x39c10940a9924e 0x2332059c8dd0ba2 0x28543dc40b581d2)) (q (w 0x173c2688161002e 0x1d144a387590416 0x17ac3ab825703ee 0x6ec6aa87630cde) (w 0x3413388df00e2 0x5c0cb8056802f 0x2d4471886d04ce 0x5e059800d0426)))) (q (q (q (w 0x5c471808b11cd 0x22aa00bc8dd0426 0x5c283821301d2 0x41a00bc8dd001a) (w 0x14202bc00d004e 0x7402980d10032 0x5a028c1650382 0xc1c04840338066)) (q (w 0x18c19381b50466 0x36402380ee80a7 0x89c0888228808f 0x2ce022800c8123) (w 0x236c0b38473056d 0x346aa8761132e 0x11cc05887a0816b 0x8e400a80210836))) (q (q (w 0x16dc05a844907f2 0xcc6aa8761132e 0x357200ac00d09c6 0x2044fe8521025e) (w 0x249c13384870532 0x138c0198d550eb2 0x34056801500ce 0x5600680af0212)) (q (w 0x8a401181790fd1 0x82c1338097044e 0x1d8c3378ab50eae 0x3427180331aaa) (w 0x141c0064081916e 0xb945d785688163 0x2c44848c03026e 0x2ad41218081051a)))))) (q (q (q (q (q (w 0x24440068d550ec6 0x3400a8075116e 0x19e434c80028103 0x99c06580908007) (w 0x3242048c20b001a 0x1d5c4908ab5007e 0x82c11482270046 0x35543b1866f04ce)) (q (w 0x120c00f40b5801a 0x2d4252849b0586 0x24449d863503ae 0x2f7c01180030dae) (w 0x99c04b82270452 0x1d8c3378ab50416 0x26c6aa8759124e 0x18d2001c033001a))) (q (q (w 0x99c064893d1de6 0x346aa8763156a 0x1e8c2528054803f 0x129401f801e8047) (w 0x1d8c55a820b04ce 0xcc6aa87571242 0xcc04d87a3001a 0x1d40018291052e)) (q (w 0x138c2028015001a 0x20404d87bd0102 0x342718033002a 0x25443d40038212) (w 0x3200ac42300a2 0x404274401f81fe 0xc2028015003e 0x236a00ac109001a)))) (q (q (q (w 0x164080806f00ae 0xe0068003002a 0x99c256809b0f45 0x99c01d8015801a) (w 0x138c01980030486 0x1eb400fc00d00ea 0x740158098807f 0x1eb2015c203007e)) (q (w 0xc312802b001e 0xc2518cb3003e 0x3e08484e30066 0x3c43c8165024d) (w 0x3e0068075003e 0x35543ab894701c5 0xc2718033001a 0x99c271803300c2))) (q (q (w 0x7e00185eb001a 0x7c3e2808b0089 0xae00689b1001a 0x7c01580530165) (w 0xfe0ed81de8057 0x29fc5108485078e 0x265c15e8bc51afe 0x1d843ed8ab5128e)) (q (w 0x22a46aa87630eae 0x341338033012e 0xac04580458ace 0x1462718003001e) (w 0xaf45e2803f14fd 0x22dc3f483c71e06 0x251c4cb8bc300a2 0x1d8c3ab8761156a))))) (q (q (q (q (w 0x3413380971aaa 0x7c01580330ace 0x2352015c4e30006 0xac00788a90162) (w 0x1465fe800c807f 0x11cc6bf86bf0999 0x14602885b70836 0x22dc0d085b715c1)) (q (w 0x35543b0899700a2 0xfe411c8021001a 0xcc015803f0892 0x42400f800309c6) (w 0x138c1208032803f 0x1eb2015c00f0006 0x11c01fc7d119aa 0xac22482390042))) (q (q (w 0x7c00184e30066 0x81402e881a8007 0x1c3c0b2800f003a 0x7c006886b1152) (w 0x303c24a400f801e 0x21d406982030032 0x106c01285071af2 0x21e443385b7083a)) (q (w 0x8e40248021008e 0xc007844907f2 0x42400f84e3001a 0x1c1d488ca8007) (w 0xc006820b04ce 0x7e00a8032801f 0x251c3ac892701d5 0x346aa80258eae)))) (q (q (q (w 0xae00784e30066 0x20740d188170089 0x1d8c55a802b0efe 0x3400184e31aaa) (w 0x141c0f04045801e 0xac3bf80930e1e 0x1160068003008a 0x19446ac803b0fb5)) (q (w 0xac415e82e50f46 0x53c5398a7f051a 0x80c24a8031025e 0x19bc55a82670486) (w 0x35543ac89270ec6 0x494237403b801a 0xac001800f04ce 0x2af41fd4047801a))) (q (q (w 0x35543b089970902 0x18c007803b0242 0xcf42718033001a 0x22ec015877f008a) (w 0x1dfc0d18003008e 0x21a007c0030056 0x138c019800f01d2 0x182a007c00d0006)) (q (w 0x15346ce402b850a 0x13a40268013040a 0x814008401382ca 0x59400980630023) (w 0x34001800710f6 0x2bf40ab4013801e 0x1ac434886706aa 0x249c4a3816b132e)))))))) (q (q (q (q (q (w 0x175c3ac87570ec2 0x128c006800f012e 0x1dfc27180330026 0x17475a403b8006) (w 0x14462801d040a 0xc006886902ca 0xaa002c013001e 0x7623f8987124e)) (q (w 0xd0415880e510cd 0x246c2f88261017a 0x7438c872f0ef2 0x1dfc2f5803b08fe) (w 0x69c2518003001e 0x1427180330026 0x42002c0050106 0x34001800702ca))) (q (q (w 0x33448d401180c6 0x1d5c4c3892106fa 0x342eb82510eb2 0x15b46e2402b8946) (w 0x371c3fd8207007a 0x1cbc3bc891b0be2 0xd54015801d0e32 0xfb4251877f0bd6)) (q (w 0xee7538869034e 0xcc002833d0022 0x4c007800309c6 0x23543288192800b) (w 0x1edc66a85070efe 0x21ac00887db1152 0x138c0198013000a 0x16007800d0006)))) (q (q (q (w 0x12ac1bf8e1f1351 0xd7417c83c50fa2 0xc9c43480590466 0x21c22680630262) (w 0xc00780050846 0xe00684e30066 0x35543b089970045 0x26c3d9800d0136)) (q (w 0x1d40018ab3001a 0x2b2002c213001a 0xc00280650a02 0x3ba002c109001a) (w 0xc593400f8042 0x6a002c00d000a 0x91c3d78019006a 0x146a58c310406))) (q (q (w 0x160848003001a 0x141098015007d 0x3403a800302ea 0x1f7c66a8be28023) (w 0x1d62009c00d0006 0x3a243eb401980e6 0x4e00680130a02 0x16c0fd812d001d)) (q (w 0x32cc3dd84fb0242 0x4c19e845300c6 0x3400182130946 0x1d40ba8011000a) (w 0x22a2002c00d0006 0x14007c8cf0a02 0x16084800d0006 0x412007c003001d))))) (q (q (q (q (w 0x84c6aa87571242 0x1404288cb10f6 0x21ba008c00d0006 0x4e0088003003e) (w 0x182c1be82230bad 0x27c3b4870d0eae 0x21a41aa83ed003f 0x342518013002a)) (q (w 0x442f58603000a 0x12b440e40138426 0x4c3bf807904ce 0x46002800d0022) (w 0x1f1c009c2990cd9 0x80c24a812f1d2e 0x84c031890b01ee 0x23d4086812509f6))) (q (q (w 0x2142ea88cb0142 0x560068003000a 0x359c2b687470e09 0x371c103803d0682) (w 0x1cbc3bc891b0be2 0x128c015801d0e32 0x22fc5b080f1034e 0x90c00280030066)) (q (w 0x542f586030022 0x1465987b4803b 0x7a010c0150946 0x128c01083ed08fe) (w 0x7400a85eb001a 0x140401740158426 0x1dfc021801d89f6 0x140428011002a)))) (q (q (q (w 0x3c008c00d0006 0x294009400f801a 0x80c24a812f0f6e 0x3c03184fb11aa) (w 0x1445d800d04b6 0x3e0018011119e 0x3c009c81d0efd 0x12ac1a24015800a)) (q (w 0x21446d8097002a 0x1dfc00188d11176 0x35543b0800f119a 0x5600680050022) (w 0x1dfc00a801d00f1 0x21400888cf001e 0x16001800d000a 0x3e00285b70315))) (q (w 0xc40a78ad10bad 0x99c27d81210406 0xaf4031833d001a 0x151c45f40118956) (w 0x4447987bb001e 0x3413380030956 0x1f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,34896808626030059109897362954606531947578221994007),(1,15502581800),(2,14361731112),(3,17114497145),(5,52),(6,983093),(7,497690283762725044669695459359),(9,117661972267038),(11,459419944321720360),(12,113948637768334162199642165),(13,9798992004),(18,13909417057455664717877),(19,17114521721),(20,139652271947848),(22,1531277205459083332),(23,9372085500763611988040),(24,96768164429864),(27,65289927318523849020047414),(28,51177427936562260286586388410324459526),(29,35561149208731035212530588253541548085),(32,596756616634676039573513347113),(33,1035945570361876582),(37,138552760303688),(39,69521056948104436734402600),(49,13490004008),(51,1134976383652405334),(52,628943057766938548240678191158),(54,14020097521897922011166),(56,69277353508950),(59,118761685950597),(60,963870384137904182),(61,9372085532649784811560),(62,117110202761270),(63,1080933187922559062),(67,64987585124560023427915816),(68,8523382169133892935827),(70,96768634191912),(71,132506655056079),(73,963886881912619080),(74,1148550411634524360),(75,67),(78,117656066662507),(80,1139528367697019001),(81,126451958153300),(84,15385147558008480768045),(85,9335016381576574042184),(86,900789202827526216),(87,69277353426972),(99,9076622334266440745000),(103,4464494902046164852741),(109,74357424376948135702872105),(132,1745097),(140,109959283794016),(144,16107044936),(162,8523395679932774531204),(166,774709854475821097),(173,421971238626495625348940635779010127872006),(174,100617059360808),(201,1153060609002889428),(223,1107986125325435030),(227,9003029029247045247017),(230,36574138523890444025790520),(240,1139542655241158743),(241,1153054011597119655),(255,11879686184),(257,16174686248),(265,1753184),(272,5152355999191882020962584607760420),(284,972895731307307048),(296,38388007003771790615314463),(305,562996686424023069),(318,972895731307700359),(320,1062973771504853198),(321,1032479775828377674836450181164),(325,139104396042436),(335,37480611392548597035008028),(444,1720444883153936415),(446,1531277205459083284),(447,954863183070994486),(463,130857387614409),(506,1540282755446136851),(522,114855774854902903110008885),(547,17613609726801645236845384620470099972),(561,38387453493361539474432020),(564,76775866316508948531298454),(580,15385147574503101579341),(585,8523368657784918950023),(586,96768030212136),(690,633902075796053849198336278702),(767,117111478468741),(818,1720444882952609847),(823,3547445),(829,127008023060627),(959,138552828133500),(966,1139537163857756281),(999,4259907860301326860611455543664247617861812296),(1018,1153060609002791125),(1022,38388007003766291043885087),(1054,1022608292601703232821229182998),(1065,4132561604457372418052),(1098,413521845775871021164353986589),(1162,69825431330871),(1163,1080990366620917814),(1168,3383639),(1171,3416445),(1181,11437526295343385714710),(1187,3383679),(1219,3416405),(1298,1153060609002946736),(1301,11437553313092724973609),(1330,15385147554160190070813),(1343,11437260579666835972134),(1350,1711437685778645084),(1369,1135033563357347961),(1370,3547447),(1453,126457259958313),(1476,131956831363102),(1494,131954818097193),(1515,93694961005834405560000519),(1535,1157525168114761782),(1539,9372031483962671571127),(1560,1144040762612105337),(1642,4686035998005518393373),(1659,8486470664937690030214),(1807,819701865049923605),(1846,933476609773169363827777011767),(1867,1143983580289343509),(1893,139104396042404),(1907,119861063303365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2570404 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x19442b281e30061 0x1fa45c485290406 0x9c0018063001e 0x2aca007c00d000a) (w 0x3400780870f1a 0x175a007c0050006 0x34133800f004a 0x2bc1318066801f)) (q (w 0x42403f88cb00f6 0x3c47a8c3109f6 0x1401384230006 0x28a007c00d04ce) (w 0x18c24a8031112a 0x140409082030006 0x14211801709f6 0x1ee44558915001a))) (q (q (w 0x108c00680170a02 0x108c0078071000a 0x2892007c00d000a 0x118c43c8bff0a7a) (w 0xdfc3e884ab19aa 0x80c4348e1f0f5a 0x140427d891700fa 0x34002802710f6)) (q (w 0x21b4001800f10de 0x8e467b400f801e 0x6fc0ff808c8023 0x174c03180c702ba) (w 0x56002800f01b2 0x462008c4490021 0x54008804f010e 0x142118003001a)))) (q (q (q (w 0x19ec06d4003801e 0x174c001805f0036 0x124c0848b5a800b 0x35c001800d07f2) (w 0x17c33d801a801f 0x11a41e0839e8023 0x113400480d7028a 0xda004c3270b9e)) (q (w 0xfe413e85ff000a 0x1606c8243089a 0x42415e8041117d 0x9c43787df11ea) (w 0xc28481210a06 0xd6a00ac33d001a 0x2400d80110612 0x9c00a867b064e))) (q (q (w 0x22fa004c00d089a 0x1f7c47a88dd04a2 0x90c0028c0700d2 0x142428181210012) (w 0x34013800304d6 0x1fd41404005867a 0x134432885290326 0x2247734009811e)) (q (w 0x1dc2dd801b038e 0x23c2688449001e 0xc0068b5b175a 0x9443eb400f800a) (w 0x22dc00788a71156 0x2eb45ad80ad0012 0x9ac21180050a1a 0x4c002c00d0006))))) (q (q (q (q (w 0x1408480aa8013 0x1014001800d0a1a 0x9ac00c85d6801f 0x424286800f0096) (w 0xa2007c003001a 0x2eb45ad800f012a 0x3428680050212 0x3e00282130006)) (q (w 0x29fc49d81b1088d 0xaf41bc8309029a 0x241458ecb019e 0x142404b88d51176) (w 0x2ad42818043013a 0x175c3ab89470ec6 0x14007877f0142 0x26006800304d6))) (q (q (w 0x401c81b1053d 0x20f40ad8309029a 0xa2c76583f50cca 0x7842518e6d17ae) (w 0x24844a38a2b0012 0x1d8c3ab8ab50cde 0x142413580970bae 0xc2818043013a)) (q (w 0x14007877f0142 0x1e4109820b001a 0x1eda000c00d000a 0x175c3ac88bb14ca) (w 0x34007800304d6 0x1ff40364009800a 0x249c281850d0076 0xc13585d70eb2)))) (q (q (q (w 0x24002800d001e 0x3a5c1be40118002 0x261c00480111196 0xc13585d70eb2) (w 0x4006800f000e 0x1f3a000c0050426 0x12241098921128e 0x7342f587590eae)) (q (w 0x22bc45c85d707da 0x9ac04988a9114e 0xc28185090a1a 0x14006800f000e) (w 0x1424286802f0002 0x3400780070006 0x600780050efe 0x22ec46d82510fb5))) (q (q (w 0x1c001826b0002 0x26002800d001e 0x249c00084151195 0xc13585d70eb2) (w 0x46006800f000e 0xa0c54682250441 0xb405480a710a6 0x441f6847f06fa)) (q (w 0x1d644c389270012 0x1424286826b0bae 0x3400780070006 0x1410980010c06) (w 0x16 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h58 h59 h64 h76 h80 h92 h96 h114
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3994,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1221,(R u121 Z2106 121),Z3155⟩,⟨⟨(R u1 Z420 1),Z4081,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1482 85),Z2342,Z3447⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4159,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1749,(R u52 Z2655 52),Z3670⟩,⟨(R u52 Z1005 52),(R u37 Z1907 37),(R Z2910 u116 116),(R (R Z3896 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1294,Z2169,Z3209⟩,⟨⟨Z476,Z4100,Z476,Z476⟩,(R u96 Z1527 96),Z2387,Z3519⟩,⟨(R u21 (R u1 Z842 1) 21),Z1788,Z2753,Z3724⟩,⟨(R u85 Z1061 85),Z1957,(R u121 Z2940 121),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4031,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1340 u92 92),Z2221,Z3291⟩,⟨⟨Z525,Z4118,Z525,Z525⟩,(R Z1574 u32 32),(R (R Z2433 u79 79) u112 112),Z3582⟩,⟨(R u114 Z924 114),(R u52 Z1824 52),Z2814,Z3816⟩,⟨(R u85 Z1104 85),(R u101 Z1998 101),(R u121 Z3026 121),(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z183,Z4049,Z183,Z183⟩,(R Z1392 u92 92),(R u101 Z2304 101),Z3323⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4136 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R u96 (R u80 Z1648 80) 96),(R (R u114 Z2593 114) u116 116),Z3632⟩,⟨Z969,(R u37 Z1873 37),Z2855,Z3863⟩,⟨Z1154,(R Z2058 u112 112),(R Z3101 u92 92),(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1235,(R (R Z2140 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4085 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1493 85),Z2346,Z3460⟩,⟨⟨Z690,Z4163,Z690,Z690⟩,(R u114 Z1754 114),(R u52 Z2665 52),Z3701⟩,⟨Z1018,(R u37 Z1911 37),(R u57 Z2928 57),(R Z3901 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1311 u58 58),(R (R Z2194 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z480 u12 12),Z4104,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u96 Z1539 96),Z2391,Z3525⟩,⟨(R u85 (R u65 Z868 65) 85),Z1800,(R u114 Z2790 114),Z3755⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R u121 Z2944 121),(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1353,(R u76 Z2253 76),(R u96 Z3297 96)⟩,⟨⟨Z531,Z4122,Z531,Z531⟩,(R u96 Z1584 96),(R (R Z2459 u16 16) u64 64),Z3589⟩,⟨(R u114 Z928 114),Z1848,Z2829,Z3823⟩,⟨(R u85 Z1111 85),Z2017,(R u121 Z3036 121),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,Z1403,(R u101 Z2313 101),Z3331⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4140 u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R u37 (R u1 Z1666 1) 37),(R u52 Z2604 52),Z3641⟩,⟨Z979,(R u101 Z1889 101),(R u52 Z2860 52),Z3873⟩,⟨(R u85 Z1166 85),(R (R Z2063 u72 72) u112 112),Z3105,(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1251 57),Z2150,Z3197⟩,⟨⟨(R u65 Z447 65),Z4092,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1507,(R (R Z2377 u78 78) u112 112),Z3491⟩,⟨⟨Z736,Z4167,Z736,Z736⟩,Z1760,(R u37 (R u21 Z2710 21) 37),Z3710⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1933 101),(R u121 Z2932 121),(R Z3906 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1319,Z2204,Z3247⟩,⟨⟨Z495,Z4109,Z495,Z495⟩,Z1553,Z2401,Z3566⟩,⟨Z894,Z1810,Z2794,Z3760⟩,⟨Z1076,(R u37 Z1974 37),(R u121 Z2975 121),(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,(R Z1366 u59 59),Z2263,(R u96 Z3305 96)⟩,⟨⟨(R u76 Z541 76),Z4127,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1597,(R u121 (R u114 Z2516 114) 121),Z3604⟩,⟨Z941,Z1857,Z2840,Z3835⟩,⟨(R u21 Z1130 21),Z2025,(R u121 Z3040 121),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z308,Z4059,Z308,Z308⟩,(R (R Z1420 u12 12) u32 32),(R u101 Z2322 101),Z3341⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,(R u101 (R u65 Z1692 65) 101),(R Z2642 u116 116),Z3653⟩,⟨Z983,(R u101 Z1894 101),Z2887,Z3878⟩,⟨Z1180,(R u57 Z2074 57),(R u57 Z3117 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1274 121),Z2165,Z3205⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,Z1519,Z2382,Z3501⟩,⟨(R Z748 u16 16),Z1774,(R u101 (R u85 Z2736 85) 101),Z3718⟩,⟨(R u21 Z1046 21),(R u101 Z1938 101),(R u121 Z2936 121),(R Z3911 u72 72)⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R Z1336 u92 92),Z2217,Z3260⟩,⟨⟨Z505,Z4113,Z505,Z505⟩,Z1570,Z2425,Z3574⟩,⟨Z920,Z1814,(R u114 Z2798 114),Z3769⟩,⟨(R u21 Z1082 21),(R u101 Z1987 101),(R u121 Z2979 121),(R (R Z3952 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4045,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1388 u92 92),(R Z2270 u112 112),Z3318⟩,⟨⟨(R u76 Z548 76),Z4131,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u96 Z1641 96),(R (R u114 Z2589 114) u116 116),Z3610⟩,⟨Z956,(R Z1867 u116 116),Z2850,Z3859⟩,⟨(R u21 Z1141 21),Z2031,Z3084,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R Z378 u16 16),Z4063,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u21 Z1461 21),Z2333,Z3415⟩,⟨⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z4155,(R (R (R Z665 u69 69) u78 78) u79 79),(R (R (R Z665 u69 69) u78 78) u79 79)⟩,Z1712,Z2646,Z3661⟩,⟨Z989,(R u101 Z1901 101),(R Z2906 u116 116),Z3882⟩,⟨(R u96 Z1213 96),(R u121 Z2093 121),(R u121 Z3138 121),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3995,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z1223 96),Z2112,Z3158⟩,⟨⟨Z429,Z4082,Z429,Z429⟩,(R u85 Z1487 85),Z2343,Z3454⟩,⟨⟨Z677,Z4160,Z677,Z677⟩,(R u114 Z1750 114),(R u52 Z2656 52),Z3680⟩,⟨(R u52 Z1007 52),(R u37 Z1908 37),(R Z2911 u116 116),(R (R Z3897 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1300,Z2170,Z3210⟩,⟨⟨Z477,Z4101,Z477,Z477⟩,(R u96 Z1530 96),Z2388,Z3521⟩,⟨(R u21 (R u1 Z847 1) 21),Z1796,Z2767,Z3735⟩,⟨(R u85 Z1062 85),Z1958,(R u121 Z2941 121),(R (R Z3940 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1341,Z2222,Z3292⟩,⟨⟨Z528,Z4119,Z528,Z528⟩,(R Z1577 u32 32),(R (R Z2456 u44 44) u64 64),Z3583⟩,⟨(R u114 Z925 114),(R u52 Z1830 52),Z2815,Z3817⟩,⟨(R u85 Z1106 85),(R u101 Z1999 101),(R u121 Z3027 121),(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4051,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1393,(R u101 Z2307 101),Z3325⟩,⟨⟨(R u76 Z595 76),(R Z4137 u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,(R u96 (R u80 Z1652 80) 96),Z2594,Z3633⟩,⟨Z970,(R u37 Z1875 37),Z2856,Z3864⟩,⟨(R u85 Z1156 85),(R (R Z2059 u72 72) u112 112),(R (R Z3102 u92 92) u116 116),(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3999 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1239 57),(R (R Z2141 u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4086 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1496,Z2348,Z3467⟩,⟨⟨(R Z694 u16 16),Z4164,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u114 Z1755 114),(R u52 Z2666 52),Z3703⟩,⟨(R Z1036 u92 92),(R u37 Z1912 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3902 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1312 u58 58),(R (R Z2195 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z481 u12 12),(R Z4105 u112 112),(R Z481 u12 12),(R Z481 u12 12)⟩,(R u96 Z1541 96),Z2392,Z3540⟩,⟨(R u85 (R u65 Z873 65) 85),Z1801,(R u114 Z2791 114),Z3756⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),(R u121 Z2945 121),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1363 u59 59),Z2257,(R u96 Z3299 96)⟩,⟨⟨Z532,Z4123,Z532,Z532⟩,(R u96 Z1586 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3598⟩,⟨(R u114 Z929 114),Z1849,Z2837,Z3825⟩,⟨(R u85 Z1112 85),Z2019,(R u121 Z3037 121),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z262,Z4055,Z262,Z262⟩,Z1409,(R u101 Z2316 101),Z3333⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4148,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2636,Z3645⟩,⟨Z980,(R u101 Z1890 101),Z2862,Z3874⟩,⟨(R u85 Z1168 85),Z2064,(R u57 Z3106 57),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1265 121),Z2152,Z3198⟩,⟨⟨(R u65 Z449 65),Z4093,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1510,(R (R Z2378 u78 78) u112 112),Z3495⟩,⟨Z737,Z1765,(R u37 (R u21 Z2716 21) 37),Z3713⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1934 101),(R u121 Z2933 121),(R Z3907 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1322,Z2205,Z3252⟩,⟨⟨(R u76 Z499 76),Z4110,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1565,Z2402,Z3569⟩,⟨Z897,Z1811,Z2795,Z3762⟩,⟨(R u21 Z1078 21),Z1983,(R u121 Z2976 121),(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4041 u112 112),Z141,Z141⟩,(R Z1367 u59 59),(R u76 Z2264 76),(R u96 Z3308 96)⟩,⟨⟨(R u76 Z542 76),Z4128,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 (R u80 Z1635 80) 96),(R u114 Z2577 114),Z3606⟩,⟨Z944,Z1859,Z2841,Z3840⟩,⟨(R u21 Z1131 21),Z2026,(R u121 Z3041 121),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z309,Z4060,Z309,Z309⟩,Z1447,Z2329,Z3399⟩,⟨⟨Z621,Z4152,Z621,Z621⟩,(R u101 (R u65 Z1698 65) 101),(R Z2643 u116 116),Z3654⟩,⟨Z984,(R u101 Z1895 101),Z2888,Z3879⟩,⟨Z1182,(R u57 Z2076 57),(R u57 Z3118 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1277 121),Z2166,Z3206⟩,⟨⟨Z465,Z4097,Z465,Z465⟩,Z1520,Z2383,Z3505⟩,⟨(R Z749 u16 16),Z1782,(R u101 (R u85 Z2742 85) 101),Z3719⟩,⟨(R u21 Z1053 21),(R u101 Z1939 101),(R u121 Z2937 121),(R Z3914 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1337 u92 92),Z2218,Z3261⟩,⟨⟨(R Z510 u78 78),Z4114,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1571,(R (R Z2430 u79 79) u112 112),Z3575⟩,⟨Z921,Z1817,Z2803,Z3774⟩,⟨(R u21 Z1083 21),(R u101 Z1995 101),(R u121 (R u114 Z2980 114) 121),(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z177,Z4046,Z177,Z177⟩,(R Z1389 u92 92),Z2276,Z3319⟩,⟨⟨Z554,Z4132,Z554,Z554⟩,(R u96 (R u80 Z1642 80) 96),(R (R u114 Z2590 114) u116 116),Z3611⟩,⟨Z959,(R Z1868 u116 116),Z2851,Z3860⟩,⟨(R u21 Z1142 21),Z2034,Z3090,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1470,Z2335,Z3417⟩,⟨⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z4156,(R (R (R Z666 u69 69) u78 78) u79 79),(R (R (R Z666 u69 69) u78 78) u79 79)⟩,Z1723,(R u52 Z2652 52),Z3663⟩,⟨(R u52 Z993 52),(R u101 (R Z1904 u69 69) 101),(R Z2907 u116 116),Z3883⟩,⟨Z1215,(R u121 Z2096 121),(R u121 Z3143 121),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3996,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u96 Z1226 96),Z2117,Z3178⟩,⟨⟨(R u65 Z434 65),Z4083,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1488 85),Z2344,Z3456⟩,⟨⟨Z681,Z4161,Z681,Z681⟩,(R u114 Z1752 114),(R u52 Z2657 52),Z3689⟩,⟨Z1010,(R u37 Z1909 37),(R u57 Z2924 57),(R Z3899 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1305,(R (R Z2191 u44 44) u59 59),Z3211⟩,⟨⟨Z478,Z4102,Z478,Z478⟩,Z1533,Z2389,Z3522⟩,⟨(R u21 (R u1 Z849 1) 21),Z1797,Z2768,Z3737⟩,⟨(R u85 Z1064 85),(R u37 Z1959 37),(R u121 Z2942 121),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4033,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1342,Z2251,(R u96 Z3294 96)⟩,⟨⟨Z529,Z4120,Z529,Z529⟩,(R u96 Z1580 96),(R (R Z2457 u16 16) u44 44),Z3586⟩,⟨Z926,(R Z1840 u44 44),Z2823,Z3820⟩,⟨(R u85 Z1107 85),Z2011,(R u121 Z3028 121),(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4052,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1396,(R u101 Z2310 101),Z3327⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4138 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R u96 (R Z1654 u92 92) 96),(R u52 Z2600 52),Z3635⟩,⟨Z971,(R u37 Z1879 37),Z2858,Z3866⟩,⟨(R u85 Z1157 85),(R (R Z2061 u72 72) u112 112),(R (R Z3103 u92 92) u116 116),(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4000 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1242 57),(R Z2142 u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4089,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1500,Z2361,Z3488⟩,⟨⟨(R Z695 u16 16),Z4165,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u114 Z1757 114),(R u52 Z2667 52),Z3707⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1913 37),(R u121 Z2930 121),(R Z3904 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1313 u58 58),Z2197,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z488 76),Z4107,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1544,Z2394,Z3563⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,(R u114 Z2792 114),Z3758⟩,⟨(R u85 Z1069 85),(R u37 Z1970 37),(R u121 Z2973 121),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1364 u59 59),(R u76 Z2258 76),Z3301⟩,⟨⟨(R Z533 u12 12),(R Z4124 u112 112),(R Z533 u12 12),(R Z533 u12 12)⟩,(R u96 Z1588 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3601⟩,⟨Z930,Z1853,Z2838,Z3830⟩,⟨Z1128,Z2020,(R u121 Z3038 121),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z4056 u112 112),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,(R (R Z1415 u12 12) u32 32),(R u101 Z2317 101),Z3337⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4149,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,(R u37 (R u1 Z1677 1) 37),Z2639,Z3647⟩,⟨Z981,(R u101 Z1891 101),(R u52 Z2865 52),Z3875⟩,⟨(R u85 Z1170 85),(R u57 Z2067 57),(R u57 Z3111 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1268 121),Z2154,Z3199⟩,⟨⟨(R u65 Z450 65),Z4094,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1517,(R (R Z2379 u78 78) u112 112),Z3496⟩,⟨Z743,Z1770,(R u37 (R u21 Z2719 21) 37),Z3715⟩,⟨(R u21 Z1044 21),(R u101 Z1936 101),(R u121 Z2934 121),(R Z3908 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1331,Z2211,Z3258⟩,⟨⟨(R u76 Z500 76),Z4111,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1566,Z2408,Z3570⟩,⟨(R Z906 u50 50),Z1812,(R u114 Z2796 114),Z3763⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),(R u121 (R u114 Z2977 114) 121),(R Z3950 u78 78)⟩⟩,⟨⟨⟨Z160,Z4043,Z160,Z160⟩,Z1381,(R u76 Z2265 76),(R Z3311 u112 112)⟩,⟨⟨(R u76 Z546 76),Z4129,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u96 Z1636 96),(R u114 Z2586 114),Z3608⟩,⟨Z945,(R Z1865 u116 116),Z2842,Z3854⟩,⟨(R u21 Z1133 21),Z2028,Z3052,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),Z4061,(R (R (R Z348 u69 69) u72 72) u79 79),(R (R (R Z348 u69 69) u72 72) u79 79)⟩,(R u21 Z1449 21),Z2330,Z3408⟩,⟨⟨Z622,Z4153,Z622,Z622⟩,(R u101 (R u65 Z1703 65) 101),(R Z2644 u116 116),Z3656⟩,⟨Z985,(R u101 Z1896 101),Z2889,Z3880⟩,⟨Z1188,(R u57 Z2080 57),(R u121 Z3132 121),Z3985⟩⟩⟩,⟨⟨⟨⟨Z35,Z4011,Z35,Z35⟩,(R u121 Z1280 121),Z2167,Z3207⟩,⟨⟨Z466,Z4098,Z466,Z466⟩,(R Z1521 u32 32),Z2385,Z3515⟩,⟨Z830,Z1783,(R u101 (R u85 Z2745 85) 101),Z3721⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),(R u121 Z2938 121),(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1338 u92 92),Z2219,Z3262⟩,⟨⟨Z512,(R Z4115 u112 112),Z512,Z512⟩,Z1572,(R (R Z2431 u79 79) u112 112),Z3578⟩,⟨(R u114 Z922 114),Z1818,Z2806,Z3810⟩,⟨(R u21 Z1085 21),(R u101 Z1996 101),(R u121 (R u114 Z2981 114) 121),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4047,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1390 u92 92),(R u37 Z2287 37),Z3321⟩,⟨⟨Z558,(R Z4134 u112 112),Z558,Z558⟩,(R u96 (R u80 Z1646 80) 96),(R (R u114 Z2591 114) u116 116),Z3613⟩,⟨Z967,(R Z1869 u116 116),Z2852,Z3861⟩,⟨(R u21 Z1143 21),Z2043,(R Z3099 u116 116),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4079,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1475 85),Z2340,Z3424⟩,⟨⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z4157,(R (R (R Z668 u69 69) u78 78) u79 79),(R (R (R Z668 u69 69) u78 78) u79 79)⟩,Z1727,(R u52 Z2653 52),Z3665⟩,⟨(R u52 Z996 52),Z1905,(R Z2908 u116 116),Z3885⟩,⟨(R u96 Z1217 96),(R u121 Z2100 121),(R u121 Z3144 121),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3997,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1231 u72 72),(R (R Z2138 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4084,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1490 85),Z2345,Z3458⟩,⟨⟨Z688,Z4162,Z688,Z688⟩,Z1753,(R u52 Z2664 52),Z3694⟩,⟨Z1016,(R u37 Z1910 37),(R u57 Z2925 57),(R Z3900 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1310 u58 58),(R (R Z2193 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z479,Z4103,Z479,Z479⟩,(R u96 Z1537 96),Z2390,Z3524⟩,⟨(R u85 (R u65 Z862 65) 85),Z1799,(R Z2776 u50 50),Z3739⟩,⟨(R u85 Z1065 85),(R u37 Z1960 37),(R u121 Z2943 121),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1347,Z2252,Z3295⟩,⟨⟨Z530,Z4121,Z530,Z530⟩,(R u96 Z1583 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3587⟩,⟨(R u114 Z927 114),Z1846,Z2824,Z3821⟩,⟨(R u85 Z1109 85),Z2016,(R u121 Z3029 121),(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z258,Z4053,Z258,Z258⟩,Z1398,(R u101 Z2311 101),Z3328⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R Z4139 u112 112),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,Z1659,(R u52 Z2601 52),Z3639⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),Z2859,Z3868⟩,⟨(R u85 Z1159 85),(R (R Z2062 u72 72) u112 112),(R (R Z3104 u92 92) u116 116),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1248 57),(R (R Z2143 u44 44) u58 58),Z3193⟩,⟨⟨(R u65 Z446 65),Z4090,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1506,Z2372,Z3489⟩,⟨⟨(R Z697 u16 16),Z4166,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u114 Z1758 114),Z2700,Z3708⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1932 101),(R u121 Z2931 121),(R Z3905 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1314 u58 58),Z2201,(R Z3237 u59 59)⟩,⟨⟨(R u76 Z489 76),Z4108,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1551 u78 78),Z2399,Z3564⟩,⟨Z883,Z1809,Z2793,Z3759⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u121 (R u114 Z2974 114) 121),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1365 u59 59),(R u76 Z2259 76),(R u96 Z3303 96)⟩,⟨⟨(R Z534 u12 12),Z4126,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1592,(R Z2511 u50 50),Z3602⟩,⟨Z936,Z1855,Z2839,Z3833⟩,⟨Z1129,Z2022,(R u121 Z3039 121),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4058,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,(R (R Z1419 u12 12) u32 32),(R u101 Z2320 101),Z3339⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4150,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2641 u116 116),Z3651⟩,⟨Z982,(R u101 Z1892 101),(R u52 Z2871 52),Z3876⟩,⟨(R u85 Z1171 85),(R u57 Z2070 57),(R u57 Z3112 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1271 121),Z2164,Z3204⟩,⟨⟨Z455,Z4095,Z455,Z455⟩,Z1518,(R (R Z2381 u78 78) u112 112),Z3500⟩,⟨(R Z747 u16 16),Z1773,(R u37 (R u21 Z2720 21) 37),Z3716⟩,⟨(R u21 Z1045 21),(R u101 Z1937 101),(R u121 Z2935 121),(R (R Z3909 u72 72) u112 112)⟩⟩,⟨⟨⟨Z87,(R Z4025 u112 112),Z87,Z87⟩,(R Z1335 u92 92),Z2214,Z3259⟩,⟨⟨(R u76 Z501 76),Z4112,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1569,Z2420,Z3572⟩,⟨(R Z908 u50 50),Z1813,(R u114 Z2797 114),Z3764⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),(R u121 Z2978 121),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4044,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1384,(R u76 Z2269 76),Z3317⟩,⟨⟨(R u76 Z547 76),Z4130,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 (R u80 Z1640 80) 96),(R (R u114 Z2588 114) u116 116),Z3609⟩,⟨Z954,Z1866,Z2849,Z3858⟩,⟨(R u21 Z1140 21),Z2029,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R Z374 u16 16),Z4062,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u21 Z1452 21),Z2332,Z3412⟩,⟨⟨(R Z639 u5 5),Z4154,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2645 u116 116),Z3658⟩,⟨Z988,(R u101 Z1898 101),Z2900,Z3881⟩,⟨Z1194,Z2086,(R u121 Z3137 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1288,Z2168,Z3208⟩,⟨⟨Z469,Z4099,Z469,Z469⟩,(R Z1524 u32 32),Z2386,Z3517⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R u101 (R u85 Z2746 85) 101),Z3722⟩,⟨(R u85 Z1060 85),(R u101 Z1941 101),(R u121 Z2939 121),(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1339,Z2220,Z3263⟩,⟨⟨Z524,Z4117,Z524,Z524⟩,Z1573,(R (R Z2432 u79 79) u112 112),Z3579⟩,⟨Z923,(R u52 Z1821 52),Z2811,Z3814⟩,⟨(R u85 Z1103 85),(R u101 Z1997 101),(R u121 Z2982 121),(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4048,(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1391 u92 92),Z2299,Z3322⟩,⟨⟨(R Z564 u79 79),(R Z4135 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u96 Z1647 96),(R u114 Z2592 114),Z3620⟩,⟨Z968,(R Z1870 u116 116),Z2853,Z3862⟩,⟨(R u21 Z1144 21),Z2049,(R (R Z3100 u92 92) u116 116),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4080,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1481 85),Z2341,Z3427⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4158,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R Z1735 u50 50),(R u52 Z2654 52),Z3668⟩,⟨(R u52 Z1002 52),(R u37 Z1906 37),Z2909,Z3886⟩,⟨(R u96 Z1219 96),(R u121 Z2102 121),(R u121 Z3150 121),Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
