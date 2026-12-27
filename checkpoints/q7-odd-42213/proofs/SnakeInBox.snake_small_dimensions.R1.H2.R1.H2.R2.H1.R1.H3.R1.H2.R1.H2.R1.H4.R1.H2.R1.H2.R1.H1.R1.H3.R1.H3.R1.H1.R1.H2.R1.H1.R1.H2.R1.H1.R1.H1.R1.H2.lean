import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14227767326) (lf 155653) (lf 155653)) (lf 16040452239) (lf 102762974726248130400518164) (lf 2040024)) (node (node (lf 42333143965709) (lf 13423370312) (lf 42333143965709) (lf 42333143965709)) (lf 66524279136297) (lf 8389369941) (lf 3178761)) (node (node (lf 1237129) (lf 17046683755) (lf 1237129) (lf 1237129)) (lf 55530236715013) (lf 62129454243881) (lf 3342661)) (node (lf 1035927981531652230) (lf 5436448837) (lf 140203773452463) (lf 3506547))) (node (node (node (lf 4630814725) (lf 819235) (lf 4630814725) (lf 4630814725)) (lf 3691421747) (lf 103367511432038389123694614) (lf 114852565098911132447113276)) (node (node (lf 44533509398537) (lf 17046683715) (lf 44533509398537) (lf 44533509398537)) (lf 33539064504349) (lf 8523604055) (lf 3490079)) (node (lf 10478164998020038606868) (lf 56630687899719) (lf 132506789404841) (lf 3391829)) (node (lf 8560081976655523119240) (lf 1695823) (lf 1085498367919587504) (lf 3441021))) (node (node (node (lf 4764917767) (lf 11275165736) (lf 4764917767) (lf 4764917767)) (lf 31339638464533) (lf 66526426882121) (lf 140204511707326)) (node (node (lf 46731190509573) (lf 15772319828) (lf 46731190509573) (lf 46731190509573)) (lf 34638576148511) (lf 761945) (lf 3260715)) (node (lf 55528894341157) (lf 8486466157489772093634) (lf 1941739) (lf 3440993)) (node (lf 4094009381) (lf 5436465225) (lf 2056419) (lf 14227767312))) (node (node (node (lf 40134925950983) (lf 136351522422836) (lf 40134925950983) (lf 40134925950983)) (lf 34638307581975) (lf 6376104027) (lf 3187075)) (node (node (lf 30238650327047) (lf 16107044964) (lf 30238650327047) (lf 30238650327047)) (lf 1548465) (lf 108203214782563847118569510) (lf 3408183)) (node (lf 56628540203047) (lf 8560262138234951729288) (lf 1135037413930401964) (lf 3457383)) (node (lf 7449485359) (lf 6107619411) (lf 7852433461) (lf 14227767324)))) (node (node (node (node (lf 1204357) (lf 876574) (lf 1204357) (lf 1204357)) (lf 26941055115281) (lf 990910679573217476) (lf 8389615675)) (node (node (lf 13691363460) (lf 14362894422) (lf 13691363460) (lf 13691363460)) (lf 4228358203) (lf 68725718556749) (lf 3178773)) (node (node (lf 1777801) (lf 139654083887216) (lf 1777801) (lf 1777801)) (lf 97926090784102505085681668) (lf 66528037642341) (lf 3375433)) (node (lf 89464347826477860678582308) (lf 7315628109) (lf 1974385) (lf 3408249))) (node (node (node (lf 13221568645) (lf 16643981347) (lf 13221568645) (lf 13221568645)) (lf 3691405331) (lf 122609976533143) (lf 139105000063164)) (node (node (lf 1812127763) (lf 13422592072) (lf 1812127763) (lf 1812127763)) (lf 68723570810909) (lf 52232909938719) (lf 3309861)) (node (lf 10551960982613777399822) (lf 56630151012359) (lf 136905372803273) (lf 3539285)) (node (lf 483373) (lf 7449731143) (lf 958563) (lf 3441023))) (node (node (node (lf 11208302727) (lf 138549740404776) (lf 11208302727) (lf 11208302727)) (lf 93091568025198314593337364) (lf 8120901705) (lf 8523849849)) (node (node (lf 12147925139) (lf 139652204838996) (lf 12147925139) (lf 12147925139)) (lf 69823216672815) (lf 128658297348290) (lf 3522861)) (node (lf 95119098552453) (lf 1646665) (lf 1941613) (lf 3539297)) (node (lf 11879686309) (lf 5436416017) (lf 1859763) (lf 16107044880))) (node (node (node (lf 40134926016521) (lf 13087719478) (lf 40134926016521) (lf 40134926016521)) (lf 93696104703966975552176150) (lf 14967087323) (lf 3260675)) (node (node (lf 10256632915856606773254) (lf 15435915366) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 581699) (lf 1071984270166999238) (lf 3211577)) (node (lf 100617059377319) (lf 12175328519692063703106) (lf 62129856897071) (lf 3195245)) (node (lf 4228243471) (lf 14698586323) (lf 8121147447) (lf 876572)))) (node (node (node (node (lf 1597587) (lf 17046683678) (lf 1597587) (lf 1597587)) (lf 132503030849705) (lf 990910679573102740) (lf 114248139091603012690067514)) (node (node (lf 17043571204103) (lf 15436636262) (lf 17043571204103) (lf 17043571204103)) (lf 8254873627) (lf 121510666338508) (lf 3162395)) (node (lf 50029859676187) (lf 117111478853765) (lf 66527500738601) (lf 3490121)) (node (lf 89464347826477860678565896) (lf 15906513101) (lf 7584194609) (lf 3506553))) (node (node (node (lf 13221666949) (lf 100066832859176) (lf 13221666949) (lf 13221666949)) (lf 12148170899) (lf 999917878962077846) (lf 2089087)) (node (node (lf 12013707411) (lf 131954818023496) (lf 12013707411) (lf 12013707411)) (lf 16980091067) (lf 140202699612375) (lf 3309863)) (node (lf 417827) (lf 118211393167559) (lf 1117024664621465800) (lf 3473751)) (node (lf 1532077) (lf 16040730831) (lf 974899) (lf 3211649))) (node (node (node (lf 13355835527) (lf 13087703092) (lf 13355835527) (lf 13355835527)) (lf 103915996995749) (lf 136903762043081) (lf 1040505)) (node (node (lf 14295408773) (lf 15772336214) (lf 14295408773) (lf 14295408773)) (lf 12819292335) (lf 107598678058756990325784612) (lf 3309875)) (node (lf 98967322140804) (lf 99135164195684672269221896) (lf 68726792429613) (lf 3391845)) (node (lf 15906218149) (lf 132505178595529) (lf 8121131109) (lf 245788))) (node (node (node (lf 110512261111943) (lf 12214632502) (lf 110512261111943) (lf 110512261111943)) (lf 100617327796375) (lf 14967070931) (lf 3375365)) (node (node (lf 12282159239) (lf 138553901154406) (lf 12282159239) (lf 12282159239)) (lf 1630403) (lf 1071983720075411622) (lf 3244349)) (node (lf 127005875314855) (lf 1925325) (lf 110621361578709332567638062) (lf 3211631)) (node (lf 11879702695) (lf 1744981) (lf 7986798679) (lf 17046683676)))) (node (node (node (node (lf 4630585349) (lf 1597475) (lf 4630585349) (lf 4630585349)) (lf 16174686381) (lf 103366625961301253300994070) (lf 17114816731)) (node (node (lf 113811198697607) (lf 16643981379) (lf 113811198697607) (lf 113811198697607)) (lf 12685107355) (lf 1826911) (lf 3490077)) (node (lf 14631002258) (lf 954875284410613892) (lf 62129453998121) (lf 3293515)) (node (lf 128104984289445) (lf 13758931085) (lf 132507192074449) (lf 3309947))) (node (node (node (lf 1543577607) (lf 116559507521576) (lf 1543577607) (lf 1543577607)) (lf 1482805) (lf 48934106603593) (lf 140204578824415)) (node (node (lf 29139004465171) (lf 117661971955796) (lf 29139004465171) (lf 29139004465171)) (lf 16980091053) (lf 139652943790286) (lf 3522857)) (node (lf 55528357437477) (lf 127007083520135) (lf 893035) (lf 3391835)) (node (lf 128655344124076) (lf 13893165199) (lf 811091) (lf 12080021520))) (node (node (node (lf 7305658333200028598407) (lf 12080414772) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 99517749035156) (lf 14564368585) (lf 1024113)) (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 140200551833775) (lf 56631493189671) (lf 3473717)) (node (lf 56628003282983) (lf 119311039013063) (lf 139104396091565) (lf 3539301)) (node (lf 1433647) (lf 1728595) (lf 8389566549) (lf 12214255644))) (node (node (node (lf 13490266249) (lf 136351656640566) (lf 13490266249) (lf 13490266249)) (lf 100617260679318) (lf 6241869909) (lf 3522821)) (node (node (lf 118209782145159) (lf 16643981419) (lf 118209782145159) (lf 118209782145159)) (lf 46734412161093) (lf 57731273498697) (lf 3547567)) (node (lf 127005875298439) (lf 1794243) (lf 140203907735759) (lf 3457393)) (node (lf 11745419407) (lf 102762089264516544363790356) (lf 8121032793) (lf 12214255646))))) (node (node (node (node (node (lf 155655) (lf 14362001438) (lf 155655) (lf 155655)) (lf 8781505959783715618958) (lf 121510599237829) (lf 16712007896)) (node (node (lf 24740957888517) (lf 14227767363) (lf 24740957888517) (lf 24740957888517)) (lf 66524279119913) (lf 6241820701) (lf 3178765)) (node (node (lf 1777815) (lf 17047576702) (lf 1777815) (lf 1777815)) (lf 55531042086981) (lf 66527500755017) (lf 3211591)) (node (lf 1384489) (lf 6241755205) (lf 140203773255855) (lf 3539315))) (node (node (node (lf 78582687194285503361908741) (lf 15435874339) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3959857203) (lf 122610110881943) (lf 139105067180221)) (node (node (lf 10035389090457605750792) (lf 17047249022) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 68723570860085) (lf 6376054815) (lf 3522847)) (node (lf 10478164998020038606860) (lf 47833655336967) (lf 136904835915977) (lf 3424597)) (node (lf 1044928033423917192) (lf 5436465223) (lf 1085498367919390896) (lf 3359103))) (node (node (node (lf 4765048839) (lf 15771959336) (lf 4765048839) (lf 4765048839)) (lf 33538661720085) (lf 5973385289) (lf 140204511576254)) (node (node (lf 46732801187861) (lf 131955623329876) (lf 46732801187861) (lf 46732801187861)) (lf 69823216705591) (lf 1585318752055656528) (lf 3309867)) (node (lf 55528894275589) (lf 7896134315035445444742) (lf 1958123) (lf 3473761)) (node (lf 7315365933) (lf 5436448841) (lf 2056403) (lf 14362001424))) (node (node (node (lf 22541129293829) (lf 138550545711156) (lf 22541129293829) (lf 22541129293829)) (lf 93694038668630720082395158) (lf 8255152219) (lf 3195139)) (node (node (lf 47830836371463) (lf 16643981412) (lf 47830836371463) (lf 47830836371463)) (lf 12752224432) (lf 131407277777095) (lf 3473719)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 1957999) (lf 3506535)) (node (lf 4228243495) (lf 5839151123) (lf 8523817079) (lf 14362001436)))) (node (node (node (node (lf 1597573) (lf 16107044894) (lf 1597573) (lf 1597573)) (lf 62125695639569) (lf 990910679573217428) (lf 8523833435)) (node (node (lf 13691617421) (lf 819267) (lf 13691617421) (lf 13691617421)) (lf 8254890043) (lf 68725718556701) (lf 3162391)) (node (node (lf 118757323341960) (lf 138555109113976) (lf 118757323341960) (lf 118757323341960)) (lf 97926681079912863791333380) (lf 62129454227529) (lf 3408201)) (node (lf 89464347790445215167578120) (lf 7315496973) (lf 7584211053) (lf 3424633))) (node (node (node (lf 10000375941) (lf 16912449571) (lf 10000375941) (lf 10000375941)) (lf 92484965266054652776169490) (lf 999917878962176198) (lf 139104999932092)) (node (node (lf 3422740499) (lf 126457259802696) (lf 3422740499) (lf 3422740499)) (lf 11658900734477227884572) (lf 69825364418639) (lf 3162407)) (node (lf 10551960982613777367054) (lf 56630687883271) (lf 136905372803241) (lf 3359063)) (node (lf 876603) (lf 5302181903) (lf 958547) (lf 3506559))) (node (node (node (lf 13355786375) (lf 139649252048936) (lf 13355786375) (lf 13355786375)) (lf 93091568007182266614972436) (lf 119311441764553) (lf 8523849841)) (node (node (lf 14295408787) (lf 14362116182) (lf 14295408787) (lf 14295408787)) (lf 69823216672799) (lf 57731139018789) (lf 3440943)) (node (lf 99517145063557) (lf 44535120453701) (lf 68727060930661) (lf 3309923)) (node (lf 15906250925) (lf 62127843385361) (lf 1728691) (lf 16643981328))) (node (node (node (lf 9740205138888510980100) (lf 109963377180726) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 93696104730989123407757334) (lf 14832853203) (lf 3293443)) (node (node (lf 10256777031044682629126) (lf 15772467302) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 680003) (lf 1071984270166999206) (lf 3277113)) (node (lf 96218610196615) (lf 1695949) (lf 69826438291535) (lf 3244397)) (node (lf 7449600047) (lf 14295916691) (lf 8523800679) (lf 16107044892)))) (node (node (node (node (lf 106662426886276) (lf 11274616867) (lf 106662426886276) (lf 106662426886276)) (lf 16174686383) (lf 1761367) (lf 17114833147)) (node (node (lf 25840603766799) (lf 1925187) (lf 25840603766799) (lf 25840603766799)) (lf 94905178124558541550665754) (lf 138553297944788) (lf 3244315)) (node (lf 10404368998033204142098) (lf 117111747289221) (lf 57731139051561) (lf 3162443)) (node (lf 97318121824421) (lf 14027432077) (lf 111225344864161882050265136) (lf 3539321))) (node (node (node (lf 13221798021) (lf 11274838056) (lf 13221798021) (lf 13221798021)) (lf 12550856883) (lf 999917328870719638) (lf 8523833455)) (node (node (lf 10403111059) (lf 136352864600136) (lf 10403111059) (lf 10403111059)) (lf 139100906021045) (lf 140202699579599) (lf 3375401)) (node (lf 811043) (lf 127007486189767) (lf 1117024664621465768) (lf 3490135)) (node (lf 1925293) (lf 14027448463) (lf 1007715) (lf 229392))) (node (node (node (lf 11208417415) (lf 109963242962996) (lf 11208417415) (lf 11208417415)) (lf 99517816152213) (lf 14564384969) (lf 1040497)) (node (node (lf 14295670933) (lf 131955757547606) (lf 14295670933) (lf 14295670933)) (lf 17114325175) (lf 107598678076773038304034852) (lf 3375413)) (node (lf 98967590576260) (lf 99135754527523827993837576) (lf 110016824881924623630434348) (lf 3424613)) (node (lf 12684992653) (lf 132505178579145) (lf 8121131093) (lf 286748))) (node (node (node (lf 11342520453) (lf 126456051843126) (lf 11342520453) (lf 11342520453)) (lf 105015642742935) (lf 16846151899) (lf 3416479)) (node (node (lf 14429642887) (lf 139653412798566) (lf 14429642887) (lf 14429642887)) (lf 1728707) (lf 1908841) (lf 3277117)) (node (lf 127004935774343) (lf 1695939) (lf 140203907735783) (lf 3244399)) (node (lf 12819243183) (lf 51132995624981) (lf 7986798647) (lf 286750)))) (node (node (node (node (lf 2483134469) (lf 13422362659) (lf 2483134469) (lf 2483134469)) (lf 16174686377) (lf 103367511432038939215151126) (lf 17114816699)) (node (node (lf 13825597574) (lf 16644595832) (lf 13825597574) (lf 13825597574)) (lf 12819325107) (lf 6376087639) (lf 3522845)) (node (lf 14631256219) (lf 1630279) (lf 66527500509225) (lf 3342667)) (node (lf 128104447385737) (lf 15906611405) (lf 132507192074417) (lf 3342715))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 33538661834789) (lf 66526426882133) (lf 140204578693311)) (node (node (lf 46731190509587) (lf 14227898452) (lf 46731190509587) (lf 46731190509587)) (lf 139100905971885) (lf 139652943757518) (lf 3162411)) (node (lf 29139809902597) (lf 127008023109831) (lf 909419) (lf 3318163)) (node (lf 1417261) (lf 16040845519) (lf 811059) (lf 12214255632))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 103366241058964) (lf 16711885013) (lf 991345)) (node (node (lf 30238650327059) (lf 15435874404) (lf 30238650327059) (lf 30238650327059)) (lf 1144019321196298414) (lf 108203214782563847118798918) (lf 3506485)) (node (lf 30239321546759) (lf 8560262142083443769540) (lf 132507057627309) (lf 3359079)) (node (lf 3288719399) (lf 5839167571) (lf 8389566517) (lf 548892))) (node (node (node (lf 900812293645844612) (lf 138550679928886) (lf 900812293645844612) (lf 900812293645844612)) (lf 104465886920854) (lf 6241869853) (lf 3547567)) (node (node (lf 963870385950048390) (lf 16644923512) (lf 963870385950048390) (lf 963870385950048390)) (lf 55530505183301) (lf 57731273498665) (lf 3178821)) (node (lf 819750800968704134) (lf 1925339) (lf 140203907735727) (lf 3482023)) (node (lf 16040452263) (lf 102762974726248130400632852) (lf 8120901689) (lf 548894))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 819230) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 119311307415701) (lf 2056315)) (node (node (lf 9887797121270329483268) (lf 14228676692) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1405154423445291048) (lf 6241755165) (lf 3326223)) (node (node (lf 1220745) (lf 136355548954736) (lf 1220745) (lf 1220745)) (lf 55530505150469) (lf 66527500754985) (lf 3227975)) (node (lf 26940786663461) (lf 7315497029) (lf 8855513644349823500462) (lf 3252619))) (node (node (node (lf 10000343173) (lf 1925155) (lf 10000343173) (lf 10000343173)) (lf 3557187603) (lf 122609976631495) (lf 139104127525053)) (node (node (lf 1204243) (lf 116561655005256) (lf 1204243) (lf 1204243)) (lf 33538661785629) (lf 8523603999) (lf 3178789)) (node (lf 10478164998020038557708) (lf 56629748359175) (lf 136904835915945) (lf 3473749)) (node (lf 1044931881915957384) (lf 7449747535) (lf 1085498367650955440) (lf 3383707))) (node (node (node (lf 79187223900077411688054791) (lf 131952670539816) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 93089501971846011145191444) (lf 8120901717) (lf 140203706269886)) (node (node (lf 46732801122309) (lf 136353669906516) (lf 46732801122309) (lf 46732801122309)) (lf 69823216705567) (lf 6913040483) (lf 3326251)) (node (lf 88255274378863047984037892) (lf 8486430125394151096454) (lf 1925347) (lf 3490145)) (node (lf 7315234829) (lf 5436448785) (lf 2056371) (lf 15435874320))) (node (node (node (lf 40133315338245) (lf 139650057355316) (lf 40133315338245) (lf 40133315338245)) (lf 93696104730989123407855654) (lf 8255168603) (lf 3227907)) (node (node (lf 47832447049751) (lf 16912449636) (lf 47832447049751) (lf 47832447049751)) (lf 1597507) (lf 131407277777063) (lf 3506487)) (node (lf 88858040197222780681601030) (lf 8560262142083443753096) (lf 69826572574823) (lf 3539303)) (node (lf 3154436111) (lf 6107586579) (lf 8121147495) (lf 819228)))) (node (node (node (node (lf 1204359) (lf 16643981342) (lf 1204359) (lf 1204359)) (lf 11216124826914795126800) (lf 972894631594852500) (lf 8523833403)) (node (node (lf 112161729912964) (lf 1597540) (lf 112161729912964) (lf 112161729912964)) (lf 8254906427) (lf 139103053766869) (lf 3211543)) (node (node (lf 17044376608787) (lf 139654620758136) (lf 17044376608787) (lf 17044376608787)) (lf 117111747322053) (lf 62129454227497) (lf 3424585)) (node (lf 89464347826474012186542088) (lf 14027432133) (lf 62129856946225) (lf 3449251))) (node (node (node (lf 13221601413) (lf 17046683683) (lf 13221601413) (lf 13221601413)) (lf 12282405043) (lf 999917878962176150) (lf 1139548160517701820)) (node (node (lf 10134659219) (lf 13422649416) (lf 10134659219) (lf 10134659219)) (lf 11658900734476825231388) (lf 52232641437727) (lf 3211559)) (node (lf 303139) (lf 98530627489893313900199942) (lf 132506789159081) (lf 3408215)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 958515) (lf 3539327))) (node (node (node (lf 10134610055) (lf 100067638165556) (lf 10134610055) (lf 10134610055)) (lf 93091568025196665124454420) (lf 136903762043093) (lf 1040509)) (node (node (lf 117110136283283) (lf 126458199326806) (lf 117110136283283) (lf 117110136283283)) (lf 12819325111) (lf 107598678076773038304280644) (lf 3178801)) (node (lf 99517413499013) (lf 40136939708425) (lf 62129722662989) (lf 3342691)) (node (lf 12684992677) (lf 7583965201) (lf 137454121795762) (lf 16912449552))) (node (node (node (lf 11342520455) (lf 116560447045686) (lf 11342520455) (lf 11342520455)) (lf 93696104730988573316399126) (lf 16846135515) (lf 3326211)) (node (node (lf 12282159251) (lf 131956831289446) (lf 12282159251) (lf 12282159251)) (lf 811075) (lf 1044962122311188646) (lf 3359035)) (node (lf 127005338443943) (lf 1679555) (lf 69826438291503) (lf 3342701)) (node (lf 7449468943) (lf 14698602707) (lf 8523800663) (lf 16643981340)))) (node (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (lf 11879686313) (lf 48934106488855) (lf 16980599003)) (node (node (lf 43432789811215) (lf 16107044931) (lf 43432789811215) (lf 43432789811215)) (lf 12819341499) (lf 138553297944780) (lf 3391773)) (node (lf 10404369013426366930962) (lf 918844288368394372) (lf 66528037642313) (lf 3195211)) (node (lf 92919941079177) (lf 14832738501) (lf 132507192107241) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 13087604776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282388627) (lf 1777753) (lf 8523735103)) (node (node (lf 7748434236364146507923) (lf 138551887888456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058221) (lf 122610177982670) (lf 3408169)) (node (lf 1351717) (lf 127008023060679) (lf 1080992019110232232) (lf 3539287)) (node (lf 1532079) (lf 14966972615) (lf 1007699) (lf 245776))) (node (node (node (lf 13355901063) (lf 116560312827956) (lf 13355901063) (lf 13355901063)) (lf 103366241173668) (lf 16711885015) (lf 8389599345)) (node (node (lf 117110136283269) (lf 136353804124246) (lf 117110136283269) (lf 117110136283269)) (lf 17114325167) (lf 1892455) (lf 3391797)) (node (lf 1368103) (lf 99135754527527676485877768) (lf 110016824868412175078228012) (lf 3457381)) (node (lf 15906349229) (lf 114912791199944) (lf 8121131061) (lf 11274616860))) (node (node (node (lf 13490004101) (lf 12214689846) (lf 13490004101) (lf 13490004101)) (lf 104465887019174) (lf 9224371956933029675162) (lf 3482023)) (node (node (lf 14429905047) (lf 16107044971) (lf 14429905047) (lf 14429905047)) (lf 1859779) (lf 62129454243941) (lf 3326269)) (node (lf 100617059360903) (lf 1794255) (lf 132507192058063) (lf 3285391)) (node (lf 16040468655) (lf 51132995510293) (lf 7986667575) (lf 11274616862)))) (node (node (node (node (lf 2483200005) (lf 14227767331) (lf 2483200005) (lf 2483200005)) (lf 1080961229026328744) (lf 103367511405016791359471638) (lf 2072701)) (node (node (lf 113261375774854) (lf 16912449603) (lf 113261375774854) (lf 113261375774854)) (lf 9224227824150620029082) (lf 6376087583) (lf 3359007)) (node (lf 33537051025429) (lf 47834058006599) (lf 136905372803303) (lf 3342673)) (node (lf 792726454291169416) (lf 14832738445) (lf 132507191877809) (lf 3391869))) (node (node (node (lf 4764852231) (lf 11275108392) (lf 4764852231) (lf 4764852231)) (lf 29140480991253) (lf 5973401673) (lf 140203773386943)) (node (node (lf 46732801122323) (lf 126458065109076) (lf 46732801122323) (lf 46732801122323)) (lf 1135011022429913260) (lf 6376104017) (lf 3195179)) (node (lf 55528894308389) (lf 127007486173319) (lf 876643) (lf 3375457)) (node (lf 4094042157) (lf 14966972559) (lf 679987) (lf 1597456))) (node (node (node (lf 22541129293831) (lf 12080472116) (lf 22541129293831) (lf 22541129293831)) (lf 1499191) (lf 16711885001) (lf 1729451534465302640)) (node (node (lf 47830836371475) (lf 876644) (lf 47830836371475) (lf 47830836371475)) (lf 1564861) (lf 108203214782563847118798886) (lf 3522869)) (node (lf 56628540153895) (lf 7969930299079227113608) (lf 139104127393965) (lf 3408231)) (node (lf 4228259887) (lf 6107603027) (lf 7852564565) (lf 1597468))) (node (node (node (lf 15944059559941) (lf 139650191573046) (lf 15944059559941) (lf 15944059559941)) (lf 31339772813353) (lf 68725718605909) (lf 3383707)) (node (node (lf 1237141) (lf 16912449643) (lf 1237141) (lf 1237141)) (lf 55531042054213) (lf 66528037642343) (lf 3227973)) (node (lf 1035923583082487942) (lf 1053962173398220994) (lf 132507191861423) (lf 3359091)) (node (lf 12819226767) (lf 102762974708232082422267924) (lf 113643491687329514818043960) (lf 1597470))))) (node (node (node (node (node (lf 1106053) (lf 15435874334) (lf 1106053) (lf 1106053)) (lf 26941189333009) (lf 121510330671253) (lf 8389615707)) (node (node (lf 11543879812) (lf 14362001475) (lf 11543879812) (lf 11543879812)) (lf 1531963) (lf 8389369885) (lf 3522833)) (node (node (lf 1777813) (lf 138554572243056) (lf 1777813) (lf 1777813)) (lf 55531042021381) (lf 57731273269289) (lf 3342663)) (node (lf 22542605918217) (lf 5167947789) (lf 9372022478413690945710) (lf 3375481))) (node (node (node (lf 11074084997) (lf 16107044899) (lf 11074084997) (lf 11074084997)) (lf 3959873587) (lf 122609976631447) (lf 139105000063196)) (node (node (lf 1543675923) (lf 117661166649416) (lf 1543675923) (lf 1543675923)) (lf 68723570810925) (lf 69825364451415) (lf 3227941)) (node (lf 10551960982613777399830) (lf 56630687948871) (lf 128108608430249) (lf 3490133)) (node (lf 1044931881915941000) (lf 6375989319) (lf 1085497268139327664) (lf 3408255))) (node (node (node (lf 10134560903) (lf 136350717116456) (lf 10134560903) (lf 10134560903)) (lf 93091568025198314593337380) (lf 66526426865737) (lf 1148555359906676926)) (node (node (lf 10182836931262867980292) (lf 138552693194836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 34638307647519) (lf 106993846205060452603936802) (lf 3391789)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 2056427) (lf 3514795)) (node (lf 90673421238059478307602444) (lf 7583965257) (lf 1859795) (lf 1925136))) (node (node (node (lf 40134925950981) (lf 12214362166) (lf 40134925950981) (lf 40134925950981)) (lf 93696104730989123407855638) (lf 104576584825608357357961242) (lf 3252619)) (node (node (lf 47832446984199) (lf 17046683748) (lf 47832446984199) (lf 47832446984199)) (lf 565315) (lf 131407143297191) (lf 3522871)) (node (lf 88859811120685952352403462) (lf 745551) (lf 62129856897103) (lf 3178861)) (node (lf 7449468967) (lf 14430150867) (lf 8121147479) (lf 15435874332)))) (node (node (node (node (lf 1597575) (lf 16912449566) (lf 1597575) (lf 1597575)) (lf 11879702697) (lf 990909030104334484) (lf 8255135803)) (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 3959840795) (lf 139103053717709) (lf 3277079)) (node (node (lf 32437673631771) (lf 139654889193596) (lf 32437673631771) (lf 32437673631771)) (lf 112713432342661) (lf 66527500738633) (lf 3457353)) (node (lf 89464347826477860678582280) (lf 14832771277) (lf 7584210993) (lf 3473785))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (lf 12550840499) (lf 972895731106496662) (lf 139104060407996)) (node (node (lf 10403094675) (lf 15772221512) (lf 10403094675) (lf 10403094675)) (lf 12685107381) (lf 69825364418591) (lf 3227943)) (node (lf 319523) (lf 98531217785703672605851654) (lf 136904835670185) (lf 3424599)) (node (lf 1433773) (lf 14966989007) (lf 974931) (lf 3178881))) (node (node (node (lf 11208351879) (lf 12080144436) (lf 11208351879) (lf 11208351879)) (lf 93091568025198314593222676) (lf 14564384981) (lf 8523817073)) (node (node (lf 12147925125) (lf 14362173526) (lf 12147925125) (lf 12147925125)) (lf 17114325179) (lf 107598678076773038304280612) (lf 3277107)) (node (lf 94569275629700) (lf 99135754527527676485877828) (lf 68726792429645) (lf 3375461)) (node (lf 11611185293) (lf 101553901283135817486237712) (lf 8389599349) (lf 17046683664))) (node (node (node (lf 13490004103) (lf 117659958689846) (lf 13490004103) (lf 13490004103)) (lf 105015642841255) (lf 14832853147) (lf 3350935)) (node (node (lf 14429642899) (lf 136354877866086) (lf 14429642899) (lf 14429642899)) (lf 1614019) (lf 1071984270166769830) (lf 3178813)) (node (lf 100616656707719) (lf 1794253) (lf 110620845065368920025317422) (lf 3162479)) (node (lf 91277957943850287122137102) (lf 14430134419) (lf 8523800631) (lf 16912449564)))) (node (node (node (node (lf 1409359877) (lf 12214255651) (lf 1409359877) (lf 1409359877)) (lf 132503030833321) (lf 103367511432038939215151174) (lf 16980598971)) (node (node (lf 9961593105863934074886) (lf 16107724912) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685107379) (lf 138553297895628) (lf 3440925)) (node (lf 12483518610) (lf 954873085387358340) (lf 66528037642281) (lf 3244363)) (node (lf 128104447402149) (lf 15906480325) (lf 132507192107185) (lf 3219847))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (lf 837769598330101906) (lf 5973401685) (lf 115457101795695841518534718)) (node (node (lf 1220629) (lf 139651399532616) (lf 1220629) (lf 1220629)) (lf 16980091061) (lf 139652943790294) (lf 3457321)) (node (lf 29140078370853) (lf 118210990497927) (lf 1117020816129196200) (lf 3359067)) (node (lf 1925295) (lf 16040714439) (lf 1007667) (lf 11274616848))) (node (node (node (lf 13356032135) (lf 117659824472116) (lf 13356032135) (lf 13356032135)) (lf 103366241173652) (lf 136903762026697) (lf 1024121)) (node (node (lf 954862087049461892) (lf 138552827412566) (lf 954862087049461892) (lf 954862087049461892)) (lf 140200551866551) (lf 57731273252903) (lf 3424565)) (node (lf 30239724216359) (lf 99135754527527676485861384) (lf 139104396091597) (lf 3506533)) (node (lf 8707709976289488437388) (lf 131955422773452) (lf 8389566565) (lf 12080021532))) (node (node (node (lf 110512261111941) (lf 131953610063926) (lf 110512261111941) (lf 110512261111941)) (lf 104465887019158) (lf 1810525) (lf 3514795)) (node (node (lf 118209782145171) (lf 16108052592) (lf 118209782145171) (lf 118209782145171)) (lf 1613893) (lf 66527500755045) (lf 3350935)) (node (lf 127005875364007) (lf 1925327) (lf 132507192058031) (lf 3342703)) (node (lf 12819226791) (lf 102762974726248130400632900) (lf 2039929) (lf 12080021534)))) (node (node (node (node (lf 4630683653) (lf 14362001443) (lf 4630683653) (lf 4630683653)) (lf 1466419) (lf 103367511432038939215052822) (lf 68727732019293)) (node (node (lf 13825851535) (lf 16913031292) (lf 13825851535) (lf 13825851535)) (lf 1548349) (lf 6376054863) (lf 3440927)) (node (lf 51129237069845) (lf 56630151028807) (lf 132506789404873) (lf 3375445)) (node (lf 1044931881915957412) (lf 8707854109071898083468) (lf 1085498367919587536) (lf 3416479))) (node (node (node (lf 2617434119) (lf 126455112319016) (lf 2617434119) (lf 2617434119)) (lf 33538930286629) (lf 8120901719) (lf 140204511707358)) (node (node (lf 29139004465157) (lf 14227955796) (lf 29139004465157) (lf 29139004465157)) (lf 1564735) (lf 778329) (lf 3244331)) (node (lf 55528088969221) (lf 127008023044231) (lf 1007723) (lf 3408225)) (node (lf 7315267629) (lf 1712209) (lf 111830139851395718072385586) (lf 13422362640))) (node (node (node (lf 40133315338247) (lf 131953475846196) (lf 40133315338247) (lf 40133315338247)) (lf 31339772698647) (lf 1794139) (lf 3162371)) (node (node (lf 47832446984211) (lf 1925220) (lf 47832446984211) (lf 47832446984211)) (lf 1564849) (lf 108203214755541699262988326) (lf 3359031)) (node (lf 56627600613383) (lf 8560226109437932765320) (lf 1080994218401956012) (lf 3424615)) (node (lf 3288719375) (lf 5704933395) (lf 7852564533) (lf 13422362652))) (node (node (node (lf 24740957921293) (lf 13422362691) (lf 24740957921293) (lf 24740957921293)) (lf 66524279136309) (lf 6241820749) (lf 3522823)) (node (node (lf 14563860629) (lf 16913358972) (lf 14563860629) (lf 14563860629)) (lf 46734143692805) (lf 62129454243913) (lf 3293509)) (node (lf 1035927981128999046) (lf 1679437) (lf 140203773452495) (lf 3391859)) (node (lf 16040583343) (lf 102762974726246480931749908) (lf 2040040) (lf 13422362654))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2292308c53f0c21 0x105a488c449088a 0x105a489c321087a 0x22e248ac327093e) (w 0x9da48bc445087e 0xf6c20d4919845a 0xb3c16a81b89237 0x247e3cf8750923b)) (q (w 0x106620f85af0831 0x1caa20fc4b30855 0x248e38489218f4a 0x249626f85bb04d1) (w 0x19d433b87610dca 0x57420c87310e66 0x19d62fa83210a0e 0x1e72493c7a50dbd))) (q (q (w 0x55c132479d8f3e 0x1afc0a281ad0592 0x199433086670d4a 0x1a962f780050cbe) (w 0x18fa494c5c909d5 0xc418a492b8b86 0x24b61f484090816 0x106a497c0af022d)) (q (w 0x99a498c5b10b7a 0x24d607289338442 0xfea49bc6130c4d 0x1e8a49cc3db0872) (w 0xc4420647a38f4a 0x131426d493b81aa 0x116c22e88a4927b 0x22cc22c88c4927f)))) (q (q (q (w 0x1e7c34a4941927e 0x250e309862a8d2b 0x1c7a4a2c0d30815 0x1a5a4a3c72b0f4a) (w 0x250a34bc6d70f1a 0x1e9439e46d7856e 0x252e4a383fc9293 0x1df633e877d0b7d)) (q (w 0x1cc24a6c33700b1 0x1b4a4a7c7610ef6 0x254e1328951924e 0x13424aac52f0c05) (w 0x1e7c39049578b72 0xfe44adc73f12b3 0x25761ed84370986 0x1caa4afc73d0985))) (q (q (w 0x258626189499292 0x9324b1c27f0495 0x1d1234bc1250d2e 0xcd421747458e8e) (w 0x1c8e3c6872292cb 0x10044adc95b0985 0x10224b3c5d3088a 0x184c3144969861a)) (q (w 0x25b619b843092d7 0x25be435845910d9 0x180a346c68d01d1 0x8540dc49718a52) (w 0x214c22e886092e7 0x230448e88c892eb 0x7a40f2826492ef 0x25e636f826483d3))))) (q (q (q (q (w 0x9124b1c22112c5 0x20ba122c24f0b5a 0x2312127c83901a6 0x18a24bdc86101a6) (w 0x34c085497d8b8a 0x19de33b869892ff 0x1a6643280d31191 0xda4361873b0e31)) (q (w 0x15ec0dc4981835a 0x5bc13c49838a86 0x261e1188256930b 0x4a4c4c21b05c5) (w 0xadc315498b866e 0xfe42d58400931b 0x6b433786c487f3 0x9fc4a989628803))) (q (q (w 0x1b543cf87888d8b 0x263e1f3840a92a7 0x26463f786d70fe1 0x17a436249938fae) (w 0x5bc13d46c58442 0x51c48e82e2932b 0x16ec2684997856e 0x266e2f6890c9333)) (q (w 0xd8a4cec6170371 0x6e24cfc361071a 0x1e7c36a49a18392 0x226e44d80128dab) (w 0x268e39387470db5 0x269e1fe89a58496 0x26a6229845d11a9 0x26a44598455114d)))) (q (q (q (w 0x1d543bd87249357 0x26be26883fd135b 0x6e24d8c16904f5 0x16f41ff49b385ae) (w 0x1d1c39349b5849a 0x26e62f089a6936f 0x69a4c5c2f11315 0x152431749bb8436)) (q (w 0x1e2e3c6878a937b 0x1d6a4dfc9590f11 0x270e3a789c18f4a 0x137a4e2c5cb04f1) (w 0x87c13c49c79386 0x1b0e36181ac9393 0x69a4e5c3b70b0d 0x51c0d349cd842e))) (q (q (w 0x85c2d349cf842a 0x1ff400949d18ab2 0x274e24381248ffb 0x69c4eac1d10b41) (w 0x10fc20c49d78a5a 0x14b410d81a493b3 0x27763c687a093b7 0x1c324efc5bd0491)) (q (w 0x27863a0870d8f1a 0x184c31f49e386aa 0x279e3c2866493cb 0x69a4f4c0050d7e) (w 0xaec0dc49eb83a2 0x279c38b49ed8566 0x91a4f3c369000a 0x1e1438b49ef8442)))))) (q (q (q (q (q (w 0x27ce116825893e3 0x17b44fac4a1082d 0x1c843cf870a93ef 0x9924fdc34f13f3) (w 0x19bc33649fd8442 0x19be11880b48cdb 0xda434187950e25 0xfdc2dc84cc8d07)) (q (w 0x19ce33987210ea2 0x1b943a8c7470e65 0x280609e818893ff 0x8cc0dc4a038a1a) (w 0x120c06183fa940b 0x144c2684a078bc2 0x17d420b4a09827a 0x156c1be4a0b87b6))) (q (q (w 0xbc42d285a1075a 0x16940e5859e941b 0x24d62fa8934941f 0x9a2508c61b0371) (w 0x1d1c3884a1393fe 0x28562a485a08e23 0x1e8250bc2fd07ed 0x199400247238e46)) (q (w 0x19f44bc46658cce 0xfe44fc83508ccf 0xfec4a389f486a3 0xb8a33ec3db0bda) (w 0x167a3d0c1f703e2 0x16f41fd497987aa 0xe442b049f58496 0x169250cc5a10b4a)))) (q (q (q (w 0xbf442c4a1b877e 0x9da50fc853143b 0xc5a510c177140a 0x8b412a43178066) (w 0x1ae633d86b89447 0x6e2373c67b0dcd 0x19ec36e4a2582da 0x1b764f481ac8cf7)) (q (w 0xd3a4f4c70b069d 0x1afc0d64a27878e 0x28a62dd82648d7f 0xda2515c51311c1) (w 0xabc0dc47178e2e 0x1de63bd8778945b 0x28be17e850b069d 0x1ad2518c91f0e15))) (q (q (w 0x73412b4a33923e 0x1c3e3bd870e946b 0x1efa51bc9f907f9 0x1251cc3c7079a) (w 0xfea32fc6610cbe 0x1ada330c7ef0906 0x284c20e46b78ef6 0x28462a38a109477)) (q (w 0x27da51ec6130c81 0x16c41314a3f87b6 0x884134426384d6 0x2906186836484d7) (w 0x290e09e85130319 0x212a348c7950d21 0x19f2522c83b0942 0x291e06185e10906))))) (q (q (q (q (w 0x1aca524c45d0c05 0x1b7e36f8a4b8f4a 0x10b251dc5f51475 0x7e404e4a4d87ce) (w 0x9b44ff841c813b 0x1c241a741f98bea 0x28b615a8a2c93ff 0x922527c64d1191)) (q (w 0x1ae40c44a5192a2 0x29561f3840c94a7 0x133a52bc7a50e9d 0x7e252cc24b0b76) (w 0x168252dc2cb01ca 0x18da52ec5a50722 0x24e252fc4db0b66 0x72412a4a618916))) (q (q (w 0x298e0e586290b8a 0x2602532c48b07f5 0x17fa533c10f0222 0x27e41ab4a698a3a) (w 0x1d4e4ee875293f3 0x277607b83ef085d 0x29ae48d894707f5 0x29b615b88ff1459)) (q (w 0x952537c0b704ad 0x29c60d8822f029e 0x9e2539c79f0eb9 0x260253ac05500ae) (w 0x137a2b6c56b0ada 0x7dc0be4a778b72 0x172c4e2827714f3 0x9dc53a8a7894f7)))) (q (q (q (w 0x29e607a842f04f2 0x10e449c89470839 0x24e61ed85f10642 0x1cc413685bd0841) (w 0x16dc13644218dc6 0x1dec3d486e30c6e 0x29f63af87610f1a 0x16ec3a3876309bd)) (q (w 0x122c4da47338e66 0x7e24dac0c30552 0x7e62f8841d0e66 0xb2c07284af0841) (w 0x1cce53e84dc8843 0x1c8e1ff87230c41 0x18a253ec9ad0999 0x1cc420b4a7f8a92))) (q (q (w 0x1d863bd87609503 0x1d6a390ca730e41 0x9f442c475b9496 0x24c5334a4b90e2) (w 0x24404986dc94e7 0x49c095810f021a 0x2a164a383f69507 0x26d639286d91369)) (q (w 0x2a1e0aa80d904f1 0x1042544c77b0ea9 0x14743014a8b88ee 0x18ac2e28256951b) (w 0xff423b80b7151f 0x29fc2694a9187ee 0x96c12b81350b8a 0x16ec36d824c94ff))))))) (q (q (q (q (q (q (w 0x1d543938a090e8e 0x122c061877b07ee 0x1c9e09e82fd136a 0x1e1a3aaca770839) (w 0xb340dc477b9242 0x2a5616982749527 0x96012802704b5 0x2a5e28d85051155)) (q (w 0x7dc139805302f5 0x2a6631488fe84e7 0x2a6e46983211161 0x1caa54ec22d1529) (w 0xbf420e84d114ae 0x268252bc4c50642 0x29943f649a183e6 0x243254fc5d9016e))) (q (q (w 0x34c2064aa18c96 0x13c42e086409547 0x2a9e17b8356954b 0x9621e5c3cb06ad) (w 0xf9c5514aa98b92 0x2ab60fa86409557 0x299a336c66d0009 0x2abe090812500fe)) (q (w 0x2382558c06906ad 0x9e2559c5170a22 0x193c4874ab582f2 0x7e619081f88c9f) (w 0x2ade43b80e51015 0x9d42bd857302f9 0xb644d94ab98c82 0x2aee2b186409367)))) (q (q (q (w 0xff41fb811f024d 0x1e943c6871f0d3e 0xbf420d872b0e5e 0x47e2ee83db0872) (w 0x190434fc1fb04e9 0x9e2395c61305b2 0x1cbe116891903ee 0x96255ec4c509b9)) (q (w 0x1c07d4a35946a 0x26cc48c4abf8012 0x2b0e26284de9583 0x2462562c5f10642) (w 0x28443204ac785a6 0x2b2e0a782589593 0x82e3e0820b1185 0x1d7a566c4391235))) (q (q (w 0xac40dc475f8f1a 0x30c532478d8572 0x6d415e4acf8bc2 0x171432041b5835e) (w 0x29ae1ed8a6a857b 0x1032568c92306a9 0xc8420b4ad38052 0x1a8e37c86a295ab)) (q (w 0x2b5e43082811099 0x2b66141827d10f1 0x179c4cd4ad795ae 0x2b6e18d835c9337) (w 0x1914321857b1421 0xda44f886fc95bb 0x145c45849f18616 0x39443d4adf8a36))))) (q (q (q (q (w 0x19543274ae1901e 0x201c07288728c9f 0x22d417e88e495c7 0x8b411880fa95cb) (w 0x13e027809c81f7 0xd1a04ec5430b0d 0x150c2c2434785e2 0xd0617883408b0b)) (q (w 0x13221a2c2f10689 0xbc41a144c985ea 0xc6617783188687 0x157a18ac2ef0629) (w 0x15042b0455f8a82 0x161e2a189ca8ac3 0x2aaa18bc2ef062d 0x14e42aa49cb889e))) (q (q (w 0x154e29c85528aab 0x59a0b2c12f02c9 0x4c41154167825e 0xc2e173830a8457) (w 0xcba196c2e90659 0x14ec2b8432f85d2 0xc2617383088ae3 0x131a2b7c53b0add)) (q (w 0x4b40a244c78a7a 0x258e2ea8962828b 0x2b1251fc437147d 0x17c44894aab89f2) (w 0x24562f889149227 0x2822362c5d50d89 0x17645324a098bbe 0x26d62ec89b494cb)))) (q (q (q (w 0x1082531c2bb14c5 0x85c4eb44218bde 0x19f621b867c93af 0x24b20d9c1b31419) (w 0x17ac52f492d86f2 0x15b629d856c941b 0x1cca393c5db0e4d 0x17c452b47338be6)) (q (w 0x1a9609686a494af 0x12335c66b0009 0x19a400246638cc6 0x19a63388022800b) (w 0x112011c6790045 0x1aec0d640458cfe 0x19e635e81ac8ce3 0x71a0d6c6c10359))) (q (q (w 0x1b240e3467f8d8e 0x7be36581ee838f 0x8aa35dc6cf0455 0x1bb4149422b8da2) (w 0x1af638983688527 0xda2360c71506d1 0x1c6c1b446c78e32 0x1b2639b846686d3)) (q (w 0x131a233c73908cd 0x1d2c26346cb8e9a 0x1b3e3bf85be898f 0x16fa368c7830b7d) (w 0x1e6c30845bf8f02 0x18463cc86108ddb 0xa4a34ec7a50d39 0x1e9436442938f4a)))))) (q (q (q (q (q (w 0x19fe3cf867e8d93 0x1b3a233c79f08cd 0x1d1c35046cf8f3e 0x1a6e37c869a8d43) (w 0x8a343c6f90d0d 0x1be402240238df2 0x71e37c81c6808b 0x1aaa345c7950d15)) (q (w 0x1e543b746ab8f2a 0x19c63ca86708df3 0x1da235ec7950d79 0x1e5c33147138f2e) (w 0x19e63cb86788cc7 0x1a9a360c7970d81 0x1e1435746a78f0a 0x1bf63c286fc8d5f))) (q (q (w 0x12382c7850e09 0x1dd40d640058eea 0x1bfe39d86fe835b 0x1b1a335c73b0cd5) (w 0x1bdc34246c78e76 0x1bd637b86f48d0b 0x4a1b9c3730025 0xbbc00942f385e6)) (q (w 0x1bde40c801285df 0x4a172c2e50025 0xbd400942f185e2 0xdb61b6801285eb) (w 0x4a1bcc3790025 0x22340094715906a 0x1c6e44080128e33 0x4a39bc8850025)))) (q (q (q (w 0x228c0094739913e 0x1d1e44b80128e77 0x4a3a5c8890025 0x2244009474d90d2) (w 0x1dbe42880128ed3 0x4a3bac7bd0025 0x441be40138fba 0x2e005837c8023)) (q (w 0x1b2a007c00f06f9 0x4cc263437d8266 0x1b2e510827a898f 0x24b23bfc437148d) (w 0xaa4393478186de 0x1e0e27c8a568e4f 0x134a3c2c13d14b1 0x26641234795827a))) (q (q (w 0x14444544797827a 0x88c36e47998a36 0x914124813b044a 0x28d4013814e8f37) (w 0x247c3cb479f84b2 0x226a3cbc5df0daa 0x23ec005800f0022 0x3c407682ee8f4b)) (q (w 0x3c4076889a8f7b 0x20660b884ec8fbb 0x42a41ac6e704cd 0x7543154851957e) (w 0x54a440c55f10d3 0x9da442c1a30392 0x174445d48899366 0xe144c0488d8ba6))))) (q (q (q (q (w 0x133c2688539037e 0x214c190885a9123 0x14842b985a0912f 0xf8c1918664913f) (w 0x22da451c41b0832 0x962496c8e705fa 0x288611689998296 0x291e42f850910b1)) (q (w 0x295e47385091211 0x296645b850f11cd 0x297e28485151151 0x2b162f3843b1235) (w 0x2b9e27b850911d9 0x2ba64e2816f05e5 0x2392440c8810c4d 0x21622e7c5cf0ba2))) (q (q (w 0x2202575c5d10baa 0x22d2576c409072e 0x2682577c8e50a1e 0x6940d1827505ae) (w 0x5c42b985211252 0x49c539812a85af 0x24d2539c12b012a 0x103a528c22114a2)) (q (w 0xbc12a4af185ee 0x29c6538822f15e7 0x279a57ac6fb0611 0x24324f3c3df07ba) (w 0xf1c1ab4af78c9a 0x96c09a84d095f3 0xfe41fb80b70b72 0x7442af4afb8bba)))) (q (q (q (w 0x256448f8afa95fb 0x2bf61cd8afc95f7 0x18bc31581cb1339 0x11362268600933b) (w 0x2bfe0ac815f0db9 0x53a580c6130c85 0x95412b802f03a2 0x2c0e317862b0b8a)) (q (w 0x29c61178a7104ad 0x10ba089c0a90225 0x57455e4b058b86 0x158c24c863e960f) (w 0x145c28688e29613 0x2c3623c83f69617 0x2042587c4771379 0x157a588c7f905a6))) (q (q (w 0x12c43d24b138736 0x28f458083bb162b 0x2c6630b862a962f 0x137a046c3990119) (w 0xe6c315439982ba 0x184c4b58b171637 0x2c76198841e962f 0x18ac1cd848d0f49)) (q (w 0x25a258fc61312d6 0x56c1344969891e 0x2c007873a9643 0x133c4104b239206) (w 0x1cea592c12d0266 0x152c2664b2781f2 0xbb4445889d0a97 0x2dc2054b2985ce)))))))) (q (q (q (q (q (q (q (w 0x2cb623484949657 0x2cbe17582e707ed 0x2474598c55912d5 0x1af43b385529667) (w 0x19c436646bd8a72 0x7c269420d841a 0x2cd619a842a8d9b 0x1c0259bc1bf0aa5)) (q (w 0xb9c00f83090cda 0x2cee11682569673 0x2cf61f3844b0859 0x133a59fc57313c9) (w 0xad456e4b418a7a 0x9925a1c2d305c6 0xc0c3394b4583ba 0x10426f4b478a9e))) (q (q (w 0x7840ed8abc9693 0x133c544878e9697 0x17442f284c50bfa 0x2d3e15b8b3a969b) (w 0x16925a4c03f1691 0x13142664b518ae6 0x1b3609f86cc96a7 0x288a5aac2b712d5)) (q (w 0xb4c1714b57856e 0xe0c1c484d296b3 0x2cdc200876c96b7 0x1b5c48044018a72) (w 0x15cc3224b5d91fa 0x2d8619a84e896bf 0x2b0a5b1c5730a3e 0x15243134ac38bca)))) (q (q (q (w 0x2d0629c8b4096cb 0x6325b3c03305dd 0xcc18c4b69803a 0x44007871896d7) (w 0x112c4b24b6d8016 0x179455e4b6f87ce 0x2dce2b984ee96e3 0x2dd620683950929)) (q (w 0x17f45bbc7610f1d 0x2dee15d8b3096f3 0xbc25beca710371 0x5dc2754b7f8022) (w 0x86456e4b818aee 0x1d2a5a1c2d31686 0x2344008800b001e 0x2e1616882e29707))) (q (q (w 0x15cc21985c709d1 0x191a5c3c51f066a 0x2e1c27482730b82 0x2e1e19a857316e6) (w 0x334565ca351595 0x10ba5c4c93b0462 0xd725c5c33701f2 0x11c3d283d3061a)) (q (w 0x2c74215842f0962 0x2df25c6c33707ce 0x1a840954b7d93da 0x2e462f98b06971f) (w 0x2b225c9c91d15b9 0x2b2610c8213123a 0x5742688a330319 0x147c5c34a33898a))))) (q (q (q (q (w 0x2e56495842a970f 0x13ec58383a909bd 0x2c1e0ae85f3098a 0x2e5e28f857314b9) (w 0x2cd25ccc5731592 0x6e259ac44b07ce 0x185c27684e903f6 0x18bc31585590b82)) (q (w 0x2e761b584b89737 0x2e7e1e883d30f49 0x102c20683950629 0x2e8e00480cd1743) (w 0x27b45d2c5590c51 0x18ec2e64ba78372 0xe5400583149753 0x1d925d5c40b081a))) (q (q (w 0x2ebe1328bad8dce 0x1aca586c3dd1619 0x4459146678cce 0x14645154b239206) (w 0x2ec60aa82789457 0x18ac2a484770ce5 0x3a5d9c61312d6 0x84c0dc4bb5891e)) (q (w 0x18fc4814bb78432 0x24725dcc5430a8e 0x171412c4bbb96f6 0x2efe5db82e2977b) (w 0x28b448e85810c89 0x2bf43144bc1856a 0x1cfc2614bc38b8a 0x2ece2ee8bb2978b)))) (q (q (q (w 0x2dfe198833716fd 0x1d1a5e3c5f30731 0x2f2647b8011001e 0xd925e5c3810999) (w 0xc641b04bcd861e 0x7ec0bd4bcf933e 0xf5a5e8c4ed09d2 0xd8a1ebc363133e)) (q (w 0x15142644bd3875e 0xd8c014835a8993 0x2f5618c835a8a8b 0x1612579caf304ad) (w 0x2c044f28bd783fe 0x2c6e58d896a97b3 0x2f6e19b80f90861 0x19025eec3ef05e5))) (q (q (w 0x123c49b4bdf8af6 0x29c45df4be18aae 0xbec2a784cc977f 0xe5c18a4be38bae) (w 0x1d5c4db83f697cb 0x2fa60b1826897cf 0xe961d283a309b5 0x21fa5f5c7710ae1)) (q (w 0x2fb617482e7069e 0x137a5f7c16904e9 0x10aa194c32902c6 0x147c2744bf18962) (w 0x17cc1944bf38ae6 0x2fd62e98a6a8653 0x2fde27183b70689 0x20f25fcc4550c01)))))) (q (q (q (q (q (w 0x1cb44ac83f705fa 0x124a5fdc3db1236 0x1e42249c49706de 0x115c4b844978e8a) (w 0x55406c827a88af 0x2ff62c2864092e3 0x8725ffc3b5068d 0x1c8a10ec62f0396)) (q (w 0xffa391c5b30b72 0x16d43ab83ff936e 0x175c3918621099a 0x30062b98ac88e47) (w 0x137a601c67b0499 0x10642dc8c0584be 0x301e49089c1082e 0x14a4604c6531089))) (q (q (w 0x303632b88489817 0x303e13c80490215 0x2112608c0f50859 0x25aa609c83d0a12) (w 0x15ec3c682e30b2e 0x305e1698c15947a 0x196c4258849108a 0x306642186510cae)) (q (w 0x20c260dc17504f5 0x211c60ec27f1832 0x139c0be4c1f8c02 0x10ba610c05703f6) (w 0x1f52611c0f5138a 0x1612612c959140e 0x19344254c2789c6 0x30ae03782f29853)))) (q (q (q (w 0x10b4616c3b50689 0x159c18f84da985f 0xadc5dd8bbe8acf 0x196c4258849108a) (w 0x211c618c6510cae 0x2b12619c8430c02 0x140c41f4c3581ca 0x30cc4174c37906e)) (q (w 0x195c4234c1f983e 0x244c58484da9867 0xc440a74b098642 0x30c64218c309873) (w 0x1bee32f86fb0615 0x211a61dca35029d 0x30f660f845d1862 0x211c61e8c1d105d))) (q (q (w 0x212a60ecc1f08ba 0x211a61ec2d30ca6 0x310622d8c3f9832 0x310e5a780ff1231) (w 0x130c24c8b011489 0x20bc50389590e7e 0x115441d83db1886 0x20e42418c19108e)) (q (w 0x10d43ea8c3d1882 0x307441b83c7183e 0x306632c8848948b 0x128c3fa4a45948a) (w 0x2a144894c3d9076 0x176441e883f05fa 0x17fc424851d0902 0xf6c42182d3182a))))) (q (q (q (q (w 0xbf44ae48439852 0x120c06183c9107a 0x2d3c3ea87b7105e 0x30f44218849020e) (w 0x115422d883b1072 0x24a413a4843886a 0x29de53b8912950b 0x29144228843187d)) (q (w 0x210e60f8c1d106e 0x211c13f8c31105d 0x210c4188c1f08aa 0x14544224a45987a) (w 0x30fe0728a6a987b 0x120c620c0c314d5 0x20ec41c80e50bc2 0x9fc423845508b6))) (q (q (w 0x210c4188c1f086a 0x310e3fa87d5148a 0x20ec41c80e51599 0x30c4423845508b6) (w 0x311e22a883a988b 0x31262f485f5108e 0x130c39e89211889 0x20bc15b8849090e)) (q (w 0x1edc3fa83c91886 0x307441b84350faa 0x210c4188c49148a 0x3943fa47b7983e) (w 0x20e42ec8bfb188b 0x211c22a845b1076 0x2fee62484351862 0x29fa625c10704b5)))) (q (q (q (w 0xbf408383f7135a 0xf6c279883d0bba 0x116c41d88390bfe 0x2124618884708aa) (w 0x20dc60f843517f6 0x29144218831183a 0xcc5f24a458f6e 0x17142e5862d081e)) (q (w 0x20e4127825b04ae 0x120c3ea424f8472 0x1f52127c477049e 0x29141278849090e) (w 0x20ba127c7b7183a 0x20c4624824f1886 0x1342127cc1f1086 0x177450b462d8482))) (q (q (w 0x210e48989470f6f 0x10ba34fc1ff0d3d 0xeec2c24a1787ce 0x2f965dd8c14948b) (w 0x10625fdc3bf0b45 0xaf454a4c1d8642 0x307e0bb8581057b 0x9ea618c05302f9)) (q (w 0x72c1714c4382aa 0x10644a784da9893 0x13142eb854a989b 0x313e2f68a6a8a97) (w 0x1914321869f1421 0x1c241aa4c519366 0x29f653e83fc98a7 0x315622182fd07f1))))))) (q (q (q (q (q (q (w 0x315e26284f5099d 0x31661718b851525 0x102a62dc9270f0d 0x2cba62ec4090062) (w 0x2d9a62fc4810bb2 0x318612d82570462 0x14ac44783991065 0xd3c1e388950a3a)) (q (w 0xbb417382e909e6 0x1802631c7610e1e 0x268c1244c6588ba 0x11140618a0718cf) (w 0x15ec3224c698baa 0x31b619984e898d7 0x15cc31f4c6f8afe 0x4400582e498e3))) (q (q (w 0x31ce14c811a85cb 0x42a63ac6571139 0x15fc2784c7780f2 0xbb4174839898f3) (w 0x2f562a28bd48733 0x1d6241ac8350e69 0x19ec3ac4c7b94a6 0x10b41da842e98fb)) (q (w 0x1df4369824898ff 0x10bc1da84b89903 0x221a642c42d1907 0x116c3004c8797f2) (w 0x102c1ca840c9913 0x2dd65ba840a9917 0x32362f985070731 0x323e44585d71651)))) (q (q (q (w 0x324621580550859 0x289a649c3970abd 0x289e17382e90886 0x10ba64ac6a10dc9) (w 0x318c5404c9780a6 0xba4291887f087a 0x2ca2540c5f505d6 0x222c285834f1462)) (q (w 0x190a518c2e705d2 0x2552594c63f17ae 0x1b40d24bd788ba 0xf9c22589689933) (w 0x327627b888e9937 0x31a264fc5c30c55 0x213c3ed822104fe 0x31a6175829f056e))) (q (q (w 0x328632889431141 0x17f2651c21b1931 0x170c6484ca58a36 0x49c64a8266994f) (w 0x32a61108248992b 0x2d2655c3eb05e5 0x3bc064823107de 0xa0428885fc995b)) (q (w 0xb9600782e4995f 0xb92657c5e9195d 0x7cc2d142e59126 0x174c21d85fc83e7) (w 0xe5c1ca86269963 0x32d663383fc9967 0x32de1d783b10c89 0x13ba65cc07506b9))))) (q (q (q (q (w 0x32344474cbb866a 0x3236294851d10fe 0x32421ccc5f30731 0x323c44e4cbd87da) (w 0x10f42268886991f 0xf1c5138bed1106 0x113638784f30692 0x148c4198399111d)) (q (w 0x1d84226887f0a5e 0x2eca1ccc4f310ce 0x27942c0888313da 0x12644508c8f08b6) (w 0x1c2c54089f7123e 0x10d422a8bed110e 0xba444585350c02 0x219c17382eb1126))) (q (q (w 0xe6439884f30b12 0x60c632887f078e 0x2fb421e8c86889b 0x222c50487570e22) (w 0xbb4173844d109e 0x319443f83c709e6 0x323c3098b08889b 0x1c2c384891f1382)) (q (w 0x10f44fb8bed1142 0x223c2f98bf9110e 0xf1c22688330a4a 0xe643988c6510fe) (w 0xbb417582e909e6 0x137a1ccc5ff10ce 0xfbc4b2444d9382 0x2ece03c879e9503)))) (q (q (q (w 0x2254643c5291491 0x12f45f64c8f8732 0x1d8c48987b70e22 0x223c44587250e62) (w 0x13cc28e8c63191a 0xe6444a82eb0bfe 0x220c21a8c8f10fe 0x115444385f508b6)) (q (w 0x17fa25ec8670c02 0x12f44198bed8a56 0x28f21ccc399112a 0x1564172891d0af2) (w 0x250c4b5848f091a 0xf442d244bd9126 0x11a41a2842a98c7 0x3236645849506ea))) (q (q (w 0xb54647ccb70b45 0x224c312878d0426 0x123c17284bd0af2 0x2254450889d091a) (w 0x226432d86510cae 0x32742fe42e58732 0x213c2ac827f113e 0x86c1718bbb123a)) (q (w 0x224c4458caf1066 0x25643c488670bd2 0x220c2e9844507ee 0xb9c175847705ca) (w 0x1944450865b112a 0xe6444c8657113a 0x219c32b889d18d2 0xb9444183991132)))))) (q (q (q (q (q (w 0xe6463a889885cb 0x12f41728ca0897b 0x2f7a172c3991132 0xb943c6886785aa) (w 0x194444a88a10c26 0xe6444c88930cb6 0x184c5ef42e5897a 0xe663c682b9123a)) (q (w 0x12f6069844f131d 0x227244fc3ed0859 0x22544c7c8a1182e 0x224c32d86510cae) (w 0x8d413c4c6985ca 0x303e0788c0e98eb 0x17f264ec2d31141 0x128c3fd4ca18f12))) (q (q (w 0x152449b88a08ff7 0x1edc26689f708ee 0x28c44ac891f1242 0x289c1e3870b0e12) (w 0xb9c17582e90a16 0x10dc44585dd05da 0x289c632887e944f 0x289c6448882944f)) (q (w 0x289c32d8898944f 0x28c603c89da944f 0x1fee49087fb082d 0x224c32b8651131d) (w 0x2d92449c89505ca 0x2cbc4c7c4cd08ee 0x317c44e86130bba 0xbb41738c891106)))) (q (q (q (w 0x1b3a5b2c74f0e3e 0x213c3028cbf847a 0x152409a89f30c4e 0x134423b80b7113a) (w 0x2cbc1fe8c5f099a 0xbac64488830bba 0x1cb417282ed05ce 0x1d3c5b288a113ee)) (q (w 0x17c417582e90e3e 0x17c417582e90ff6 0x220c22b887e8ff7 0x20ca22bc437087a) (w 0x13e427d887f17ae 0x223a22bc4570ff6 0x224c44c845714d2 0x115e4458a27112a))) (q (q (w 0x32723fdc2d304f5 0x226243fc2e50ca2 0x115c4438c6917f2 0x222e0b8827888af) (w 0x42a447c0d304b1 0x308a449c0290062 0x12e2513c0490096 0x10d43004b2f86de)) (q (w 0x317e0698b4e96cb 0x2c22624cc4912d5 0x13cc2ff4b098be2 0x2ece5d9810a98d3) (w 0x3276141891f1941 0x1cda650c93104d1 0x2304007800b0022 0x10b419f8bdc9983))))) (q (q (q (q (w 0x83c4b94bdd8862 0x5b410881a492e7 0xc420383189987 0xc840c383528633) (w 0x11841b441879556 0x79c0b243538712 0x159a230c4db09be 0x314336456789fe)) (q (w 0x3343374cc5817a 0x145447640cd87d6 0x26cc51e45158a06 0x33264988266998f) (w 0x189c0ea82950371 0x2c5e442958c56 0x13404d4bc991ee 0x2fc2026c04f04f6))) (q (q (w 0x2c840a2404f87da 0x1afc33586a701ce 0x10c20e46a78d86 0x1e1c373892104d2) (w 0xcba5f8c0e70f26 0xf6c3c14ccb8746 0x2aac4a784188f07 0x206c4118ccd8642)) (q (w 0x333e097852f0a4a 0x95c668c1070c01 0x209416889ed045a 0x180407f8b4e99a7) (w 0x2fba07fccd31232 0x40c5634cd385a2 0x20ac300864d105a 0xc8426f40ff81fe)))) (q (q (q (w 0x3356099812f0be2 0x137266bc0f5085d 0x3544cc45658aca 0x266617e84d081ab) (w 0x20a266cc133025a 0x337607f8cdb8cae 0x2d5c0a3819918b1 0x33744158825056e)) (q (w 0x3fc32888288333 0x1cac5bd8b7c98b3 0x14ca66fc22d104a 0x1bdc078827902f2) (w 0x8b457982570192 0x33744158cdf01fe 0x9d40bb853299c3 0x338415d89ed1366))) (q (q (w 0x209462c882d19be 0x337441580ff045a 0x33c51041998332 0x3c407686f69443) (w 0x68c0b48a2c98b3 0x33c0a5807304b6 0x6660cc882518b2 0x1cbc4128a2d04b5)) (q (w 0x51c5494c598332 0x2464397882518b2 0x33c37b472f8332 0x9e40b7872f0192) (w 0x24ea0ccc22d0332 0xb4413a472f88b2 0x195c4154a9382ee 0x20b466f882698b3))))))))) (q (q (q (q (q (q (q (q (w 0x3fc41486510cb6 0x3fe66e882b0332 0x666371876109b9 0x1bda66ec5cb04b1) (w 0x1bde005800f0022 0x2c0437382bf04d9 0x1284555882d0eca 0x149466788230932)) (q (w 0x333e098812f0bfe 0x17cc2ff85251045 0x16c22d897e99bf 0x1c445178355103a) (w 0xc841e380d90ec6 0x209c21e8ccf1556 0x14ac40d88211046 0x4bc279852f0a4a))) (q (q (w 0x205c66f8bf9103e 0x206a4bfc5ff01fe 0x7d45be4ccf88ba 0x20b453186130c82) (w 0x209415f82cb05c6 0x3fc40b87f3056e 0x322440e497f92fe 0x319440d8acd14c7)) (q (w 0x25fc13686e50ea2 0x17d43f980e50946 0x3fc40b8131025e 0x25fe5fc881e81ff) (w 0x15cc51e40ff81fe 0xb8c10d8bbe96fb 0x20945dd8825056e 0x3fc4148651105a)))) (q (q (q (w 0x2efc32d8826977f 0x298a07fc0ff1052 0x175c3ae891f19b2 0x1474411882119aa) (w 0x2fe440f80ff1056 0x2efe632881b09e6 0x2efc66ac659104d 0x15925dfc0ff1056)) (q (w 0x17fa2b2c133025e 0xfac5c44bbf977e 0x337e2b98a189713 0x2efc41480ff18b1) (w 0x20746448cda81ff 0x2efe2bc8c62903b 0x31660398149034d 0x208c55589c319b1))) (q (q (w 0x14a428e881b1042 0x3354631c4f3025e 0x3fc40a85db0bfe 0x3943f9481d903a) (w 0x9fc2fe47f384d2 0x9d2670c43b19ab 0x20744144ce38466 0x30c3e9481d8cae)) (q (w 0x281c3e94ce58496 0xf6c21d80ff102a 0x33a614f89bc99cf 0x3392673cce71051) (w 0x20542f0812d0262 0xa7c1714ce581fe 0x209c12682d30436 0x194432d80c3105a))))) (q (q (q (q (w 0x9fc40988170fa6 0x4b40988ce50506 0x19ec07f88150bc2 0x204e4148ce70e52) (w 0x93436d89b7140d 0x4c414f87d30186 0x20542f083db025a 0x336441047d381fe)) (q (w 0x159441185231036 0x1df4416875d0e9e 0x4c430286130d9e 0x3fc40a85e10266) (w 0x26b43db413389e6 0xf6c4108b250acb 0x13cc07f88150bc2 0x15244098601199e))) (q (q (w 0x4cc315862908ee 0x17fc63188270fa6 0x3fc40a85e107b6 0x10dc40e882b1026) (w 0x15ec3c6413394c6 0x4c409787f28fa7 0x24745be8822825f 0x25ac410855909ee)) (q (w 0x194432d882d104e 0x91c14f843f0bfa 0x1b8449386d50f0e 0x4b44128131025e) (w 0x20a42ea881d1056 0x4b607f88150266 0x196c4168c17104d 0x20ac097c8250ca2)))) (q (q (q (w 0x20a40968817103a 0xb4c51e412d8266 0x25ac60f878c8263 0x205a3f9c82505a6) (w 0x20a4096827f025e 0x205440e882b0266 0x72c2af40ff81fe 0x1e343f982e31636)) (q (w 0x307c412861316fa 0x20b42fa881705a6 0x3fc2f888230bda 0x4b432c882a825b) (w 0x4b45348826825b 0x179c41485f11046 0x4b64bf80ff81fe 0x2c3a097c8250ded))) (q (q (w 0x3bc5404133853e 0x4b432d88288def 0xec404e47f3904e 0x25aa409c5a10b4e) (w 0x12c43c6812f0aae 0x28f4580857b0af2 0x2ccc07f881f104a 0x20a44128651105a)) (q (w 0x156431740ff825a 0x20562298964825f 0x3fc3f988250731 0x4b44148651105a) (w 0x2dd207fc82b0fe6 0x4b466d439981a2 0xbb426340ff81fe 0xbb6176837c825b)))))) (q (q (q (q (q (w 0x1bda18cc3950631 0x13dc561437d88a6 0x1bde27b8b70898f 0x32ba3f9c5e71961) (w 0x148466148178ba2 0x20762918a489037 0x1e021a9c53906a5 0x177c3ca4781891a)) (q (w 0x207e27b8b4c8f2b 0x1e0a410c6131635 0x177433947838872 0x208e2ec8b468ce7) (w 0x2fd2412c44b1719 0x17d45f848278bce 0x1e162ef87849053 0x301a415c4fb1465))) (q (q (w 0x17d4650482d8be6 0x12dc1ba84ba92ff 0x12ee27d8b90896f 0x1e0a519c3eb1745) (w 0xdc45cc47838bba 0x208e244882294c7 0x307a413c43b104d 0xc45e742d985b2)) (q (w 0x144446d4a8186c2 0x2ba42174ac38a0a 0x51c5ab4ae993ba 0x11e423f8368961f) (w 0x4f42ef84d09637 0x2a5c61b4b25898a 0x13dc64e8b24952f 0x32fc1fe4b338bca)))) (q (q (q (w 0x1edc0998794968f 0x1e244ac891f0f2e 0x2d3628782830bfa 0xa240538b490db9) (w 0x624125824703ba 0x1ae433d89fd04d2 0x5742f982210dce 0x6f4123428981fe)) (q (w 0x1ae433d82890312 0x622144c15d0442 0x13ec5a581eb0cce 0x199e25d815d0be6) (w 0x7c5a480a70cd5 0x249c12584d104d2 0x1ad435986d5123e 0x97417282210bbe))) (q (q (w 0x13ec09e85f3098a 0x92a36ec0ff02ba 0x88433d8289002e 0x1b42144c25d05ca) (w 0x19ac184860707be 0xd341c2858d166e 0x134426788910032 0x62401d82890eb2)) (q (w 0x1bfc3b386dd031a 0xb942ef86c30ce2 0x13ec26f8b0704ba 0x199c26285f302ba) (w 0x12ec29d813d0442 0xf94368467181fe 0x279c36843e58c1e 0x1af437e86090612))))) (q (q (q (q (w 0xc2607f83850e2e 0x1b4432f83dd15e9 0x19c4184860f07ca 0xd341c2858d037e) (w 0xa243ac84d1099e 0x2c1c12e82e50bbe 0xec0c484bb0a76 0x57427d84df031a)) (q (w 0xc2607f84c50be6 0xfda1f2c1430495 0xf6c21c82fd13f2 0x182607f86fa8b1b) (w 0x2a240c3c18709a1 0x1c7c39289c10e1e 0x131421c83db0f6e 0xe5c31746d18bba))) (q (q (w 0x249c490897e8dbb 0x92c63e84d08df7 0x28a426e46fd8bbe 0xc52448c1e103ba) (w 0x34c5518c8b0066 0x1e7c03682f293f3 0x23ba514c5cb004e 0x136a57ac5e70be2)) (q (w 0x24225b8c4c50642 0x193e32789070c92 0x2db25c6c65111cd 0xaec3174b6d91be) (w 0x5bc0d142bb8ab2 0x2e746534b9180da 0x34c39d81070922 0x11b412b8af30192)))) (q (q (q (w 0xadc31786290b8a 0xf2457d89e89733 0x296422288b7125a 0x10c4486831b066e) (w 0x23224f4c8e717f2 0x276c45b89f9023e 0x239c0a7873b00da 0x2e7640884a30fe2)) (q (w 0x3945ce802710a1 0x214643e881111b2 0xd7428f83910abd 0x207c479833506c2) (w 0x243a5cec8e70a92 0x2e745cc8ba38cae 0x205c3c48afb125a 0x21f422284830502))) (q (q (w 0x272c07a85111192 0x534019810b1096 0x4d43f880270296 0x239c5fc890d04b6) (w 0x3cc077873a9733 0x72416d82e2973b 0x53c0d781b117e3 0x1cea5faca2700da)) (q (w 0x2e740858bf5130e 0x212a4c3c25b1732 0x6bc5f84b998a22 0x1cec036814f17e3) (w 0x95c118822d045e 0x196c4844bf584b6 0xb8c15f8851180f 0x266c5f8814f12e6))))))) (q (q (q (q (q (q (w 0x180455f8053121a 0x172c116822f01f6 0x261c46c825b1206 0x214612b82310216) (w 0x2146428802517e9 0x126425189e911b1 0x24b44b380fd020e 0x32406786990e76)) (q (w 0x243c15b8239016e 0x24b446449878cae 0xc6c46c834f089e 0x1cec26180590946) (w 0x1d5c0a587110e8a 0x7f414084cf1096 0x207c26281090206 0x239c42887a105c6))) (q (q (w 0x18a45d38bb70a92 0x21f42e28231045e 0x96c5a78257026a 0x196c4848903130e) (w 0x195c48782b70692 0x14843e788f30792 0x196c48484491932 0x27a662d8266930f)) (q (w 0x5ac4b989871021 0x240c11781470372 0x261e118814b0e76 0x2fc6006800701ad) (w 0x2fd62f883210839 0x16ac17d854d0999 0x2eb41344c1f8b72 0x10ca61bc5f51556)))) (q (q (q (w 0x8a41344c6387da 0x1a24063422981be 0x1e1a063c0ff0cbe 0x31f640b86898df6) (w 0x3276562877b0fe5 0x30ee0698c3b111d 0x674516816d1919 0x2dd4170837b157e)) (q (w 0x1cc0038c5d0216 0x52c12d82b7045a 0x3542e5872f01a6 0xd41ce808a991b) (w 0x193446c44038806 0x10844024ca191ae 0x1d8c55588e710e2 0xc841a787110e1e))) (q (q (w 0x22d432688b6994f 0x23c432688f2995f 0xefc6508caf194e 0x7ec32085310b46) (w 0x329e279815502da 0x23ec32086491645 0x29b42a1837706f6 0xc4c2b08ca7145a)) (q (w 0x69c201840f05ee 0x1cc16e82e1033a 0xadc15a822d0b8a 0x1cbc069814b04b6) (w 0x113c21a80d50b96 0x103a06acc8d08b6 0xde41778313892a 0xc54207440386da))))) (q (q (q (q (w 0x129425188d8991b 0x200c2508810994f 0x196c4834ca7994e 0x2414550890a995f) (w 0x196c47b4aa18c9e 0x17a443e4cb191f6 0x19644854cbf8bc6 0x22c2667c9051987)) (q (w 0x297e52f88e10a1e 0x333c657c657195d 0x3366328890e999f 0x192448182dd0c81) (w 0x151c2a188ff11f6 0x336266dc2b708b6 0x339e15b8ce58cae 0x339e6738af71215))) (q (q (w 0xd02675c2b70c82 0x80402c84e3076e 0xbcc0b58c9919d6 0xd0402c44e38b86) (w 0x3232100c2010afa 0x33ae25a836f08d2 0x264675864519cd 0xadc29882010406)) (q (w 0x206c667409982d6 0x100c0b58c990132 0x116c227845909c6 0x336c4b98a2d056e) (w 0x40c16e82af01aa 0x11bc646409981a6 0xfac066811b06de 0x116406a80d30132)))) (q (q (q (w 0x100a04cc103055e 0xc4a066c0d31452 0x17a44374201862a 0x42404c43138bce) (w 0x21e42fa88d48133 0x12345da43138626 0xbc419e8aa1131a 0x4240d2853109e2)) (q (w 0x83c17181ff123a 0x116c22c81b70f42 0x95c11885c90b8a 0x6de069825b028e) (w 0x3540db8cb10371 0x51c12b822f08b6 0x6de069809904b6 0x23ec2a086571531))) (q (q (w 0x34c04c82570b8a 0xdd4100446f88b6 0x1641a0820186d6 0x17444c340598806) (w 0xd063288b8d116e 0x130c271c9490831 0x1f2c1e480e50642 0x250443c88d511de)) (q (w 0x263423b8341101a 0x206c65384f300b2 0x42448e81fd034a 0x6e417187a10206) (w 0x51c0db821b08de 0x17142e58231045e 0x26412b8b3b04b6 0x10d406a80d307e2)))))) (q (q (q (q (q (w 0x16622d844f08b2 0x190c1f485830969 0x14c204cc5cd0c82 0x6de15a8bc115ba) (w 0x262100c20119d5 0x6dc10085c30b8e 0x6720dbca2d056e 0x40c13d420182d6)) (q (w 0x11be16881690683 0x2474485864b10a1 0x157c48282e30c52 0x23ec029897313b6) (w 0xbbc03c8bd70216 0x51c645840d062a 0x17142e58231045e 0x192e069825704b6))) (q (q (w 0x14b4428c6591209 0xf9c04c8af69293 0x25244fc85c30b8e 0x322447d890b0372) (w 0xabc15b82b505ba 0x35402c864b04a2 0x69464c80cc8133 0x28ca066c2b701aa)) (q (w 0xb840d280cd00f2 0xd1c1eb40cd80b2 0x2dd450c837507af 0x28cc07781fb02da) (w 0x23ec44d81b907d6 0x65408580530c06 0x34c04c82e1019a 0x192c15782b7056a)))) (q (q (q (w 0x6e204cc0d500b2 0xdec03689730402 0x172c1188b750806 0xabc04c82590403) (w 0x34c32582b5056e 0x80204cc05901aa 0x96415a82b7055e 0x16406a80d304b6)) (q (w 0x100e17984028403 0x7ec0b68a1907ad 0x2dd41bd83750372 0x100c1f58a3301de) (w 0x51c06a82b7055e 0x42c02981970326 0x1640698201032a 0x31844e580fa8327))) (q (q (w 0x42c029819304ae 0x80402c80d3032a 0xb8c48e864e81f7 0x51c5ba837b12e6) (w 0x322c18a89db045e 0x1034177806d01f6 0x95c11880590b96 0x264069820101aa)) (q (w 0x1b44ed855f0c52 0x322c20682ef062a 0x95c2e285cb0462 0x51c02c80d501a6) (w 0x243a0c9c0fb0402 0x194432b88ff036e 0x3540798caf13b6 0x26415b82510bee))))) (q (q (q (q (w 0x3340cd810b05ba 0x34c10080fb0326 0x276c65741b780b2 0x66c0db84031466) (w 0x3ec0c982b7019a 0x35402c80990402 0xf24458405981a6 0x443ba4099879a)) (q (w 0x3363e3800f0016 0x1e1206ac1711529 0x15c21840fb923e 0x12c218419380a6) (w 0x1c1c19741b7808e 0xf5e2e3840e8403 0x299a201c0ff1505 0x3fc557464b81fe))) (q (q (w 0x15b607f856c8c9f 0x2bfa3bac0ff0f35 0x3fc32f479b81fe 0x1607f80048cbf) (w 0x279a331c0ff0cc5 0x3fc33647c781fe 0x199607f86648cdb 0x1b0a335c0ff0cd5)) (q (w 0x3fc53946c381fe 0x1afe07f86be9293 0x6b233cc0ff0cf1 0x3fc45141ad81fe) (w 0x260607f89809147 0x2ce2106c0ff0419 0x3fc200498781fe 0x279e07f8cc48803)))) (q (q (q (w 0x12d207fc0ff0d4d 0xefc2d346a788d2 0x116c22788d493f3 0x1b40b781a49453) (w 0x29ce22a88b894cf 0x12e2541c45b1185 0x19ac3614a9988d2 0x19ac35881649543)) (q (w 0x29ca358c0a71692 0x672539c5f71452 0xf243e64aaf82aa 0xe142a94aff916a) (w 0x177c2628b25099e 0x197c3404b39827a 0x51433586a88d03 0x1afc3578164828b))) (q (q (w 0x1aa6336836882cb 0xf061e0831d069d 0x13725dac2831949 0x1b9c4e082690b76) (w 0x10b25e0c7930f0e 0x1b72645c3ef01ee 0x18542484395872a 0x92a36ec6290c5e)) (q (w 0x17a466a4c8d827a 0x1f4e3e98a3c994b 0x67a658c38f06b9 0x105a662c1a5004e) (w 0x171431344418882 0x178c2f288f2999f 0x335651284ee8bc7 0x3cc0c981b71299)))))))) (q (q (q (q (q (q (q (w 0x336e07a8276929b 0x3d45264ce78b96 0x1a36331868c949b 0x33ae0b9833f09d9) (w 0x1c5a063c0a7018d 0x15ba676c49f0936 0x5a450241e183c2 0x33be13d8277140b)) (q (w 0x281613d8a051111 0x1042678c2f90d51 0x33ce18880d108b2 0x1e2433d895913e9) (w 0x151c31449f58f26 0x12c1a14cf58a82 0x13ac02b84e88687 0xa04529879299ef))) (q (q (w 0x3d413c4a53902e 0xddc25a8bb899f3 0x5744fe4bb986f6 0x11543298bb899f7) (w 0xdc42a1897888ab 0x115447b854106ee 0x5740c7437788ba 0x70c33844558502)) (q (w 0x88467d82470586 0x270449386d50bd6 0x1ad448f84cf0d66 0x25e627d84c5027a) (w 0x2ee613a8c3104ed 0x133a67ec0f504f5 0x30c413a4c7b98f6 0x622618c22d1232)))) (q (q (q (w 0x19b41004cff92f2 0x15042a386268403 0x340e06f841a9a03 0x341607780cb0215) (w 0xc601880af05e1 0x10b2057c22d1875 0x90c1fc49c5938a 0x7040e184ce8487)) (q (w 0x340668088fe9877 0x57409e85df19fd 0x19b43834cff89f6 0xbf45924d07865a) (w 0x342e09d81909a13 0x1aa53bc32114ed 0x39c3aa406b8d02 0x120468046818656))) (q (q (w 0x39433a475588ee 0x325e02b8c969a03 0x29de49089c114ed 0x1b42686c0570689) (w 0x1d6c55e4d0f8a0e 0xddc3014d119402 0x248e4918a2e86ef 0xdec1b88c890921)) (q (w 0xdc62a385410c4e 0xddc28e865911ed 0x240a1b8c37111fe 0x24844e08b09147e) (w 0x1d541ed87b70e3e 0x234446088af0642 0x151c5fc8c8908ba 0x10d4262837709e6))))) (q (q (q (q (w 0x237c1b888eb0c02 0xdde4a8824686e3 0x91a1bdc2f71515 0xd122a0c13d0bbe) (w 0x177c1bb405180a2 0xc1c2684755827a 0xcac26348af827e 0x56c332415f82be)) (q (w 0x5744bf48c18d7e 0x150c2a3864091a3 0x151e17d834e8a87 0x199246fc06906a9) (w 0x58c34048eb81ce 0x78c0f584dc8d03 0x2546068810a91ef 0x25fe4fe8185048d))) (q (q (w 0x23ec32885431205 0x114c63b454386e2 0x23fc16e8cf49207 0xdc447d86570a86) (w 0x150e09a819c86e3 0x4f426282890319 0x23ee17e8afa8513 0x10ca47fc2fd12ad)) (q (w 0x31433249578b96 0xec021818e947f 0x1040634a8b865e 0xf6c2f38c9d082e) (w 0x1fcc3c389210876 0x4fc0c840c788ae 0xe9c20e413f802e 0xa3e14786c89613)))) (q (q (q (w 0x14fc0d586bb0ef9 0x131c1d485708357 0x2cdc40f8185157a 0x6165a5876d0eee) (w 0xfda0d5c53d0355 0x14ec35446bb8606 0x8a60ae84bb0452 0x8ae2db828f0455)) (q (w 0x6340c881db02cd 0x10e021818c851f 0x23922dbc6110ef9 0x1822308c871169e) (w 0x1bca00cc019069a 0x1ce20d6c2ab035a 0x840c6434d80de 0x64190815d0c12))) (q (q (w 0xbfc18e86a88de7 0xc9c0ac898099eb 0x344e145877c82b3 0x264268ac2d304ed) (w 0x1f5c241848108ee 0xfec68bc4830ca2 0x174c3f9878912b2 0xd7268cc43b07b6)) (q (w 0x2d3c45b8107020a 0x2f9443b4d1b958e 0x347e1b8887d1a3b 0x1f3c18c83c91a35) (w 0xefc68f8ac7169e 0x21ea68dcb030986 0x346a68fc90f158e 0x217a68dcd1f056e)))))) (q (q (q (q (q (w 0x348656b8c17982e 0x6e2691c86310ca 0xdc413b82cd05a2 0xc6c68d8d229a4b) (w 0x364490873f082e 0x194432d871f12b2 0x345c1fd88270cae 0x174c2fb8d190502)) (q (w 0xdc421d83db0bce 0x2da600b8b689a33 0x14fe29f853d0ef9 0x1afa68dc51f16e5) (w 0x6f41224207840e 0x15dc2784d23826e 0x9140e185529a4f 0x3492694c13d0f0a))) (q (q (w 0x4cc3cb4d2b8b8a 0x1a92099c3f70f2a 0x34b609e8221026e 0x1afc0ac86af051d) (w 0x244c4f84159831a 0x1b1c09649f1922a 0x16da697c31d0642 0x16de18e8d2f0d8e)) (q (w 0x184c3218a451479 0x15561c485549a63 0x11f6244847d0e2d 0x81a699c2790fb1) (w 0x1ac0c642078412 0x199435f820703b6 0x1ac1474d3588ae 0x78c0f281289a6f)))) (q (q (q (w 0x77c0ee812883c7 0x1a8c35c81e30312 0x1e6c69a818883bf 0x7b409441e388ae) (w 0x8043cd8abd03d6 0x199435f83670222 0xe0c30441e588ae 0x1bb21c1c3fb07fa)) (q (w 0x258a231c4630516 0x12ea3cdc0c50276 0x19b43bb82010ae2 0x994146877c8eef) (w 0x2d765ae885c9a6b 0x922156c2ad0525 0x33d411285b71a26 0x21d22dbc3db1a5e))) (q (q (w 0x14fc10f82211a2a 0x16dc1fe4d2f9202 0x11e423f8b1b13ce 0x130a2dbc31d07b6) (w 0x16dc1fb8d398696 0x36422b85d31a5e 0x1e443a287930cf6 0x105c020878912b2)) (q (w 0x248464e85e70876 0xf6c14187f30f0e 0x6468545b78cae 0x27c40964d0b8c12) (w 0xaac145853f0efa 0x1c0437f81370dea 0x89418582490496 0x21d2000c9210002))))) (q (q (q (q (w 0x5540ed815904f2 0x92c0c6821f0446 0x342c09d879b1a46 0xfd400086090032) (w 0x1ae406c84570ba6 0x256450387930cf6 0x248420b80410f12 0x179c21d87f30f0e)) (q (w 0x16dc1418c9d07b6 0x59a000c47f08f2 0x8f408a818903be 0x4a200cc6b90446) (w 0x1df43768291051a 0x1a343518019022b 0x198c35686650d26 0x236a00cc457014e))) (q (q (w 0x239c47088a91a36 0x27f42aa81550b26 0x1df4376828d0352 0xeac09680190442) (w 0xa0c48a83a30752 0x1db4335831b0dce 0x248420b8041014e 0x34da00cc4570bce)) (q (w 0x1994111823d040e 0x45422b86630d5a 0x29c335812d0d1a 0xa344bf411588ae) (w 0x8843be86ed08c6 0xeac00c812d022a 0x19ac3f48b1b122a 0xff405380c513ce)))) (q (q (q (w 0x115c2e984790002 0x19ec35186b90dce 0x281c3c787790f26 0x105c020878912b2) (w 0x10ec3f987871242 0xa0c64e83db0bce 0xe0426140018b6e 0x29c06280198c12)) (q (w 0x174c00083fb07ee 0x25643c8874508ae 0x248420b80410f12 0x179c21d87f30f0e) (w 0x16dc1418c9d07b6 0x264a000c6570ca2 0x11dc24081158906 0x4b60008d168253))) (q (q (w 0x1e1c4908d39082d 0x1e244ac83f70bce 0x1e443a285d307b6 0x56621d812d0fe6) (w 0x1040ac84570031 0x1d141fb8417003e 0x1e4405389591242 0x1fcc64e87890f0e)) (q (w 0x10ec1ed85e70ba6 0x6609680011a32 0x4b630883711a41 0x5664328b4f10f9) (w 0x195c32d88e5025a 0x346405b80190502 0x632885f70002 0x88c33286f10555))))))) (q (q (q (q (q (q (w 0x120418381c3044a 0xff43c2824b048a 0x281c141845707f6 0x154a00cc5d3027a) (w 0x1e543cb81c30cb6 0x279c3b6847f07ea 0x3274020801908ae 0x179c3c38921082e)) (q (w 0x10ec3c9867b12b2 0x1fcc3c4891f07b6 0x614147412d8506 0x87c69941a98322) (w 0x28040e18155048e 0x332c050881f1672 0xa0c0d4806b0986 0x4f433d86b901b2))) (q (q (w 0x198c356876d0e0e 0x130a035c4570082 0x88418480a19996 0x1d144e0865100d6) (w 0x279c3838a070f22 0x6406280bd08ae 0x248420b8c9d0082 0x1ae433d85e70f0e)) (q (w 0x1edc09e891f0f26 0x256409683f70606 0xf6c14187f30f12 0x196c000843b0ba6) (w 0x44c15640198cae 0x1bd40b380e504c2 0x1d9c3b686910d56 0x76c0208b370802)))) (q (q (q (w 0x16cc262865b037e 0x22bc366818d0b76 0x31c00b801d027e 0x174c23c847f0906) (w 0x327400c8d190002 0x1e2448f87930d72 0x1fcc3c38921082e 0x5e1ed85e70876)) (q (w 0x79403f8c3b0245 0x8ac088877d0c1e 0x332c1b483cf098a 0x1a340d584c30746) (w 0x1c1c002866b1382 0x115c020866d0e3a 0x44e15b825a80d7 0x10433687070141))) (q (q (w 0x1edc1fb830708ae 0x248420b801712b2 0x29c3c487910e8a 0x643f987871a32) (w 0x179c1ed843b0002 0x96a050cc9d0ba6 0x4d43fb812394da 0x5743bb8a5303b2)) (q (w 0x3940508915030a 0x1a8c05b865100d6 0x270448f87930d36 0xc0c3db87910e8a) (w 0xfdc183866d018e 0x174c3c48959002e 0x248420b80410002 0x179c21d87f30f0e))))) (q (q (q (q (w 0x3274053845707b6 0x195c32d80191a32 0x1ae23b8114802f 0x218a050c159121d) (w 0x29e1b88ad7182e 0x29c68f8ac71a39 0x3472063c3710142 0xd7208ac371169e)) (q (w 0x130c25a83bf076a 0x2d0c55c810308e6 0x3c4076873900ea 0x21ec45a82d3045a) (w 0x2840538115120e 0x1cf43db83f705ee 0x246c396892112b2 0xf6c20980c701b2))) (q (q (w 0x174c2fb865b00d6 0x4328843b0bce 0xa0400c8d19016e 0x33d2000c657002e) (w 0x10a00bc2f90646 0x38c20e80198076 0x12b4254836913ce 0x2564099404387b6)) (q (w 0x2cfc403406b923e 0xc0c676866502be 0x126421d83db00d6 0x4f45a087871382) (w 0xa0c3f98789123e 0x115c3f584a30ba6 0x1ae05e80c50186 0x107401f80390319)))) (q (q (q (w 0x2d6c35d40198032 0x128c402403986d2 0x28606187d0807f 0x89469486650ed5) (w 0xff41258b5b060e 0x1fba053c13d07f6 0x29c06187f100d6 0xfc490813d0032)) (q (w 0x179c00087870d72 0x19ec3c48959123e 0x115c14187f30f26 0x1ae2e983db0876) (w 0x1ac25384ab0071 0x2d0400c80a713ce 0x179c2e9803f027a 0x422b843b07b6))) (q (q (w 0x25643c9867b0d72 0x1e1c4908789123e 0x2c0201cc2830fe6 0x29e438806b85a6) (w 0x91201cc65b0071 0x19b2063c137054a 0x92c1838353044a 0x4f41fd83fd0f0a)) (q (w 0x12b4346841c822b 0x4541838225074e 0x115c1ed83fd0496 0x88c0f14115827a) (w 0x4ce2b98640825b 0x2c2201fc03f0001 0x1994021847d0d1a 0x2f406283db0032)))))) (q (q (q (q (q (w 0x190a09fc48908ae 0x2b3c3f2415985a6 0x1fcc21d878912b2 0x59e141803907b6) (w 0xe9c25680e90839 0x279c00283690d1e 0x2f4062845707b6 0x1df42a8812c830b)) (q (w 0x107410084c5103e 0x1a343db836708ca 0x2f4021813f030a 0x2d0400c8115018a) (w 0x174c0b3813d1046 0x115c21d83db0bce 0x1e4c33d86b90002 0x24843c4891f12b2))) (q (q (w 0xe414187f30f0e 0x4560ae84e08087 0x55c50081dd13f9 0xa8c153866b0d86) (w 0x4f44b18247017a 0x1e6c29f882902ce 0x19ec01c80430442 0x1e4c3c386e70d72)) (q (w 0x179c2e982830fe6 0xe622b843b07b6 0x2132021c0f10e71 0x1fda096c86500d6) (w 0xdc448e413f8946 0x6161b881b882cf 0x1b2a0d4c371132d 0xdc450c41ab86e2)))) (q (q (q (w 0x76e1b88a2c8373 0x26ca0efc3711341 0xdc43c641e386e2 0x88e1b889ec83cb) (w 0x2222115c3711581 0xdc416b426186e2 0x2e1b8800a8517 0x3a146c3711339)) (q (w 0xdc4008400f86e2 0xa3e1b88b9a8023 0x2e9a148c3711591 0xdc45d542a786e2) (w 0xb5e1b88b92855b 0x305217cc37117c9 0xdc45db430b86e2 0xd9e1b88bba86a7))) (q (q (w 0x2dfa1c0c3711801 0xdc462843a786e2 0xa561b88294879f 0x25ca1fac371198d) (w 0xdc466f446386e2 0x11ce1b88cee88cb 0x289223ec37119a9 0xdc43e9448986e2)) (q (w 0xdc61b88a04894f 0x34d2254c2b7151d 0x89c68944ab844e 0x138632b880e895b) (w 0x107201fc183007d 0x128c270432f865e 0x1556005876e89c3 0x203c5888b01194d))))) (q (q (q (q (w 0x126420984a30942 0x164e32b81830002 0xcba096c12d10c5 0xe00180df0452) (w 0x4e454581dd0d85 0x57c20e822704c6 0x39c414815b0032 0x1b1c38280030cca)) (q (w 0x179c24f849b19da 0x1e4c35c86e70502 0x205c3c389c11242 0xfdc1818457060e) (w 0x174c3c489590f6e 0xfc21d881707b6 0xe0c180010b26 0x128424189910fed))) (q (q (w 0x11dc32b80390946 0xe0c180010006 0x1da200cc0110e71 0xe60058011001e) (w 0x60c00084a31011 0x15ec0ed40018006 0x51c15a8a228007 0xb8a01fc22d079e)) (q (w 0x273c0b381b90006 0xe10d80790a5a 0x1552114c94717e9 0x1fd2197c011001e) (w 0x1b9c49a4555926a 0x2b722dbc7930b27 0x43fa460985a6 0x8bc231460f8946)))) (q (q (q (w 0xadc12d82570352 0x1a361b389888353 0x1fe2348c2b71016 0x4438a469399c2) (w 0xadc34646ab8016 0x1614272819c8d1b 0x6bc10a8147139e 0xdd4346855f0c7e)) (q (w 0x25ac1cd81050922 0x184c15b86d70352 0x1aee32d88448d5b 0x1a4a363c65b0d21) (w 0x1f4450389590f12 0x128c30786c70fee 0x10ec2f385d307b6 0x1264270861302b2))) (q (q (w 0x13842098ca689c3 0x183e26284ce89c3 0x171411789830c8d 0x11865a484608d27) (w 0x66005800f0031 0x1072363c21f0d9d 0x1314268441d8646 0x1076073841c8d97)) (q (w 0x612366c0f11329 0x20c2376c211042e 0xff2378c84900d6 0x1a3443b46ff93f6) (w 0xc2c2c24701958e 0x6a43f7470582e2 0x1c5606c8ac68e0f 0x93c4178831193a)))))))))) (q (q (q (w 0x1c1c3eb471d8002 0x203c34887f68e0f 0x32bc0018afe8edf 0x129c171477790c6) (w 0x217c3bcc2d30436 0x196c3bb81a9109a 0x1cf43bec4c30eef 0x246c4138921016e)) (q (w 0x195c38e843b0bce 0x1e443a2877c8f1b 0x1437582850fe6 0x10ec05b87070182) (w 0x195c38e800108ae 0x1c1e68f88628dd7 0x213406b80b11a29 0x196c3bb87070e02))) (q (w 0x1ba433180150986 0x1cfc3c487f3050a 0x37437583fb12b2 0x36432d876f01c6) (w 0xf6c1f886570f1a 0x422b843b0ba6 0x94c1290e3a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,9408974517202610200745),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,80273342496796),(11,2150158273491421285300415744196626),(12,1135026966690889852),(17,130868728892618215167950853),(18,103366240837765),(24,896324638145159302),(28,1035947774888738918),(31,1148539963052564649),(33,9297983254904349687932),(34,130868802688602808906743815),(38,113262449844367),(39,1148538315999994054),(40,1035941177416278159),(44,14295670953),(53,140204712902839),(70,108313439215748),(76,131954817769489),(78,1144045712428351662),(80,46732801196053),(83,1148557008099377206),(87,959367338091937924),(99,93089354384378223936118804),(102,119860593524752),(106,1148544910854865065),(125,8458527408431780868292013197697044),(127,1900382778440186671201445867715959339278727740152667586564),(137,139100368961684),(138,886400735498763035595321565225),(143,19608161693956502602547372067463077910),(145,815247201072742524),(148,5172326446394919263431887212167220),(150,8191165085937522098228),(151,1139543211641372845),(152,140204713033911),(153,1148555360108077246),(159,98962422554676),(162,247607956756593339174915981316),(172,140204511576247),(175,108203325431501441642864647),(178,262460819745340580137078677510),(179,17114325164),(194,12483674284),(195,32705069114394032561562431790843370025581464289321),(201,999917878961823879),(204,93998336402091954316001318),(212,1148557005348479124),(213,1040435979809554582),(214,37480611392548597035008028),(217,72846562326915467196104877),(218,138551150149807),(219,999917878961578119),(220,9298244511517264707756),(227,130870204740245898366582796),(237,12685058222),(239,105015844151461),(240,13503521126143398363185),(241,140200551833772),(242,16980091054),(244,93696104703966975552249871),(247,126941269622481847775969294),(249,8892402629995650343087),(252,17282053251296826546201529867038933014),(256,252563344724350999821138575364),(259,14610298719827592028177),(261,1080980464439009321),(262,33853833920188962826453008),(270,76473413518675959879155880),(273,139100905971886),(276,103064726547790922779271190),(277,1148518522441531542),(289,841827035254919523731119710245),(290,11363464596172608667668),(295,11274756136),(304,1148518522240204950),(305,11437260579666835849238),(309,93696104703966975753502742),(313,105014636109975),(324,39555880296571695595952518348562627324733364183078),(325,9408924972107942928520),(326,1139531664621707438),(327,76473450466230945212580028),(328,140203907727537),(329,124826092160020613624643610),(330,1139548159443722414),(339,9335178533707510620334),(342,65894427121819315724681364),(349,1139543211641315501),(350,1148548759615365286),(363,140203907596460),(364,140203236188335),(370,1491011),(374,224307217989731),(375,108311694327940),(376,109411205955716),(377,116008275722372),(378,124804368744580),(380,140204713058485),(388,487333532955966191557898434356806246760452),(389,140204713058494),(393,136353804632183),(394,112163609419908),(395,116561655931045),(396,14832672917),(404,108202698242201285713911815),(406,12027664488512367419398),(407,981897982156111924),(416,119309763797158),(417,963883583378350217),(418,1035941177416278150),(419,1035945575865442438),(422,9298064316948259307644),(424,1866199586675493380595453123526664),(425,16174760113),(435,1148557009375191221),(436,15053020595190753755202),(438,112709740839044),(440,9408695262137929769110),(441,113809252466820),(443,93998262389909286474367012),(444,120406322233476),(445,972894627433259077),(446,127008023060627),(448,140203907670193),(449,3791284591385592259339281184908107224923029508),(458,139101979844796),(460,9298140916629932490885),(466,108203214755541699263078479),(467,8043748802220925706372),(480,99135754527531525179252804),(485,812122821762932697843544236040),(487,1148539963052540076),(491,1022438075987951764),(498,762606126775057607192802918405),(506,1148557009173799084),(508,12544200349672429617172),(511,129661574212671980068962324),(512,307042983687456031321362907180),(513,389300641935207681905832873525591345864708),(524,12617996333166656798742),(526,846786653429897554816993255431),(527,9408812373322977894598),(528,128150822743997068924469279),(544,846787561231098438158222172230),(550,124825944775242850415198246),(554,732897077100375133605813624840),(555,67),(560,59488916131983744046680402108340305943),(561,12483698857),(562,77078319244940828550234284),(563,126035018123768025208995866),(567,119309293969577),(569,855784546058444950),(574,71939646596761015184359593),(580,1040433780048076967),(585,16913244372),(587,3088737),(595,1148557009375183037),(596,139102986346644),(597,68627683121562325692540198312999313446),(598,1022574140041488761575499587639),(603,17047478486),(605,13208364209366676987945),(606,120960709206197),(611,13208413748962578186278),(612,1884387),(624,544992735892529237),(625,13023824702788266934294),(650,1080990362527146057),(671,15237542093418975084594),(672,93091014622876103306788905),(673,792726454290939941),(674,8560262142083443769477),(675,812120101569158104334538973254),(677,107599010140684363347304516),(681,13429788193594314162220),(682,767573602451372307655170629672),(687,131957301805228),(688,138554371571884),(690,107900356057288093106585673),(691,108203214796074095909396553),(694,314470321470415540720478142508),(695,13503521126143398363182),(696,13503584177088541343790),(706,1080995317645164718),(707,1144045712428294318),(710,2353017036080536666313911580565512),(713,130869429986006400537894943),(731,113944468511401592092008479),(735,129359564235807841105625138),(743,16912425077),(753,139653412757623),(772,1148550411030290604),(775,107598678076773038438522916),(776,815232904736833590),(790,7220825052424906872822396629721109),(805,2150128559605231334346751075393563),(807,3166850113202627131669033295454382120826470417),(815,1751936540138848260),(816,841875393616009304790371287060),(817,1769950938648330244),(818,1787965337157812228),(819,7261357684282834028440857761620004),(820,124521868339641412000743429),(821,1823994134176776196),(822,1842008532686258180),(823,7748447747163028619411),(824,7261357684282907819923501408944169),(825,1032474637598514425730978979908),(826,2089320948503085798942478038278166),(827,3514653),(828,1769972931565568044),(829,3547445),(830,38387674831768577091616788),(831,126034501461787381667758092),(832,7261949424761318277199185171636231),(833,9924825742699498405954),(834,3350799),(835,3547409),(836,933435202624956471990024454166),(837,3186967),(838,1148557009375109289),(840,9408978987814740688926),(841,77077913330979720920457388),(842,3416349),(843,2352987313126665153439487945244684),(844,1143996227424780340),(845,3547421),(846,3383583),(847,131403921899695),(848,3514655),(849,3547423),(850,231981141728482844655400983932343267865469223761395716),(851,122610379309262),(852,262470492037476332790507159556),(853,8043708269822064246824),(854,9408979010357615304873),(855,3252519),(856,32702415020820246538968495897277609186466591842308),(859,3481897),(860,3547433),(861,131952670613544),(862,307042983687519092713074475052),(863,1783483730447679532),(864,14499618272979467206722),(865,1819512527466643500),(866,36572293687334791633207316),(867,126037121178707512993267794),(868,124826092304153396034289690),(869,107598678058758090038738980),(870,104465886945415),(871,126035018231867610875183154),(872,2109625644956638050465994297081897),(874,3416373),(875,140204712886453),(878,1139540462325563580),(879,2548009),(883,3547447),(886,132503634845865),(888,9408839369076446249000),(889,221502997050040155056564727992885249834809685857943558),(890,3350845),(891,13208413752811003355174),(892,3187055),(893,1022566885453503851782761398294),(894,2109620692288900960889202582781972),(895,19275915527383199544349388335835807764),(898,5172640918831972996842655751413927),(899,9297834622371274080308),(902,3449161),(903,3481929),(904,3514697),(905,3219821),(906,140200014946327),(907,14610298737421724516418),(908,80273342496868),(909,900800198816596040),(912,2941269),(913,63140865368410444705342629295335899156),(915,2535551290943898797158613677056029),(917,1148557005482770607),(919,959382182841196677),(921,21103725755664602793293956060455157782),(923,954843394345042004),(924,1134987379439861884),(925,1143994578694602878),(930,3514721),(931,1080944183911415920),(933,963850593599782998),(934,819735405523927094),(936,3514711),(937,3121509),(938,93997708987587075187818537),(941,2941225),(943,3449191),(944,3481959),(948,1035908187637710950),(954,3434472669205577010997255577311419464090288134),(956,1148557009375125673),(957,3088727),(959,4685864854623749578781),(960,1139531116745236680),(961,31133566489239492302766102),(962,7221300422609028972431230869250068),(965,3449209),(970,107598382910851808959569961),(971,1032473428561865710277509947433),(972,109959283810345),(974,3416445),(975,815249400364433545),(976,12617900199),(977,3383679),(978,1117012568181407864),(987,102762421323925919114084425),(990,108314177495172),(995,262468981064678267941168398340),(1006,1116993323036344440),(1017,13872496536164938457144),(1021,140200014823574),(1022,80273342496798),(1033,76775681939149551442460846),(1034,1040449725517078678),(1035,13872496534515737878569),(1036,8560329705973257527465),(1037,1085494515534733448),(1038,16711999689),(1039,36573991003988746660413476),(1040,140204712763580),(1041,126035128849273411341033549),(1042,631424382328659081766752018552),(1043,36573474445607390108893204),(1045,2353014560199572512209739983388680),(1046,8376892688969619483514553105850423),(1050,103669742742809814099181590),(1057,2089338281477209058700046337982537),(1064,136355548995704),(1075,140204511731887),(1076,1139548160584810669),(1087,12818784323),(1088,1139548160786137292),(1090,70124339162745081489850500),(1093,1040432131183288470),(1094,14228070517),(1095,117110136520868),(1096,59489240650537402473218025833338626086),(1097,118760477474949),(1099,8486403092793753395252),(1101,1116972980930379896),(1103,999919528296767638),(1105,65969876167093161339265914265216925700),(1111,881448370657337264749968433157),(1120,17613609726801645310645872814238875652),(1128,56830784621826346681037256820187799574),(1135,812120101089506725772310945809),(1141,119989097627488584571437060),(1147,108203214755541699262930991),(1149,8458230324885248585012813404741705),(1151,881448370657337257603008897060),(1153,968384432145875092),(1160,116561655308377),(1161,12618036868861838114889),(1162,12618036865563303231567),(1163,117661972242521),(1164,104465887043734),(1165,103367511432038939215175702),(1167,3416421),(1168,3383639),(1169,849261022830813648246136184902),(1170,59489240650537402473281076778280206358),(1171,3383607),(1172,1071984270166614182),(1173,140203706269907),(1174,1144024264971296837),(1175,12483518613),(1176,12617996333166656643094),(1177,93696104730989123407880214),(1178,93694961032856553415680031),(1179,140204713017564),(1180,287233222348656069942127542292),(1181,7969952822025367494789),(1182,108203214782563847118823494),(1183,136903760969800),(1184,119305065365576),(1185,140204712886460),(1186,990910679573217461),(1187,2810197),(1188,389300641935232441916208542080267184160785),(1189,103669669072943054303297556),(1190,8191327264457542975623),(1191,2941271),(1192,972894627567829125),(1193,3088693),(1194,136903694819497),(1195,999917328065257622),(1196,3416405),(1197,1535779156154581072),(1198,28413151353713250357772308),(1199,1855534729697886288),(1200,1544786355409322064),(1201,11363739315200122454036),(1202,8523368657784919367830),(1203,36573474445606290262097940),(1204,9335025395928628043977),(1205,140204713017532),(1206,8191327264457543041159),(1207,977381180335259702),(1208,104465885880343),(1210,977380083239551028),(1211,954868135906754644),(1212,6024190124117173855499940625031209),(1213,1116974629257904180),(1214,139104060145843),(1216,262470492037476332793191841836),(1218,824256599686299783),(1219,25390246441303524251942918),(1220,132503903371433),(1221,968384434159108228),(1222,139104999932085),(1223,7221164292122016912313637610954820),(1228,881448370657337264749968695332),(1229,139654620700759),(1231,8560262140434176327816),(1233,2793781),(1234,103065206019002957306298388),(1235,19275591001400993670928681107156402196),(1236,119310501478486),(1237,119305065381960),(1238,2924885),(1239,19275915559573569796066474858350149652),(1240,855784546259771542),(1242,128150748948012475185659933),(1243,3514709),(1244,1785062519713513823478733091405844),(1245,1085495064887853192),(1246,139102986403949),(1247,3088725),(1248,3383655),(1249,2941285),(1250,8191327264456335212694),(1251,107900983300638041969311782),(1252,100616455241779),(1253,118211795779765),(1254,8892375573760652378248),(1255,1044934630963486856),(1256,9335137996364538290345),(1257,10478313616807741784076),(1258,8892402627794479456421),(1259,8892402610751847866504),(1260,12618117933655130685462),(1261,1085478022457639048),(1262,972895730301067411),(1263,93091568128783305247465492),(1264,2892105),(1265,106691540900119108827791368),(1266,140204713033950),(1268,113945612209534162084184086),(1269,8744801622820511883400),(1271,93091568025198314727579684),(1273,100617461989524),(1274,7646755650474334818982092440109076),(1275,12618144951954360123462),(1276,1085497268139065425),(1278,93696104730989123407880230),(1279,124523196739434889154707524),(1280,732891939054749636707565772838),(1281,732894659137843769623208861734),(1283,12544182333624451244061),(1284,107598124629397786098835497),(1285,103366625961301253502320695),(1286,7748766872050519959116362566647870),(1287,1085498367650955437),(1288,140204578291884),(1289,103669742715787666243502102),(1290,1085498367650693229),(1291,972895731307823254),(1293,1085498367650693201),(1294,810694667070382132),(1295,900818887225417780),(1296,100617462030469),(1299,972895729294057607),(1300,119311306784854),(1301,131948442361897),(1303,812122821652252239999162458182),(1304,132504641413286),(1305,972894630923640979),(1306,99517749108884),(1307,99438428704291852191825940),(1308,13422698577),(1309,1785067471473744751977227037753366),(1310,140204713033918),(1311,119989023840511190087385094),(1312,70125667490469418257424520),(1313,732891031327367257607480066056),(1314,1080995317645303982),(1315,1080962874736451636),(1316,16712007881),(1317,819754094939283497),(1318,999917878962200759),(1319,139652204830804),(1320,2352974934330993490893130210467860),(1322,972895731307806868),(1323,1144046255204147305),(1324,1144024264971591785),(1325,2576083923407838528698169916964895),(1326,1085498367650930864),(1327,131954818097257),(1328,841837009925958029095454613524),(1329,1148550411634450633),(1330,102763306749625409193877524),(1331,1044935730676441223),(1332,16712081639),(1333,2393611563733162676467502080507924),(1334,103915996954748),(1335,103366241173525),(1336,103366643851432),(1337,136903760986196),(1338,109413689344135),(1339,1022574139598789428403421913126),(1340,69521204589670400959856808),(1341,8486452634044358377606),(1342,19275996696640531701773557191911440404),(1343,7221164273386064983183097988948036),(1344,70125667485961969869168776),(1345,1121528263174127700),(1346,8781695141205641715878),(1347,100617259638807),(1348,3481957),(1350,136905372786904),(1352,6896645719727638112269359454502980),(1353,127005875388591),(1354,140200014921894),(1355,1035937876733272169),(1356,139652943814862),(1357,8855401035659521876039),(1358,140200014946470),(1359,841874185612567443835707891794),(1360,262463237744553761983627837444),(1361,972894631594852533),(1362,9408911461310067622054),(1363,99139185693987379016704008),(1364,124806717800596),(1365,13208332683068834390054),(1366,1148555356685082799),(1367,792726454156722215),(1368,812120101089506725772176728081),(1369,131949516365865),(1370,1040432131183132807),(1371,1080963973643952151),(1373,140204511314031),(1374,108203214782563847118823462),(1375,117659959222405),(1377,126451958226985),(1378,12618117933655130808342),(1379,140200014946454),(1381,815249400364433540),(1382,103367511432038389325045782),(1383,102763306749625409194074141),(1384,103669226351082535891025928),(1385,7969952822021810364549),(1386,846786653983331405525146026057),(1387,1116992775226073129),(1388,1116992766971650089),(1389,7969930299079092404295),(1391,1080973869852729385),(1392,1135007169977704471),(1393,1035927976699158551),(1394,1135017065582338117),(1395,1080990362527146085),(1396,65289927250955013417255044),(1397,12080586869),(1398,626473226597632962875423891666),(1399,1135017065582633065),(1400,990909030103941189),(1401,103366241173637),(1402,136354877857879),(1403,139654620749944),(1404,99136086640982995342229512),(1405,8458230324885248585012813404741700),(1406,131957301944485),(1407,138551887888465),(1408,140204712902846),(1409,1139531664621740200),(1410,1130522268155822230),(1411,13208332683068297371689),(1413,136347026006057),(1414,12544308437712955416644),(1415,1139511323186798761),(1417,131957301944492),(1418,77078171589914098054824056),(1419,77078356169944824760729720),(1420,139102986404027),(1422,9408812373322977894601),(1423,77078356169943726322843768),(1424,767558489734897463723628347399),(1425,1144034165945630846),(1426,107598235332395619655786537),(1427,76774722469722402436710526),(1428,9408965509455546138830),(1429,990910679573217301),(1430,138553432187084),(1431,139652943691981),(1432,1148557009375166637),(1433,299616552156315041901262053417),(1434,1040453574143418569),(1436,60487094653075555714904357878188310569),(1437,103366375415956),(1438,999917329072070806),(1440,13134604256868827963428),(1442,767558489734897463724165423142),(1443,4650168178185767948605416452004964240816775205),(1444,108203214755541699262603271),(1445,108203214755541699464142895),(1446,2821208983888179509052604793894511934878162985),(1447,139100503318676),(1448,9408924972660920287408),(1449,107598678076773038438522948),(1450,140204713017525),(1451,139100503318692),(1452,140200350507184),(1454,990861195576434740),(1455,1148550411634589886),(1456,8781695141208057897161),(1457,9408924972110828986569),(1458,2039897),(1459,108312969494662),(1460,89464347826474012186419205),(1461,116561924366501),(1462,119860593524836),(1463,1040449725718405270),(1464,886400735498763035597402202185),(1465,9408924972660920205478),(1466,9298140916629932490900),(1467,3088743),(1468,108505556953967340825542712),(1469,1148557009375109293),(1470,1148557009375518910),(1472,8892375605650314944687),(1473,981902380337037398),(1474,103366375375023),(1475,77077913371529712034717864),(1476,7969952817076222886035),(1477,7969961829224622252167),(1478,17046642788),(1479,15827729787694709129230),(1480,1044935730206638215),(1482,9408911456363473461446),(1483,9408924972109419585712),(1484,9371702663459204046949),(1486,1144032512986611838),(1487,9150670547930928717944),(1488,7969952822025300115588),(1489,139654889193593),(1490,1139548160852983981),(1492,9408857413717297979570),(1494,2941239),(1495,108505446021268330798006310),(1496,100617260548135),(1497,7969898762885376688276),(1498,930967483902603376592316440617),(1500,8486358058452854882472),(1502,138000857333908),(1503,9408924972659309617328),(1504,7646760607675248525644175455338518),(1505,9335133486716254838949),(1506,1873549128207368272),(1507,108202698242201285109932073),(1508,1080983771162443888),(1509,881448370804924729788667142221),(1510,70125667467949770584162437),(1511,70125667485961969869062276),(1512,70126220951332925597876358),(1513,70125925758396699048984712),(1514,70125667485965818562945222),(1515,16711753897),(1516,9408979020254428250318),(1517,8191327264457543311495),(1518,8523395679932774531204),(1519,1148555360107741359),(1520,1148557009375371469),(1521,107599010100150317097787465),(1523,107900909459610304393134148),(1524,767558491468895913001336619015),(1525,14462814868921438027822),(1526,16712081577),(1527,855784546461147305),(1528,116560313360519),(1529,9408924972110828871878),(1530,103366958002694580072947734),(1531,1076488417469587590),(1532,2040023),(1533,1085498367919128657),(1534,77078245453459832895422638),(1535,1035950524204638342),(1537,130870499888153826834022420),(1538,7261394823392441142168785078640663),(1539,139654083887225),(1540,131952670662696),(1541,9187527997932727951400),(1542,138549740380200),(1543,972878136772558983),(1544,999917878962176183),(1545,1080956277666684968),(1548,138549740314664),(1549,855784546259615879),(1550,103366958029716727928528918),(1551,107598567378292547061915721),(1552,131404995559591),(1553,972895730301067430),(1554,126036715197197359828607016),(1555,8855513643798457016494),(1556,139649252040744),(1557,950370032092782724),(1558,1035950523265114246),(1559,569517707998579934010404946054),(1560,8486358058453056209064),(1561,136350717157416),(1562,103367622112502831582208031),(1563,2089338279360887753966861708214294),(1564,7859218307238809895077),(1565,107598678058756990325727277),(1566,8855193826645483528232),(1567,19608465930102068645621777045735596052),(1568,19608465930102068645621777045601361942),(1569,104465886789671),(1570,756652569845366807),(1571,1121515615501860904),(1572,1148557005952614573),(1573,119309629563044),(1574,19608344260406572436277187413438677014),(1575,2576153250166027710283027342082068),(1577,124523196739434889154707464),(1578,12544240884268099248148),(1579,107598678099293235598630948),(1580,1044931882184417413),(1581,3088695),(1582,990910679573217413),(1583,139102516601013),(1584,887312492832915590),(1585,999919528229519510),(1586,2040009),(1587,103065206037019005284663316),(1588,2039913),(1589,1148550411030347951),(1590,8781695141208057831625),(1591,9408884439714182586569),(1592,1148555360108077278),(1593,14631280795),(1594,100616455241875),(1595,972888031773245588),(1596,9408879933364501004454),(1597,19275996696640531701629421660118761508),(1598,20106622192376148360051614625915256854),(1599,972895731106570390),(1600,20273120547284908781218140492195577876),(1601,76775017775289307506557078),(1602,9371927892924904915094),(1603,16712081609),(1604,2040021),(1605,999917878961954963),(1606,762606126775057607192803090452),(1607,77077913403062605470744752),(1608,999917878962176135),(1609,131957301747884),(1610,2393557084698699248605933741490198),(1611,972895731106242695),(1612,1044931881915957383),(1613,1139528917520589001),(1614,36573843389496063554945046),(1615,139102986592444),(1616,139654889914454),(1617,1085495064887869575),(1618,113643491678315717419524149),(1619,17047404639),(1620,93091568025198314727579668),(1621,117112149426308),(1622,118209647952019),(1623,16913399929),(1624,66801121450496542247518344),(1625,139104999809221),(1626,19275591001400993670946697155134767124),(1627,140201759989950),(1628,7969930299079227113605),(1629,8781695141207319584934),(1630,999919528296767623),(1631,139650191532151),(1632,981901280825409620),(1633,138555109081201),(1634,1044931881915957381),(1636,56830784658964547859598668365763633174),(1638,255046176938117856474140295190),(1639,139104060407987),(1640,2039957),(1641,100617260753065),(1643,972895731106496695),(1644,139654889177209),(1645,118210252169394),(1646,116010624778388),(1649,104466155495590),(1650,17047715961),(1651,118211661512887),(1652,139102985756733),(1653,8560329705974398263431),(1654,14610298740171107565634),(1656,17614096571487847391846150224063021060),(1657,120960574890117),(1659,1071984270166999175),(1660,118209782366374),(1661,767558491468922935149192454185),(1662,118210252169382),(1663,314467903544836201234215338025),(1664,2089320948503085798942478038278175),(1665,846786653651262990050518294547),(1666,972895731307405448),(1667,212949263467218831024366600196),(1668,881444743842984925567394422825),(1670,1035941177416278183),(1671,255046176864326375480163336233),(1672,19608344260406572546786495825784938534),(1674,140200014921878),(1677,9408924972109151125670),(1679,9297974247153996890166),(1682,100617260728470),(1683,8892371099300029391014),(1685,138000991617174),(1686,28318010464897041616727438137292993056726893772804),(1688,9408979020254427988142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f643f787790fd5 0x30c142c65b0cae 0x464e8827049e 0x1fcc61287888dd3) (w 0x421d83db049e 0x69c0e683708dd7 0x14b4169807905c6 0x32bc43d8aff0436)) (q (w 0xe5c5b547018cae 0x14b41af81a70b4e 0x86c1e4886b00f2 0x1c761df88770f76) (w 0x9ec1dd81fb0e09 0x1c74169806b147a 0xc6c32d84c30e02 0x2564490873f082e))) (q (q (w 0xfc41428a070e3e 0x1c0621d85e707b6 0x2c0451e83bb0969 0xdc60f183708e0b) (w 0x1ba406c87010dd5 0x414287d48dd3 0x1bae2968360850b 0x4a437484830509)) (q (w 0x93c6228c9c8253 0xa1627081290002 0x218c657800315c9 0x139c1a346e98cae) (w 0x276c1af85a500ae 0x214c03c852d177e 0x130c3dc83bf0792 0x1ba40d4885f0436)))) (q (q (q (w 0x256439e83f705ee 0x9fc3968921016e 0x104c64e891b104e 0x10ec2f385d307b6) (w 0x195c57044e78cb6 0x32944df8a068dd3 0x1ba434887d10fee 0xf6c32d84e701ca)) (q (w 0x139e12e843b0ba6 0x1a463f786d70fad 0x9fc64e80e50fa1 0x11dc24084830d22) (w 0xa14270812909ce 0x440078012850b 0x73431740138016 0x14b410b8559034e))) (q (q (w 0x136c2c58c568d23 0x119e30384668dd3 0x222a021c04310f5 0x85c2d04607846a) (w 0x1aaa380c5210ae6 0xb340c246ab801e 0x1dbe1718b850e3b 0x1dde58782b70436)) (q (w 0x195c32d890f1212 0x3041e286a88efb 0x2540488111021a 0x4ac09388270986) (w 0x1f3c40882bf0906 0xadc10d82e30fe2 0x243c48486a30e7a 0x195c32d87351242))))) (q (q (q (q (w 0x138421d85e71236 0xa14000884b1142 0x212c3be887c8f1b 0x20423bec8650002) (w 0x1e343be878f81ca 0x2daa3bec28510ca 0x169c0d3835f0aae 0xf2445b80790a5a)) (q (w 0x130c10d831b077e 0x248439f8909082e 0x281c38f89590cb6 0xfc43f887cf0906) (w 0x243c21d85e707b6 0x1384000884b0cae 0x1cea142c77d050a 0x172440c435f8c0e))) (q (q (w 0x149c3c6c88b0efb 0xa1632882848f37 0x1c723e9c15504d9 0x2c3c366871d85a2) (w 0x5ac036819c8fe7 0x20a64ac8a909013 0x33c2444c1530339 0xa94126491d85fe)) (q (w 0x26bc26985bb0d7a 0x1c9454487290cf6 0x14843c6497387fa 0x25fe35787168f1b) (w 0x23a24c1c3d10139 0x14ec0aa817109ba 0xfc48049918a7a 0x4420849910ea)))) (q (q (q (w 0xfe142885d0ca2 0x1d8c3a887151589 0x21d401f8a9d1322 0x217400088410bce) (w 0xfe14286511202 0xfc432b86ad11f9 0x240442e80011082 0x1c5624c82850ca2)) (q (w 0x195c5ae847709cd 0x1944480803f0e2a 0x600082851082 0x884652853f0f0d) (w 0x19440948900807f 0x10ec000803f09c2 0xa141ed85d30bce 0xfe251880c8003))) (q (q (w 0x8aa094c30f06b9 0x28d4692422b8fba 0x334c0ed4285845a 0x51c0a5822a8877) (w 0x1f744c2889a8457 0x2fba270c0cf0192 0x95c51a81db0e3a 0x8b421d44e7845a)) (q (w 0xd0e1a181a48877 0x17fa270c22d09c1 0x128c48d45258a4a 0x15f42d1453f81ca) (w 0x1d8e036889a8e2b 0x8a61ed82290f6d 0x1ce243ac52b10ed 0x2a424c2c07300da)))))) (q (q (q (q (q (w 0x26462ee8a7f135a 0x264e410855f12d5 0x26562ee8be709a1 0x2dc24cbc5dd14f9) (w 0x51c0c2494f929e 0x267612b825b045e 0x15a62b4816109b9 0xfda442c8850349)) (q (w 0x10724c7c5dd131e 0x10761ed87b7128e 0x1384115843b04b5 0x226a115c64d121a) (w 0x28845a787f30192 0x443c822b1216 0x180408384e68457 0x21d42ff443b8456))) (q (q (w 0x1382273c65909c3 0x41c0d444e18ca6 0x138443e86010fe7 0x8ac21d84e710f6) (w 0x10ee55f88928457 0x130c1e480031165 0x128c48d89210e7a 0x17d440687cb01ca)) (q (w 0x19644868905086e 0x430e864d0902 0x87c3e989da8007 0x22cc12b86e700f2) (w 0x246c08f80b70e6a 0x177424180e5189e 0x238c3f682bf101a 0x1284482821b05c6)))) (q (q (q (w 0xadc21b85f50ca6 0x139e234849089c3 0x25ac35688758736 0x138448686ad8dae) (w 0x2a42270c2b707e2 0x238c449c5dd05fa 0x29aa4d0c2b71166 0x10dc47185dd007e)) (q (w 0x242a4d6c6d708ee 0x8ac000800309c2 0x202c07282288007 0x120432c88ed11c2) (w 0x2b8411449b3886e 0x23c447287ef0906 0x26ce21b825d1366 0x22d44dfc6591161))) (q (q (w 0x14945eb8bed1366 0x1cb2115c0030456 0x177417e82b71052 0x23b445888e11226) (w 0x14941ed8bd717da 0x20a632984a1086e 0xf6c4968cd11321 0x2f5c41482b7086e)) (q (w 0x1fcc473822b0006 0xc11588290c02 0x8ae2bd81b88007 0x2182414cbed10bd) (w 0x26ce000800317da 0x225c1e389231225 0x17fc09f852f10a6 0x2164292885b086e))))) (q (q (q (q (w 0x217c000886107b6 0x2d1a001c0031366 0x2fd43c1872d12b2 0xbf421c85e107b6) (w 0x8f42684783898a 0x256448f86cf07fa 0x1bb41a1423d8bc2 0x1e341198929076e)) (q (w 0x265a1a1c1711116 0xeb41a346ed816e 0x1aa23c6c36106ca 0x4d462b48978646) (w 0x24a64a789129247 0x244a4a7ca7505e1 0xf6c4214947928e 0x2a0418d867c9087))) (q (q (w 0xbf44a589129367 0xc8437f494b87b6 0x1bfe1ed82fd078e 0x69c0d181f10301) (w 0x8a430f84cc83e3 0x178426282fd0f06 0xf6c5fa872d123e 0x279e2f08cb48c3f)) (q (w 0x1f2c50383c912b5 0x2034251895b8fda 0x27b600083db0902 0x30c4f8c0d914d5) (w 0x2bd40e687ed06e2 0x1784169828b05c6 0x30c3f6428b8436 0xc4c0728a6b13f7)))) (q (q (q (w 0x2034251828b10f2 0x69c240864d121a 0x27b445980790a5a 0x42f084130436) (w 0x4001890b10a2 0x27b61e985a68517 0x1c6a145c4370515 0x25fa502c0ed01e2)) (q (w 0x127c24d846117c6 0x33b40a1866492ff 0x210c5f1899501be 0x107417e84c50c3e) (w 0x1edc3928a890bea 0x23b220ec3db0902 0x19644cac52517da 0x1abc6764a198516))) (q (q (w 0x187c4bf88428d5f 0x17c4262841d0642 0x1c7c4e080030306 0xf6c3db87251512) (w 0x107622b8a190902 0x26fa30fc0c30fbd 0x190a4bfcbd717da 0x83c0b38641148a)) (q (w 0x10744bf49bf842a 0x30c3f2441d8516 0x28665f6828a92ff 0x107450c865911c1) (w 0x28665f68906883b 0x23c43f780c30dfe 0x2f5c45a85e10a4a 0xa2c001841d11ca))))))) (q (q (q (q (q (q (w 0xcac19386a88517 0xa2e21b828a883b 0xff2354ca3715f1 0x256412583830042) (w 0x5a010c5e10daa 0x20d448d438388f2 0x26bc2dd824c8dff 0xff44d188358bc2)) (q (w 0x2886000803e9347 0x2034511c0e510f1 0x28b63298904944b 0x1cb44ac8a070fd9) (w 0x28de1ed899b1236 0x149c06a831b0ef9 0x22cc57a83130832 0x1c7c4ad8a6b1242))) (q (q (w 0x1fb40618a070906 0x17841ed8413146e 0x35651080010006 0x5541fd87211579) (w 0x275c0d284770ac6 0x22cc03c852d0d22 0x1c0457a88ef1296 0x21e41b88559042e)) (q (w 0x23ba348c00107b6 0x5c44cd8563157a 0x1a4429685a502aa 0xf34482821b13b6) (w 0x22cc2618079077e 0x25644ad89c10e7e 0x281c24187cb0e3e 0x17841ed88790fda)))) (q (q (q (w 0x2032348c00113f6 0x364348870181ca 0xa2c0018a2101aa 0x39451b40d58002) (w 0x128c61f428b901a 0x406a88e28d23 0x6b60e081ac81ab 0x1c8610d85590edd)) (q (w 0xbf43b7c66d05d9 0x17844f38c8105fe 0x256448f898e8efb 0x2fd43c1872d0c0a) (w 0x131417e85f107b6 0x8f4302898e8f07 0x1fc211ec959123e 0x158c4f2498f8186))) (q (q (w 0x1d745058b710932 0x131417e823d0e5a 0x275e19085f507b6 0x8f626282fd0479) (w 0x1dfc4edc72d0fca 0x12841ed83211226 0x194c4ca49fb8bda 0xf0c357499593f6)) (q (w 0x1d741a7891308c2 0xbf411e870b0e5a 0x60c1ed84c50f06 0x118619085f10006) (w 0x29c5038499128d 0xf6c23088e70fca 0x26c42c244618006 0x184c32081030776))))) (q (q (q (q (w 0x23cc169860100d6 0x17fc295846110e6 0xc2928457132a 0x256404c8bc488c3) (w 0x120c50387bf0946 0x17fc29787df0ffe 0xc1ed846117da 0x1dfc4ed89f688c3)) (q (w 0xc23085f507b6 0x275c3c7452f8642 0x30c34846af8f06 0x1abc3f288050906) (w 0x17d400185e10a5e 0x281c3f3452f88c2 0x128c20d872d12b2 0xf6c2978ae3100e))) (q (q (w 0x17d412e85250006 0x281c3ef452f88c2 0x128c20d872d12b2 0xf6c5eb87ff01ca) (w 0x1184001852f0bea 0x1174605860288c3 0x2704184452f906e 0x1bf436983070d5f)) (q (w 0x4f426289790496 0x1e0e13e82210bc2 0x1bcc4db847f07f5 0xf6c12489e70db6) (w 0x11fe13e82210bc2 0x624379c13b1a59 0x11fc14f82e3040a 0x33ec4fb82bf0586)))) (q (q (q (w 0x8437086b50e5a 0x17b41ed80df01ce 0x1e0c13e815d0442 0x11fe509841a8043) (w 0x11fc07280a10041 0x1284297815d04fa 0x8842f6845707b6 0x18d467d402188c2)) (q (w 0x1d843ea827d022a 0x27dc39a87310dce 0xc842f683db0efe 0x269a010c4610042) (w 0x14be2f0813d05fa 0x17fc35ac51d1811 0x5c4fb4783907e 0x1df4369860b1242))) (q (q (w 0x17841ed824913ce 0xe0c1fe477d8bda 0x24844db89f707f6 0xe0e1ed86d30db6) (w 0x1c7c37384ad0de5 0x105a256c27d0e52 0x183400b85bf0ea2 0xfec1fe82ab08f2)) (q (w 0xbb437784ad140e 0x70409d866d0cbe 0x39c3be83830496 0x12842f685e101be) (w 0xf6c110827d0a5e 0x9240d6824a802f 0xb0c16487350cf6 0x29ac37f891b0906)))))) (q (q (q (q (q (w 0x8842f685e1002e 0x28200bc27d0942 0xb2c3e840a181ca 0x30c05086ff035b) (w 0x12843c1827d002e 0x17b422b84610c3a 0xfea00bc0210442 0x20da050c13d134a)) (q (w 0x12b2161c83f103a 0x924125813b0ede 0x9f411087290cf6 0xe0e50387d085db) (w 0x1f9a176c5e105da 0xe0a23cc7df103a 0x4f412586db136e 0x17b42f083db05da))) (q (q (w 0x39406f827d0442 0x120c0d642ed81ce 0x17841768a6b0dfe 0x9f425082210bda) (w 0xbb632988b0835b 0xb0c0d680c308f1 0x115c2308021002e 0x21cc40e886a802f)) (q (w 0x6b628e87e68043 0x17fc0d686530fd5 0x20fa161c0c3035b 0x147417643838d6a) (w 0x17fc300845d1156 0xf2e03483ca85db 0x3a223cc3c91561 0x1d9c05481110d16)))) (q (q (q (w 0x194c4b985530d92 0x11dc0d686dd06fe 0x70c2d9829f0c5e 0x1e5450488350a92) (w 0x115c30e83f1027a 0x2a2438f87290cf6 0x178417e83fd0e4a 0x106c1e083230706)) (q (w 0x1c94490870f13ee 0xf6c17e83fd0e3e 0x12842ff85ed0bc2 0x147446d40a985da) (w 0x2a432988e101d3 0x118400b82c30bfe 0x180422e87de802f 0x244c11e872c8153))) (q (q (w 0x1f9406183db0152 0x30c00b85ed0942 0x182c08886c8835b 0x1ffc161c0dd083a) (w 0x20dc59288af0606 0x1c94544860108ba 0x281c3bf8a6b0e3e 0xf6c26280a90906)) (q (w 0x12842f685e108c2 0x180422e88a885db 0x1dfc3f242ed85da 0x128417683211296) (w 0x6b400b85e108ae 0x1d3c35c86ae802f 0x131409e84cf0eb2 0x166c14841ad8442))))) (q (q (q (q (w 0x11dc2b2879485db 0xbf44b589430a92 0x59c2c086408707 0xae43f383c183ca) (w 0xe0c3f243fd8c26 0x1eca1fec3fd0faa 0x8f43ea870b08f2 0x17c406183db05fa)) (q (w 0xf6c4c783fd0fca 0x8f623080c30152 0x11a413e81590041 0x250c2a484910f0a) (w 0x86309896b1042 0x22a401082b90781 0x184c300845d1156 0x18fc2ca8b288043))) (q (q (w 0x250c248837508d2 0xff6309896b1042 0xae40b3830b0a69 0x2a2401084d507fa) (w 0x281c39487250cf6 0x17fc22e8837116e 0x2a41ed83f10c02 0x1aa403487ce8043)) (q (w 0x178428e892d1212 0x329c48940a98692 0x1fc4503871f1242 0x2a447983db0826) (w 0x17fc01083db1096 0x29c49a88048153 0x8e41ed83831496 0x1bc21c1c61302b2)))) (q (q (q (w 0x1b9c1c1824f0aaa 0xfec3218729057e 0x250c248847708d2 0x18741ed83f11042) (w 0x268a1c1c6130bc2 0x12b62f082fd027a 0xae430983c111b5 0x12b41e0883e8a5f)) (q (w 0xe0c14f82b90a5e 0x17fa1c1c61307b6 0x256450343c187fa 0x2c0424c84170e5a) (w 0x17c41ed83fd82ce 0xf6c25687e50572 0x13541e0829f0642 0xff43ea44ad87e2))) (q (q (w 0xc841e082b9095a 0x2a41c184d50be2 0x8f401083db07e2 0x12aa00bc01708c2) (w 0xeec5804021924e 0x9b2054c6130c82 0x147437388ab02ba 0x74448d855f0e6a)) (q (w 0x18a416580e50736 0x21ac10f85c50ffe 0x96c25085ed04ae 0x22dc15b8b4f0952) (w 0x17fc22e8975106e 0x217a11ec5f70c02 0x41c11e43838ca6 0x8f600b84610c02)))))))) (q (q (q (q (q (q (q (w 0x12a412d8bc304ad 0xbf44c843838706 0x1474074885b07fb 0x1c3c3b0818681d3) (w 0x13143968731123e 0x216450f89f70bba 0xc841a483db105e 0x296c0ae883c830f)) (q (w 0x87c1fe8611100a 0x3a4190818704ae 0x17fc30e83db0706 0x21941fe88e681d3) (w 0x217a074c3db01d2 0x61c329885b0a3a 0x17fc07482b710ca 0x5c230823d19a2))) (q (q (w 0x744083811281d3 0xadc17c896b1326 0x44e30085f712ea 0x17d425180e5023d) (w 0x4b43fb88590fae 0x41c15f846904b6 0x72c0e882e30922 0x250c1e08a691326)) (q (w 0x18c430e896b1042 0x47e1f881130c02 0x216c1e389611225 0x1904185858110be) (w 0x7940b3813f0906 0x47c15c82b70fae 0xf6c07486130226 0x26945034017802e)))) (q (q (q (w 0x2472074c5e10186 0x1e845dc411385ce 0x31c3ba411f84ea 0x9146748784825b) (w 0x61e06187e8827f 0x61c46e82fd132d 0xf6c300845d115a 0x61e00b853d0a72)) (q (w 0x23741fe82fd0dd9 0x8f629e853907b6 0x180411e845d1159 0x5c0c3885d056e) (w 0x61e0fd8584802f 0x59a11ec57509dd 0x31a400b42e78ab2 0xe0e30a862a802f))) (q (q (w 0x54a1e0c45d106d 0xb8c0cf8cc50572 0x1bfc23f82bf02aa 0xb9c4b543fd87b6) (w 0x1692255cb7d08c3 0x11a43d244ad8aea 0x9f407487ec8a5f 0x5c00083db0442)) (q (w 0x18c01140e9827a 0x1f2c100830700fa 0x1cfc06e84c30746 0x1ca44ac8a6b0082) (w 0x30c50384830efe 0x17741ed880d0fda 0x8e2f6803f027a 0x872020c48313e1))))) (q (q (q (q (w 0x79438282e308d2 0x1ac16982d916fa 0x3a443c8023121a 0x211c47784570826) (w 0x18e00b800101aa 0xa9c17181ff0b49 0xf34482851f06a6 0x95c26185c5077e)) (q (w 0x29ac49080b70e7a 0xadc2fa80e51236 0x5e444d40e98946 0x33c06480fd04f2) (w 0x3a443c8b4f045a 0x2c0c23b880d0f96 0x18c43082b714e2 0x447780d51166))) (q (q (w 0x1fb2031c5dd002e 0x8764ad82018906 0x416cc3db007e 0x1f2c38784788747) (w 0xadc44985398e4a 0x18c17e83a310c2 0x406a884707b6 0x5c00088e3002e)) (q (w 0x18c400b828a80c7 0x5c40d2428b8942 0x8c423821b00f2 0x13cc22b828b10f2) (w 0x5c45988ef00c6 0x5c516801711c6 0x2df417385a08047 0x2f12145c3810ae6)))) (q (q (q (w 0xe8e2518959079a 0x203450384830f96 0xa2c48283db0fda 0x8c486801709e6) (w 0x8e00b88ef00c6 0x5c1ed84a10439 0x238c2858904843b 0x874486828b079b)) (q (w 0x23bc03184f30046 0x4144d94023802e 0x21e45a780b7020e 0x238c53885dd01d2) (w 0x1fb424182b707e2 0x21e2074c7cb101a 0xb8c10ec71d09c2 0x3a403c821b139e))) (q (q (w 0x13cc51688b3056e 0x157c03c89ce81d3 0x2414585839b108e 0x243436b82f912d6) (w 0x22cc15b84f301d2 0x8c43088ef00c6 0x144c47140e9802e 0x1f2c1e484c289c3)) (q (w 0x120c4d089590e7e 0xf6c20987ed194e 0x142c471453d8692 0x2414145853c8aab) (w 0x8c43080e90aaa 0x18c279801711de 0x3a61df89d08047 0x8a29ec283049d)))))) (q (q (q (q (q (w 0x2acc60945558ca2 0x165656f88368acb 0x69403c81010685 0x118c0d2434382e2) (w 0xa2c5cc88e68b37 0x15962b285b389e6 0xff2305c5811479 0x394251827f0442)) (q (w 0xa2c1a1881110fa 0x8e42f384130436 0x105c18d879a87fb 0x209c49080d9156e) (w 0x120c50384a30e3e 0xf6c3f5880b0186 0xff452f865b0bce 0x160427543fd89e6))) (q (q (w 0xff61fe85648c1b 0x130c47680e906e1 0x1cfc32d80d915c6 0x281c2518959104e) (w 0x1f9c40380c30906 0xff44798ac3107e 0x18c27983db0aaa 0x144441740e98046)) (q (w 0x1e42cd43fd90b2 0xac415b848910a6 0x2b0c41f46118572 0x29ba2b2c5650cbf) (w 0x3940c28827045e 0x273c40d84a30906 0x20441a1807910fa 0xa2c45b88650fe2)))) (q (q (q (w 0x295a345c4130436 0xfc43458a470d5a 0x2b9c46d468b89e6 0x1aa6479885b0d1a) (w 0x159435486110d15 0x18c27980e90aaa 0x18c45c640e98046 0x13cc1458a588aab)) (q (w 0x143c46d855514be 0x3b40d545658692 0x159407446118e3a 0x166a011c02300c6) (w 0x194448040638912 0x142446e40e98516 0x13cc47480e911ea 0x8c00b88f90002))) (q (q (w 0x18e03c80628047 0xc1c18182c31019 0x120c4d7871f189e 0x1fb40618a070efe) (w 0x115c1ed813d0942 0x177447c80d5108e 0x22bc18440e9898a 0x1b8c48f86b70ec2)) (q (w 0x4f426285dd0dc2 0x1c0413442c38442 0x88413e815d0586 0xb4c18545098be2) (w 0x142448688790acb 0x23e406a884701d2 0x1b1c12b40e991c6 0x246c31980b70e5a))))) (q (q (q (q (w 0x5740728733189e 0xd72284c5f107b6 0x19f430a831b173e 0x41c0828319054e) (w 0x21e45a78b85016e 0x329c48682bf0a12 0xbe423b82e3101a 0x21845388b0306a6)) (q (w 0x238c2ee84c501d2 0x35442388b30826 0x128c23f40e991f2 0x88413e880d01ca) (w 0x11fe2f883db02ba 0x142647c80d5108e 0x161233ec0e91459 0xb8c0548a3d03ea))) (q (q (w 0x21e433e890d05a6 0x142607484d50a12 0x29d4083831906c1 0x8b45a785331606) (w 0x33c064889b00de 0x2dc4d64319969e 0x744406825b01ca 0x250c4b5839b0abe)) (q (w 0xc6443c867d121a 0x354074850910c2 0x22cc47c85f109aa 0xc6627d88e281d3) (w 0x21e4261872113f1 0x28dc4ac80e50e7e 0x203425183db140e 0x142610d87ed0906)))) (q (q (q (w 0x87643089cf0439 0x142453582d31445 0x1774241821d0186 0x128c17188e30fda) (w 0x203445980790436 0x241427a88e2843b 0x13cc18c8847043a 0x5c01185f101d2)) (q (w 0x55409a86c481d3 0x21c42cd81a70186 0xb4c167807910b2 0x239c45487e506ce) (w 0x238410d82e3057e 0x4279883d0aaa 0x428284fd09ee 0x193a074c02301d2))) (q (q (w 0x130c3e5880d078a 0x2564193869b0e7e 0x120c503877f0e52 0x30c22b83db0942) (w 0x9ea10ec1d911f2 0x4c424c81fb0082 0x59c23f887900d6 0x354423821d121a)) (q (w 0xae414f80230be2 0x1fb406181e511f2 0x3a415b88610bc2 0x120c3484041802e) (w 0x20342cd816910f2 0x13cc18c884700f2 0xac401185f10082 0x1fb406181e51166))))))) (q (q (q (q (q (q (w 0x3a415b88610bc2 0x258c4384041802e 0x166c0d38169026a 0x494040864e843b) (w 0x1efc45687ff059f 0x248448a821d00f2 0x1ca438f867b0d36 0x13cc1ed8483140e)) (q (w 0x764061800109ee 0x13dc2828353107a 0x2adc413421d8002 0x202c24181690946) (w 0x22c442280790b36 0xac414f81e5043a 0x427e850509e6 0x3a422b87e50186))) (q (q (w 0x8c020800109ee 0x13dc07482b710b2 0x10601180410002 0x1b42074c01705b2) (w 0x60c17e8b0308ee 0x238a10ec8e30a0e 0x211c001831989f2 0x8c0748861043a)) (q (w 0x2182074c0170082 0x10407482b705b2 0x140c0004017802e 0x5e0118041002e) (w 0x182a011c51f0515 0x1060f282b902ce 0x16b42d4819904d1 0xb4c3958c3081d3)))) (q (q (q (w 0x3c38d4199845a 0x236a10ec0110016 0x8f216cc8e109fa 0x9fc654423d8666) (w 0x614244860c88ff 0x12b61e884ac8a13 0x15562b985751645 0x18bc2d4c5590309)) (q (w 0x18ac2e086171702 0x147428f88b28b5b 0x18362ba8c6c8c17 0x183a327c2c319f5) (w 0x19f6544860f89f6 0x78c2bc852f0c85 0x18ac2ac855707ea 0x22c21fac61312d6))) (q (q (w 0x117429a452f903a 0x24d2345c6010bfe 0xe444404691924e 0x1ab62f88ad48d53) (w 0x63a354c6a90c4d 0xb4046406180c2 0x2362588c62805b 0x8f20c7c44f1499)) (q (w 0x13ec592423d8a3e 0x1ad62858c1e8d5f 0x2532363c5d51949 0x113c68246c988a6) (w 0x11fe2ea847e8da3 0x1f1a306c51f0c19 0x6fc20046ed85d6 0x1bbe2e88b328803))))) (q (q (q (q (w 0x2dc21f2c5df07c9 0x141422a46f18be2 0x1bce2898d0888ab 0x33ea37fc5d51769) (w 0x9f467f472b8be6 0x11062f384408e67 0x22ba08ac5f30229 0x10e411447678bba)) (q (w 0x15a62f985688453 0x18a1e5c5190795 0x17742c640638a4e 0x19c613e86708b1b) (w 0x29da3b7c5e113e9 0x17d434047758be2 0x1df621b88428d03 0x26fa20ec2e90839))) (q (q (w 0x9f4161477f8436 0x3a62f980e88587 0x22423c1c5f11899 0x17744d7478582c2) (w 0x1e6e27d8b388f1f 0x6b23e3c4fb1a21 0x4f418441ad89f6 0x1f5e2e88b4c8613)) (q (w 0x1bc207fc5f501fd 0x9f439546f189f2 0x1fa617e8d0e8e57 0x1e12161c4fb0585) (w 0x177c0d647858be6 0xc2613e8308835b 0x1dd23ebc2fd0fad 0x74431447f782aa)))) (q (q (q (w 0x18bc30b85a8904f 0x15f42d245a98c56 0x19f436c483587a2 0x113622686d28cfb) (w 0x210e4e086b70611 0x1d7413484150229 0x137a08ac15d0dc2 0x1b843ae8263082a)) (q (w 0x2eb426f48918be2 0x22be3b685529127 0x252200bc437002d 0x158c25d491d857e) (w 0xace1598a70928f 0x7e60ae850703f1 0x214a4a5c0c30fb1 0x1f9a4a6c7df0186))) (q (q (w 0x13dc41f495b8186 0x23ca4b0cac3107a 0x16524b9c84b0a0a 0x23ca2cacadf187a) (w 0x27324bac8e709ee 0x2c640c2497980f2 0x13dc45549918446 0x140c46d49958a1e)) (q (w 0xbd24cac9951152 0x265e00780110016 0x18aa16ccae705b1 0x8cc28449a18b82) (w 0x5c40f182750b92 0x268e03c88b08a13 0x22aa4d2c06d05dd 0x4fa4d3c8b109fa)))))) (q (q (q (q (q (w 0x4fe09e86d5123e 0x1aaa07dc6d501f5 0x2a24d6c48d091e 0x1044a149af85a6) (w 0x26de01784109367 0x24da2d6c51f0b59 0x54a434c61310d2 0x26fe0cf8cc503a2)) (q (w 0x2736246848f0f49 0x170c30a89690f49 0x86c39085a692d3 0xbd41788818939f) (w 0xa8415286c29033 0x276e2ef8c8c93af 0x225a4f3c4691981 0xd5e1ab835505f6))) (q (q (w 0x22a207fc13701fd 0x4de51588b10a1a 0x225e1b5836f0969 0x27c6246848f065d) (w 0x27d633280e31145 0x27f24fbc3e31a05 0x181a164c2c902ae 0x1cc3b1460781da)) (q (w 0x39e0738b208ec7 0x10424fcc0b715e1 0x86c1a149fb816e 0x1c740d543438a42) (w 0x2e405f866a9417 0x8842a04a1393ae 0x14be546852e943f 0x5e42a286111135)))) (q (q (q (w 0x15d411e8333141e 0x16b424689cd173e 0x47436a89da8b5b 0x2b5c49a8c950dc2) (w 0x283e07282210472 0x206c4e689690529 0x86c03c82e3095a 0x21e41658a0f108e)) (q (w 0x17b414f88e30b5a 0x80a510c80d0fda 0x12b42bb8177009a 0x16b416e82e103ca) (w 0x1d563aa89348b5b 0x88411c88e315ae 0x7943154a2390f2 0x12b440d89cd12d2))) (q (q (w 0x25a6423821b00f2 0x203443c82cb1445 0x182c4b48a210b5a 0x194c29789051166) (w 0x12fc21e843f086a 0x16b601188b28a5f 0x211c03c8527034d 0x2b5c50787549443)) (q (w 0x21e440682211442 0x72c0e882bf0626 0x238c2af80a9135e 0x1fb44b58b1f091e) (w 0x22cc2d680411366 0x10f421f8413121a 0x18042978239097e 0x54c0d3452f886a))))) (q (q (q (q (w 0x2efc4e68cf310d2 0x15022d6c0790a5a 0x15242ef813d0cfa 0x31ea33ec93711c6) (w 0x177c27d84c5027a 0x167c102854911c6 0x16b22cfc579177e 0x15c22d6c8470436)) (q (w 0x270408a86678cce 0x4f42a086d30daa 0xe842cf84f311c6 0x19f424689cd173e) (w 0x574110890d0b12 0x167e11c8ad710f2 0x238c3cd89c30ce1 0x21e42cf82a50542))) (q (q (w 0x15943f685890c3a 0x1ebc38986f90b5a 0x1874486865d0f62 0x32aa2cfc5890472) (w 0x19f6085840b00a6 0x19f40c088351399 0x19f60858abf00a6 0xb8c16d81b102a5)) (q (w 0xb3c44d829f02d6 0x19f405b80cb01a2 0x1a840958093012a 0x9b437086e50d2a) (w 0x21e411082cb01ca 0x2bd447c82390826 0x55440681a70c62 0x14b40d287cb0fda)))) (q (q (q (w 0x2e7a33ec21b00f2 0x1c844e786290c2a 0x69433e816903ca 0x211c296821b00f2) (w 0x18d4448467d88ae 0x13142a086d5022a 0x18d60ae822109f6 0xb240738a1313b5)) (q (w 0x19c43b286e70cf6 0x18d40de87ed0542 0x21e456b82210e66 0x102a0dec8f90472) (w 0x1f7444d8a7b0196 0x79416e8c1a8593 0x18ac2ac8d2a8c6b 0x1f7416486350c5e))) (q (q (w 0xb8438a42c999e6 0x1c72389c1e50c4a 0x1cce17185a70ab2 0x34076817d04f5) (w 0x185c119829d0232 0x1d56109835305be 0x136c1c284151291 0x247c3af86af0c1e)) (q (w 0x1eb43d387a90d46 0x168c30285630c6e 0x1c740dd85590c52 0x1c4c3aa82e3057e) (w 0xb2424689cd173e 0x6f43f687cb101a 0x177c27d84c5027a 0x167c33e818311c6))))))))) (q (q (q (q (q (q (q (q (w 0x115c25f84c1086a 0x23bc21e88b311f2 0x6f62978af5087e 0x59c440836f0e09) (w 0x13721b7c61310d2 0x247c3b084cd0b16 0x131427a86e10dc6 0x247c31682ce8b3f)) (q (w 0x71a316c5df0d2a 0x2fc33586c300fe 0x1d6434d82cf0482 0x163c2c5832b099a) (w 0x18b43ae84dd09be 0x167c13682690582 0xbdc18882ef014a 0x80c1ae815502d6))) (q (q (w 0x32dc32283bd076a 0xb7417081d90b06 0x177c1d0829f03ca 0x39411084c509ea) (w 0x133c0a18402838f 0x1b84372891f0d42 0x67415f815504da 0x6ec0e581d105c6)) (q (w 0x71c4b585490abe 0x13d42ef822101ca 0x26bc43c41c7898a 0x123c4e688e3038e) (w 0x1e440687cb06de 0x23e422b8413108e 0x28020e3c7ed120a 0x1b5435b81150b1e)))) (q (q (q (w 0x57411085010db2 0x25ac2a481ac822b 0x15044ed829f017e 0x21e456b8221022a) (w 0x273444041158472 0x45403589af112e 0x184c482841311c6 0x194c48681c70fda)) (q (w 0x23bc57a81bd120a 0x10fc26084351166 0x180429784bf087a 0x7440b34115886a) (w 0x25ac58f825b0152 0x6f6329890d056e 0xa9c39781af029d 0x95c15985c50b96))) (q (q (w 0x90602c82b704b6 0x22cc4bd81bd120a 0x10f421f801710c2 0x71a08acc89022a) (w 0x27920e3c8ef15ea 0x15fc293833317a6 0x11dc4e684a3038e 0x211c1b78079101a)) (q (w 0x2fc1f241c78826 0xf841e2841d0657 0x27644fb841b0986 0x1e4433d89210e8a) (w 0x9fc36387930f0e 0x179c43b8ab70442 0xcce40584a311ea 0x225c382848d1101))))) (q (q (q (q (w 0xdbe309806b05a6 0x1bec0a982e1155d 0x1e1c67988691286 0xccc13f86c708ee) (w 0x23b41b78877156e 0x104c279852711c2 0x128c3f580790472 0x22021f2c7c91016)) (q (w 0xccc23b86a91482 0x104c16c88e106de 0xcce47687eb0c26 0x1c142af82df13d5) (w 0x26cc4b5848d091e 0x1f241f283330082 0x71c32d884500f2 0xdda0e3c1150826))) (q (q (w 0x12644068935141e 0x2b5c4f282bf0442 0x15fc054831310f2 0x104c0208b1f135e) (w 0x4f42ef87ed0472 0x280c2c8860e8667 0x39437d86b30e9e 0x128c43c8ad702ba)) (q (w 0x454209880d06de 0x4f42ef89050472 0xcce471833311de 0x8944c34377838e) (w 0xa7c1238225848a 0x57c2a4838512d6 0x5c377813d103e 0x1e1c4e087930cf6)))) (q (q (q (w 0x179c14185050bfa 0x2adc468415f8baa 0xfa420443e590ee 0x57c47044bf891a) (w 0x27a440b415f8692 0x21dc55b88e10442 0x2f2405489af057e 0x23b44d9848d091e)) (q (w 0x179c141865b02be 0x57e08a81c706ee 0x71e48286531219 0x71c1bbc651180d) (w 0x4d402d81a2838f 0x247c3878c5706aa 0x162c396873102aa 0x3943c18419199a))) (q (q (w 0xdbc2ef84c510f2 0x45420988e30a62 0x203425183c7038e 0x23bc190890509fe) (w 0x12fc38244c19166 0x1cc4387834f05ee 0x211c0af84c08a5f 0x1ad420d44c1838e)) (q (w 0x1a8c48f89211292 0x1d2439f873d0376 0x130c2af80e5057e 0x123c18988790152) (w 0xdbc4b58b1f08ee 0x130402089b311c6 0x104c40684a30f96 0xf1c47c8457022a)))))) (q (q (q (q (q (w 0x1fb4482815f1166 0xccc0e344c1838e 0x1dec4ec44c18982 0x21dc55b85838d8e) (w 0x1ef22c7c80b0946 0xfa425f89b118ba 0xb4c3828d31091a 0x145447683210b1e)) (q (w 0x1e2c363459f8826 0x130c43b87410c5b 0x26cc23b836f14be 0x128c3e480990b3e) (w 0x167e45884131016 0x2aac0ae836f10ed 0x1e1c4e0841311c2 0x202a34ac5e70dfe))) (q (q (w 0x26bc15f8877126a 0x12342478bc90152 0x1b9c34a88ed1366 0x211429e86ff0f26) (w 0x179c32d88b10b3e 0x71c08a815f0982 0x13060ae86fa82bf 0x238c0b384f90a5d)) (q (w 0x1cf4261847710d2 0x1f2c20c83c91242 0x60c2d688b30642 0x14be40684a30826) (w 0xc9c09e86670975 0x1d843a8841911c6 0x9f413486e30dca 0x394297884702ba)))) (q (q (q (w 0x18c42c482390442 0x20342518af511de 0x276c05f83088a5f 0x1b8c36a86b70ec2) (w 0xc2613e82210dc2 0x14be2b2852f10f1 0xfd61fa82d3094d 0x19743d786f90a5d)) (q (w 0x57c2c481150c3a 0x104255452f8c62 0x14be0af852f0957 0x1e2420c84d70d8d) (w 0x1b4c36a89210df6 0x1a242fe44d784fe 0x250a2cfc50502ba 0x202404d45ad891a))) (q (q (w 0x80c09a8645077a 0xa7c0f282470af6 0x24d40aa82bf05c6 0x1e4c3c386e70df6) (w 0xef610d80e50442 0xb9e4b582e705c5 0xb9c32ec2dd0615 0x2602344c21b0ccf)) (q (w 0xf84420883d1796 0x584261832709b2 0x1d1420c841b02ba 0x1e4448f89210df6) (w 0x15242fe87890f0e 0x250c4b5847712c2 0x179c14f82a50542 0x974172827f0baa))))) (q (q (q (q (w 0x1b0c0a0883c864f 0x584160866b1082 0x1bec49a868102ba 0x1e1c37389211382) (w 0x17542f385fd0f26 0x39412e82e504fe 0x91c05c80bf12c2 0x135c344832708fe)) (q (w 0x8842ea84a301ca 0x19c4402432784fe 0x201226cc2a50542 0x19ec4e084d90a82) (w 0x14142fe87930f0e 0x179c19386890fea 0xc9e13f82210baa 0x23a450989db11b5))) (q (q (w 0x91c05f80fe89b3 0xb0426c854108fe 0x24d407389f702ae 0x1b9c33d89210df6) (w 0x197c2fe87930f0e 0x201c2518689107e 0x179c19388e915c6 0xb9413f82210baa)) (q (w 0x167c3ea40ff84ba 0x1f4425180e50d12 0x17542f380ff0fce 0x129c2d640ff84fe) (w 0x2fec26143278e0a 0x12d2253c4770c4a 0x4f440f44d9991e 0x25ac438859f8a92)))) (q (q (q (w 0x1a2429e88310cba 0xb4c19345ad8aca 0x3fc20985ad10e6 0x57c08a852f0956) (w 0x129c19084e281ff 0x273433e857d1166 0xc9e47784a108ee 0x16ac1ec8b2b14a1)) (q (w 0x24d437287510836 0x24bc20544e381ca 0x14be30a83e908ea 0x41444d816b1111) (w 0x5ae62e840b0196 0x554047857d0405 0x1b9c351826d0256 0x106c2ab87350f4a))) (q (q (w 0x5ac2e183d90c4e 0x8e40c183270a5e 0x128416580e50442 0xac41a981e50572) (w 0xc24471408f901a 0x211c32fc72b0b5b 0xb2c47787ed011e 0xc243f6408f901a)) (q (w 0xb2c423872b11c6 0x222406589a48d03 0x1a562048c5d0816 0x13e449486330b7d) (w 0xf6447185df098a 0xc8420c87510d2a 0x7dc1938a311166 0x8e415c81e5011e))))))) (q (q (q (q (q (q (w 0x39420984b70442 0x23bc340821b0306 0x266c48684a102be 0x23e406811501fe) (w 0x11dc31585c302d5 0x1064490873d0986 0x28c445983210792 0x86c3e581af0f42)) (q (w 0x1cb431986ce8b7f 0x22cc20d84f91252 0x13142e6867d07b2 0x238c26484770bbe) (w 0xb6c30b829b0c56 0x60c04789890b7e 0x45440680e50d02 0x12844cd815f0472))) (q (q (w 0x97411088ef121a 0x16b4134408f81fe 0xa6e423815d0442 0xc9c0ce80330821) (w 0x36408080fd0fba 0x7940c181691362 0xac41a982b90e3a 0x80c3fb88b2864f)) (q (w 0xecc1e8873d09e6 0x15f438984a70b42 0xd4c0f289cd0c4a 0x25c420c43b38562) (w 0x1c3c38487310eea 0x141c03483c906aa 0xecc16488b30642 0x1c7419388470f96)))) (q (q (q (w 0xb2647784a10572 0x238c3d4875f0de1 0x158c29686371166 0x1062193c5a313a2) (w 0x13cc4908775150e 0x22cc2d0873d0642 0xefc1e883b10986 0x181415f871d064e)) (q (w 0xb8c23b89cd0b8a 0x86c390862f0c52 0x123414643278942 0x1aba1d9c2130eaa) (w 0x247c4a48403060a 0x18dc3d687a70d46 0x2e7c47185a30ac6 0xc1642388f91132))) (q (q (w 0x1a41e48ad10831 0xc1445983210a0e 0x75a182c8470942 0x5f4003808902a2) (w 0x181418280d904f2 0x18a4246848f0b8a 0x1c740dd85590c5e 0xecc17182bf05a2)) (q (w 0xb2419387ed0f96 0x24344cd8239101a 0x454047887911de 0x1e92047c0ff02be) (w 0x297431283ad0a5e 0x14842d085a508fa 0x1b943a284a68593 0xb2c13e893509c6))))) (q (q (q (q (w 0x13c2182c29f0942 0x80c2e4804d0772 0x21e438e817704ea 0x20341648847060a) (w 0x24344cd8413096e 0x15dc15883530572 0x11ec1ab404d83ca 0xd542618301063a)) (q (w 0x144c03483c908f2 0x9b40aa89be8593 0x15d43a485a10dce 0x148423b89cd0986) (w 0x15640b582da860b 0x18ac31785c30c2e 0x88407283c9060a 0x22cc1a188790f96))) (q (q (w 0x14844c48969057e 0x266c11c81830436 0x134209890d0942 0x2fc063416b901a) (w 0x15bc3b886630cf2 0xf42da863703da 0x4ac20c841b0756 0x1b5435087510f5a)) (q (w 0x1b94373810d021e 0x9f449a8c950dc2 0x31e11082cb01ca 0x1dc420180dd0cc5) (w 0xd540f083010646 0x1c340c5863708f2 0x4f435c86a30f46 0x1d2439e874102aa)))) (q (q (q (w 0x1a426184f111c6 0x22cc1df83ad09e6 0x15d430685a30b42 0x27342e086050742) (w 0x1564317862908ee 0xb8c15f871d0376 0x128426a80c710f2 0x62e2c4889911f2)) (q (w 0x8cc24681190539 0xb7c308828d0c2e 0x62c10c821306a6 0x211c06388790f96) (w 0x162440687ed02d6 0x128447c88991336 0x23c02684d5121a 0x13607f815f022a))) (q (q (w 0x16843a084f30c59 0x1894591857d094e 0xbca047c48d091e 0x102c20883eb0876) (w 0x2dc09a8809011e 0x39426b8249048e 0x175412e822104fe 0xa7c4088413194e)) (q (w 0x10342e58274811f 0x40407e819d16ce 0x5a436689b101da 0x794047887d0e3a) (w 0x239a047c21b0572 0x16dc363416b89ee 0x14b445b41e184fe 0x86c1df83c90e66)))))) (q (q (q (q (q (w 0x19e45f584dc83db 0x24c08785b902ca 0x49c4ec841b007a 0xf444e7403d8256) (w 0x5543ba88b70a5a 0x270401e80d904f2 0x1d2439e86a31242 0x2c8c1d081ed0986)) (q (w 0x11dc246848f0b8a 0x1c7431786290376 0x1f3c0f0887d0e42 0x24042c48989057e) (w 0x60c4088413194e 0x23c3f8803d82d6 0x59607284c0811f 0x123c253857d1645))) (q (q (w 0xf64595416b891a 0x7b6498841b0492 0x18d40968a7b1655 0x5ac0f680d901c6) (w 0x7943f8835303b2 0x2284480829f0562 0x1d1449087930cf6 0x1e1c0b2887d0f22)) (q (w 0x14f42ea89730bfa 0x2044479808f1096 0x1bda071c413194e 0x25242b180d91762) (w 0xefc1e285a311ce 0x18a423b85c50986 0x1c740dd85590c5e 0xecc17187cf057e)))) (q (q (q (w 0x104c65388a11202 0x1fc4096c8f31022 0x1d140b2887d01c6 0x1e1c3c886a31382) (w 0x14f44b985fd0f26 0x454479808f1096 0x20442098ca70baa 0x26fc2d0408f8ca2)) (q (w 0x27ea071c5210912 0x1d1412282f702d6 0x1e4409e87970cf6 0x17f45c687930f12) (w 0x38c425853d0b66 0xac40f283530aee 0x8e408a829f0572 0x19442098ca70baa))) (q (q (w 0x155450d416b811e 0x11dc246848f0986 0x276418d828f03db 0x24d437287510e8a) (w 0xd0c43e827f01ca 0x86c2098989057e 0x16e4220428d8a42 0x4f43ca84cf0696)) (q (w 0x147c2a488b7171a 0x15542ea81ed0b46 0xefc328848f091a 0x7b608a84770986) (w 0x22dc50081550479 0x8143e783c9171a 0x123c2618b2303da 0x194408a8477091a))))) (q (q (q (q (w 0x102c05b813e83db 0x7b431585c3171a 0x1ae448f89210e8a 0x1e4c3c487870f22) (w 0x212c29e85b30bfa 0x2044047816b051a 0x175408a8413194e 0x266c0af804d0ca2)) (q (w 0x2b5c423404d81fe 0x203407286890536 0x12ac189887911de 0x1fb411c841307ea) (w 0x103c1f48704811f 0xd3c26182f708ee 0x1cc4490870f0e7a 0xdc443c80e50832))) (q (q (w 0x13fc19081070206 0x23bc0b38941078e 0x5c20980410572 0x3fe40684a3120a) (w 0x1d240ce86e70fa5 0x25041e384c30212 0x72c0e8822101ca 0x26bc2af82bf10f2)) (q (w 0x2c7c23b848f0152 0x5c07f894312d6 0x23c482804d022a 0xc4a07fc80d0946) (w 0x23c20980ff06de 0x21e456b8d0081ff 0x57e0548b1e827f 0x3fc423808f0665)))) (q (q (q (w 0x2a6c28a858e811f 0xdc432e88ed1162 0x116415c84130206 0x5ae10d82e681ff) (w 0x2f2428a89af0b1d 0x104c47688b11536 0x1234247845902d6 0xf5207fc0ff1286)) (q (w 0x14dc0b5c5a5196e 0x7940b383530af6 0x2f8422c82b90562 0x5941908836840b) (w 0xa3e49080e50832 0xa6e3e283c91155 0xc763da83c90ffd 0xa3c3dd83c912dd))) (q (q (w 0x1264261829b063a 0x59c17385970c8a 0x250c4b584770ab2 0x1e1c00b8565040a) (w 0x2a5c2fe87910e8a 0x17542f3853d08b2 0x10641698970840b 0x211425183e50eea)) (q (w 0x202c47688b11536 0x1b9c10289210826 0x2a5c2fe87930f0e 0x179c07f853d08b2) (w 0x116452f40ff8baa 0xdbc15f887703c2 0x202c4d9848d0e0a 0x196c20980ff0956)))))))) (q (q (q (q (q (w 0x23e0268115011e 0x4b43ba82dd1885 0x11643f888b70206 0x59443e89c112e6) (w 0x23cc29e884b1022 0x1a8c3a28413194e 0x17f43c987870f22 0x3fe2ea853d12e6)) (q (w 0xd02096c0e50b05 0x4b443e81690e3a 0xc8401e82b903ca 0x116445b87f10a06) (w 0x3fc4088413194e 0x13408a88f31336 0xf60478651038e 0x24c443e80d91a49))) (q (q (w 0x2e342a0821f0442 0x329c08a829f0572 0x14f4328884b0826 0x104c65381ec81ff) (w 0x7b629e86511096 0x170c07d89f90f29 0x18bc3158549171a 0x24843a280ff03da)) (q (w 0x1e4435c867b123e 0x1bfc3c987890f0e 0x45422c88b70a36 0x13429e86511096) (w 0x23c01e81c71336 0x7942bb80e281ff 0x86c14682b90562 0x104c653881101fe)))) (q (q (q (w 0x19440e38239022a 0x4ba01ec03d011e 0x9ec23b871d05ba 0x1dd43a181550986) (w 0x1a41aa87090e1e 0x4fc08187cb0792 0x5c4a083210a0e 0x3fe2508239108e)) (q (w 0x91c124801d0d61 0x16f42d585b901ca 0x27043ba89130832 0x1e4c3c3867b1242) (w 0x194334401d8642 0x50404b80bf0602 0x192c342866d0106 0x196088810d06d2))) (q (q (w 0x238c03283c30a8d 0x23e444c8a0d0ad6 0x1d84387892103b2 0x49c3a887ab0e62) (w 0x106439a86a30256 0x20e3f684a10642 0x20c27981090b35 0x1b9c136815502c6)) (q (w 0xb2c07284190e6a 0x79423788790442 0x250419084a10562 0x1944714083802e) (w 0x5840b18095090a 0x9b4093812b0986 0x248437386a30e7a 0x1f2c20c83c90e6a))))) (q (q (q (w 0xafc43c822101ca 0x1fb40418989064e 0x226400b89410642 0x203407f84a111f2) (w 0xb4408181aa80cb 0x38c42380c710f2 0x7943f683530aee 0x162411c82b90562)) (q (w 0x23bc25088f91132 0x1fb425080c68107 0x25e47c88990b12 0x62c10c82df0355) (w 0x21e408187ed0f96 0x19404188ef012e 0xc1458c4097901a 0xf2416d822101ca))) (q (q (w 0xd0c3e5881b10f2 0x86c4c482bf0212 0x25040418097108e 0x128411c80170826) (w 0x243403288ef101a 0x23c0e3803d1336 0x1c1201ec04d022a 0x5943c3404d82ce)) (w 0x132032c281102e 0x25ac2ac8943091a 0x26c4130cba 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,761165517469425716),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,119860593524764),(11,16979255381),(12,1135026966690889852),(14,2311091583209590641224480041158151187750526983954380423199),(16,8376927355219875934825392908984358),(17,1148557009375518921),(18,103366240837765),(22,13221855373),(24,896324638145159302),(28,1035947774888738918),(30,1139547059461480501),(31,136347495686231),(32,140204712976573),(33,9297839136966555172918),(34,130868802688602808906743815),(38,1148557009375371351),(39,1148538315999994054),(40,1035941177416278159),(44,14295670953),(48,732891938021731965830582026247),(49,1040442027324833961),(50,2454426608218790239154090337968159),(53,140204712902839),(70,1148538315932745878),(76,131954817769489),(78,1144045712428351662),(80,157907801620961818285468319413683729276948),(83,1148557008099377206),(84,140204712779966),(87,959367338091937924),(102,119860593524752),(106,74959636293042663672438869),(115,767558490878600102642631122951),(116,289711218490205055511922262038),(125,1032474637598514405937420509204),(137,262470492295739760873408970758),(138,139102515830871),(143,8486358061201969529000),(145,815247201072742524),(148,65289669028073076425818245),(150,2454429081983027260147209089753119),(152,140204713033911),(153,1148555360108077246),(155,131954817966121),(162,247607956756593339174915981316),(172,140204511576247),(175,77078356169943725249101944),(178,8376890210369236453171560085528607),(179,17114325164),(181,631422266597870847969235288240),(194,12483674284),(195,1080995317645164711),(199,122060220833975),(201,999917878961823879),(204,9408979014753715658920),(212,1148557005348479124),(213,1040435979809554582),(214,267426182051991750788048560132),(217,72846562326915467196104877),(218,138551150149807),(219,999917878961578119),(220,9298244511517264707756),(222,76473708635052091603091569),(227,17047683312),(237,12685058222),(239,105015844151461),(240,299612924825390811113144623135),(241,140200551833772),(242,16980091054),(244,93696104703966975552249871),(247,126941269622481847775969294),(248,70126183859670450447646854),(249,8892402629995650343087),(252,2089306092920198452038083394478102),(256,136347495669845),(259,14610298719827592028177),(261,1080980464439009321),(262,33853833920188962826453008),(270,981897982156275784),(273,139100905971886),(274,419241834482193342702911303181565975363590),(276,31133566511758590756855830),(277,77078319244940824859238572),(286,1085494517682479270),(288,9335137985918708129940),(289,841827035254919523731119710245),(290,11363464596172608667668),(295,11274756136),(304,1148518522240204950),(305,11437260579666835849238),(309,93696104703966975753502742),(313,105014636109975),(322,100617461874836),(324,39555880296571695595952518348562627324733364183078),(325,1148557009375527143),(328,140203907727537),(329,124826092160020613624643610),(330,1139548159443722414),(333,126457259802705),(339,9335178533707510620334),(342,65894427121819315724681364),(345,139100771754152),(349,1139543211641315501),(350,1148548759615365286),(353,93997782959226897801060393),(356,32156693487788930207365377735922530171410610012177),(359,386578382959305066761281567924922548912145),(363,140203907596460),(364,131956831363177),(370,1491011),(371,1148557009375166640),(374,140203907686577),(375,108311694327940),(376,109411205955716),(377,116008275722372),(378,124804368744580),(380,140204713058485),(388,93997782959210404992327709),(389,140204713058494),(393,136353804632183),(394,112163609419908),(395,116561655931045),(396,1116958685332824137),(404,108202698242201285713911815),(405,93091014604860055328366597),(406,12027664488512367419398),(407,981897982156111924),(418,1035941177416278150),(419,1035945575865442438),(422,9298064316948259307644),(424,1866199586675493380595453123526664),(425,16174760113),(427,245448422574926069058715598029328151317532899547348996),(431,628943362175325446270681645182),(435,1148557009375191221),(436,15053020595190753755202),(438,112709740839044),(440,1148518521837527190),(441,113809252466820),(443,17047617657),(444,120406322233476),(445,972894627433259077),(446,127008023060627),(448,140203907670193),(449,139102986657980),(458,139101979844796),(460,9298140916629932490885),(465,103065095500687345570799633),(466,108203214755541699263078479),(467,8043748802220925706372),(478,282133028794368243378923309828196538416385410413797407),(480,1121515615501746216),(485,99136086568917154631327761),(486,1117024657037140041),(487,1148539963052540076),(491,1022438075987951764),(508,12544200349672429617172),(510,810740300024455220),(511,129661574212671980068962324),(512,37480832969660160073408558),(513,389300641935207681905832873525591345864708),(524,12617996333166656798742),(526,262474421489161483201370275844),(527,9408812373322977894598),(528,128150822743997068924469279),(550,93393873465262491872837670),(554,89464975227449398050234376),(555,67),(560,1148557009375191228),(561,12483698857),(562,77078319244940828550234284),(563,126035128804232467466305562),(567,119309293969577),(569,855784546058444950),(572,99135754527523827859398673),(575,11363739317949035880468),(585,16913244372),(587,3088737),(596,139102986346644),(597,140204713058535),(598,8892375605649040023728),(605,13208364209366676987945),(606,120960709206197),(607,1139531116745236676),(611,13208413748962578186278),(612,1884387),(620,5172611207969905646094855293092016),(624,1116958685332578345),(627,122610379292876),(644,9408884439711296618665),(650,1080990362527146057),(658,16711999657),(668,844350064621132454924984549417),(670,92367097372725),(671,103367511405016791560675359),(672,93091014622876103306788905),(673,792726454290939941),(674,8560262142083443769477),(677,107599010140684363347304516),(681,13429788193594314162220),(682,8892407130847169839230),(687,131957301805228),(688,138554371571884),(690,140204713058487),(691,108203214796074095909396553),(692,108203030288100962167349295),(694,314470321470415540720478142508),(696,13503584177088541343790),(706,1080995317645164718),(707,1144045712428294318),(710,257522056942897136030431387656),(713,130869429986006400537894943),(714,1080973873006977129),(717,1044937379474096264),(719,586820152427797783963521949737),(724,1139543211641372846),(743,16912425077),(753,139653412757623),(771,127005875314835),(772,1148550411030290604),(773,1085495618804056136),(774,1085494518957596873),(775,107598678076772488547999780),(783,900766659550552085),(794,1139514621855711367),(805,2150128559605231334346751075393563),(807,19608222563472465505014597166687494185),(814,140204713058493),(815,614054531060445587826398273565),(816,841875393616009304790371287060),(818,1787965337157812228),(819,140204713058480),(821,1823994134176776196),(822,1842008532686258180),(823,7748447747163028619411),(824,886396201694690895436865437737),(825,1032474637598514425730978979908),(826,2089320948503085798942478038278166),(827,3514653),(828,1769972931565568044),(829,3547445),(831,126034501461787381667758092),(833,9924825742699498405954),(835,3547409),(837,136905305669800),(838,1148557009375109289),(840,124824800887933254664364063),(841,77077913330979720920457388),(843,2352987313126665153439487945244684),(844,1143996227424780340),(845,3547421),(846,3383583),(847,131403921899695),(848,3514655),(849,3547423),(850,231981141728482844655400983932343267865469223761395716),(851,122610379309262),(853,981897982156013608),(854,103366958029716727928602697),(855,13134545706772720951337),(859,3481897),(860,3547433),(861,131952670613544),(862,307042983687519092713074475052),(863,1783483730447679532),(864,14499618272979467206722),(865,1819512527466643500),(866,36572293687334791633207316),(867,13872496536165005320245),(868,999917328266281095),(869,107598678058758090038738980),(870,104465886945415),(872,118211795378312),(874,3416373),(875,140204712886453),(878,1139540462325563580),(879,2548009),(883,3547447),(884,487343502470207877911899766312926108500004),(885,72845750530553640209686664),(886,32039670540121858879045636),(887,36573806527533662142373929),(888,13208364209366677250121),(889,107598198429891477224464425),(890,3350845),(891,13208413752811003355174),(893,1022566885453503851782761398294),(894,2109620692288900960889202582781972),(895,113643491687314119574593577),(896,1116958684124471319),(898,1148557007831875774),(899,9297834622371274080308),(902,3449161),(903,3481929),(904,3514697),(906,8892393607403165581487),(907,14610298737421724516418),(908,80273342496868),(909,900800198816596040),(910,12819292332),(912,9335137999111975264425),(913,63140865368410444705342629295335899156),(915,2535551290943898797158613677056029),(917,11437445230550093045801),(923,954843394345042004),(924,1134987379439861884),(925,1143994578694602878),(930,3514721),(931,1080944183911415920),(933,963850593599782998),(934,819735405523927094),(936,3514711),(937,3121509),(941,2941225),(943,3449191),(944,3481959),(945,1116985626119446648),(947,107598235323386772274356229),(948,1035908187637710950),(951,933434598162037657476048125972),(954,124825428261900238379884582),(955,1139543209158287529),(956,1148557009375125673),(958,31133566520768538924982345),(959,1148555359369437353),(960,1139531116745236680),(961,2231322579063310946033274303594518),(962,886458763716739079472035536943),(965,3449209),(966,574473699433001609407595872390),(967,2109620692289638961272484285153300),(971,1032473428561865710277509947433),(972,109959283810345),(974,3416445),(975,815249400364433545),(976,12617900199),(977,3383679),(978,1117012568181407864),(987,102762421323925919114084425),(990,108314177495172),(995,2393596711173106243296563449634854),(1003,42039289830444384228009018187709849641),(1006,1116993323036344440),(1012,31133566511758590756855849),(1017,1148557007764496553),(1021,140200014823574),(1022,80273342496798),(1028,792729753027379335),(1033,76775681939149551442460846),(1034,1040449725517078678),(1035,13872496534515737878569),(1036,70126220757662196286144644),(1038,16711999689),(1039,36573991003988746660413476),(1040,140204712763580),(1041,126035128849273411341033549),(1042,631424382328659081766752018552),(1043,1139548157296091301),(1044,1121495274604068916),(1045,2353014560199572512209739983388680),(1046,8376892688969619483514553105850423),(1057,8621046651157975999391358970568708),(1064,136355548995704),(1075,140204511731887),(1076,140204712886445),(1082,130307094978772),(1087,12818784323),(1088,1139548160786137292),(1090,8560099991054032371844),(1092,54408155911284314405404804),(1093,1040432131183288470),(1094,14228070517),(1095,117110136520868),(1097,93998336375069806460190758),(1099,14967029965),(1101,1116972980930379896),(1103,999919528296767638),(1105,65969876167093161339265914265216925700),(1111,15053101672080754704428),(1120,17613609726801645310645872814238875652),(1135,812120101089506725772310945809),(1141,119989097627488584571437060),(1147,108203214755541699262930991),(1149,8458230324885248585012813404741705),(1151,881448370657337257603008897060),(1153,968384432145875092),(1160,116561655308377),(1161,12618036868861838114889),(1162,12618036865563303231567),(1163,117661972242521),(1164,104465887043734),(1165,103367511432038939215175702),(1166,389314765226121140755054586796708659904529),(1167,3416421),(1168,3383639),(1169,107600485893726007131431013),(1170,59489240650537402473281076778280206358),(1171,3383607),(1173,140203706269907),(1174,1144024264971296837),(1176,12617996333166656643094),(1177,93696104730989123407880214),(1178,93694961032856553415680031),(1179,140204713017564),(1180,287233222348656069942127542292),(1181,7969952822025367494789),(1182,108203214782563847118823494),(1183,136903760969800),(1184,119305065365576),(1185,140204712886460),(1186,990910679573217461),(1187,13208945173718607781929),(1188,389300641935232441916208542080267184160785),(1189,819701865049923605),(1190,900818887225442325),(1191,896316943107244164),(1192,972894627567829125),(1193,3088693),(1194,136903694819497),(1195,999917328065257622),(1196,3416405),(1197,1035883995092918293),(1198,28413151353713250357772308),(1199,1855534729697886288),(1200,126455112474729),(1201,11363739315200122454036),(1202,8523368657784919367830),(1203,36573474445606290262097940),(1205,140204713017532),(1206,8191327264457543041159),(1209,9371981909726180876393),(1210,1144040757646008425),(1211,954868135906754644),(1212,8892375589154083643556),(1213,1116974629257904180),(1214,139104060145843),(1215,54981286076437),(1216,262470492037476332793191841836),(1217,76775681952659249403863214),(1218,1135000024628928636),(1220,132503903371433),(1221,968384434159108228),(1222,139104999932085),(1223,1143983580289343509),(1224,1139531664151920812),(1225,1148557009308057772),(1226,126457259958377),(1227,124809201172684),(1228,881448370657337264749968695332),(1229,139654620700759),(1230,846776247426293908),(1231,8560262140434176327816),(1232,139103456428220),(1233,1080956828496298056),(1235,8855473093254163800136),(1236,119310501478486),(1237,119305065381960),(1238,9335047913926496157736),(1239,140204712779959),(1240,855784546259771542),(1241,140204712976604),(1242,128150748948012475185659933),(1243,8117540287062857785477),(1244,1785062519713513823478733091405844),(1245,1085495064887853192),(1246,139102986403949),(1248,3383655),(1250,8191327264456335212694),(1251,107900983300638041969311782),(1252,100616455241779),(1253,118211795779765),(1254,9335169515514951745656),(1257,10478313616807741784076),(1258,8892402627794479456421),(1259,14905446626656480772125),(1260,12618117933655130685462),(1261,93091014604860055328464916),(1262,972895730301067411),(1263,93091568128783305247465492),(1264,2892105),(1265,106691540900119108827791368),(1266,140204713033950),(1267,8228243268954167541844),(1270,8892393620597171101872),(1271,93091568025198314727579684),(1272,9335047913926496256052),(1273,100617461989524),(1274,540425225560827177691266369660657659428868),(1275,103367511432038939214929939),(1278,93696104730989123407880230),(1279,124523196739434889154707524),(1280,732891939054749636707565772838),(1282,900820540922560584),(1283,12544182333624451244061),(1284,107598124629397786098835497),(1285,127005875339414),(1288,140204578291884),(1289,262463237855265752723526688774),(1290,1085498367650693229),(1291,972895731307823254),(1292,1135044006637437040),(1294,810694667070382132),(1295,93091014622876103441031209),(1298,1116992771199787031),(1299,972895729294057607),(1300,119311306784854),(1302,136355549012088),(1303,812122821652252239999162458182),(1304,132504641413286),(1305,972894630923640979),(1306,99517749108884),(1308,13422698577),(1309,1785067471473744751977227037753366),(1310,140204713033918),(1311,119989023840511190087385094),(1313,732891031327367257607480066056),(1316,16712007881),(1319,139652204830804),(1322,972895731307806868),(1323,1144046255204147305),(1324,1144024264971591785),(1326,1085498367650930864),(1327,131954818097257),(1328,841837009925958029095454613524),(1329,1148550411634450633),(1330,102763306749625409193877524),(1331,1044935730676441223),(1332,16712081639),(1333,2393611563733162676467502080507924),(1334,103915996954748),(1336,103366643851432),(1337,136903760986196),(1340,69521204589670400959856808),(1344,70125667485961969869168776),(1345,1121528263174127700),(1346,8781695141205641715878),(1348,3481957),(1350,136905372786904),(1352,6896645719727638112269359454502980),(1353,127005875388591),(1354,140200014921894),(1356,139652943814862),(1359,841874185612567443835707891794),(1360,262463237744553761983627837444),(1361,972894631594852533),(1362,9408911461310067622054),(1363,99139185693987379016704008),(1364,124806717800596),(1365,13208332683068834390054),(1366,1148555356685082799),(1367,792726454156722215),(1368,812120101089506725772176728081),(1370,1040432131183132807),(1373,140204511314031),(1374,108203214782563847118823462),(1377,126451958226985),(1379,140200014946454),(1381,815249400364433540),(1382,103367511432038389325045782),(1383,102763306749625409194074141),(1385,7969952822021810364549),(1387,1116992775226073129),(1388,1116992766971650089),(1389,7969930299079092404295),(1392,1135007169977704471),(1394,1135017065582338117),(1396,65289927250955013417255044),(1397,12080586869),(1398,626473226597632962875423891666),(1399,1135017065582633065),(1401,103366241173637),(1402,136354877857879),(1403,139654620749944),(1405,8458230324885248585012813404741700),(1406,131957301944485),(1407,138551887888465),(1408,140204712902846),(1409,1139531664621740200),(1410,1130522268155822230),(1411,13208332683068297371689),(1414,12544308437712955416644),(1417,131957301944492),(1418,77078171589914098054824056),(1419,77078356169944824760729720),(1422,9408812373322977894601),(1425,1144034165945630846),(1427,76774722469722402436710526),(1428,9408965509455546138830),(1430,138553432187084),(1431,139652943691981),(1432,1148557009375166637),(1434,1040453574143418569),(1437,103366375415956),(1438,999917329072070806),(1440,13134604256868827963428),(1442,767558489734897463724165423142),(1444,108203214755541699262603271),(1445,108203214755541699464142895),(1447,139100503318676),(1448,9408924972660920287408),(1449,107598678076773038438522948),(1450,140204713017525),(1451,139100503318692),(1452,140200350507184),(1455,1148550411634589886),(1456,8781695141208057897161),(1457,9408924972110828986569),(1458,2039897),(1459,108312969494662),(1460,89464347826474012186419205),(1462,119860593524836),(1463,1040449725718405270),(1465,9408924972660920205478),(1466,9298140916629932490900),(1467,3088743),(1468,108505556953967340825542712),(1469,1148557009375109293),(1470,1148557009375518910),(1472,8892375605650314944687),(1473,981902380337037398),(1475,77077913371529712034717864),(1476,7969952817076222886035),(1477,7969961829224622252167),(1478,17046642788),(1479,15827729787694709129230),(1480,1044935730206638215),(1482,9408911456363473461446),(1483,9408924972109419585712),(1486,1144032512986611838),(1487,9150670547930928717944),(1488,7969952822025300115588),(1489,139654889193593),(1490,1139548160852983981),(1492,9408857413717297979570),(1494,2941239),(1495,108505446021268330798006310),(1497,7969898762885376688276),(1502,138000857333908),(1503,9408924972659309617328),(1504,7646760607675248525644175455338518),(1506,1873549128207368272),(1507,108202698242201285109932073),(1508,1080983771162443888),(1510,70125667467949770584162437),(1511,70125667485961969869062276),(1512,70126220951332925597876358),(1514,70125667485965818562945222),(1515,16711753897),(1516,9408979020254428250318),(1517,8191327264457543311495),(1518,8523395679932774531204),(1519,1148555360107741359),(1520,1148557009375371469),(1521,107599010100150317097787465),(1524,767558491468895913001336619015),(1525,14462814868921438027822),(1526,16712081577),(1528,116560313360519),(1529,9408924972110828871878),(1531,1076488417469587590),(1532,2040023),(1534,77078245453459832895422638),(1535,1035950524204638342),(1537,130870499888153826834022420),(1538,7261394823392441142168785078640663),(1542,138549740380200),(1543,972878136772558983),(1544,999917878962176183),(1548,138549740314664),(1550,103366958029716727928528918),(1552,131404995559591),(1553,972895730301067430),(1555,8855513643798457016494),(1556,139649252040744),(1557,950370032092782724),(1558,1035950523265114246),(1559,569517707998579934010404946054),(1560,8486358058453056209064),(1561,136350717157416),(1562,103367622112502831582208031),(1563,2089338279360887753966861708214294),(1564,7859218307238809895077),(1565,107598678058756990325727277),(1568,19608465930102068645621777045601361942),(1571,1121515615501860904),(1572,1148557005952614573),(1573,119309629563044),(1577,124523196739434889154707464),(1578,12544240884268099248148),(1580,1044931882184417413),(1581,3088695),(1582,990910679573217413),(1583,139102516601013),(1584,887312492832915590),(1586,2040009),(1587,103065206037019005284663316),(1589,1148550411030347951),(1591,9408884439714182586569),(1592,1148555360108077278),(1593,14631280795),(1594,100616455241875),(1595,972888031773245588),(1596,9408879933364501004454),(1598,20106622192376148360051614625915256854),(1599,972895731106570390),(1601,76775017775289307506557078),(1602,9371927892924904915094),(1603,16712081609),(1604,2040021),(1605,999917878961954963),(1608,999917878962176135),(1609,131957301747884),(1610,2393557084698699248605933741490198),(1611,972895731106242695),(1612,1044931881915957383),(1613,1139528917520589001),(1615,139102986592444),(1616,139654889914454),(1617,1085495064887869575),(1619,17047404639),(1622,118209647952019),(1623,16913399929),(1624,66801121450496542247518344),(1625,139104999809221),(1627,140201759989950),(1628,7969930299079227113605),(1629,8781695141207319584934),(1630,999919528296767623),(1631,139650191532151),(1632,981901280825409620),(1633,138555109081201),(1634,1044931881915957381),(1636,56830784658964547859598668365763633174),(1638,255046176938117856474140295190),(1639,139104060407987),(1640,2039957),(1641,100617260753065),(1643,972895731106496695),(1644,139654889177209),(1645,118210252169394),(1646,116010624778388),(1649,104466155495590),(1650,17047715961),(1651,118211661512887),(1653,8560329705974398263431),(1657,120960574890117),(1659,1071984270166999175),(1660,118209782366374),(1662,118210252169382),(1667,212949263467218831024366600196),(1670,1035941177416278183),(1674,140200014921878),(1677,9408924972109151125670),(1679,9297974247153996890166),(1682,100617260728470),(1683,8892371099300029391014),(1688,9408979020254427988142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157c16a81d10245 0x217c209861d0e0a 0x123424780d30cb6 0x217c15b86d712d6) (w 0x13632d803d009a 0x2642032c06511cd 0xadc15d89a11a4e 0x19402c884a8107)) (q (w 0x22dc16487ce80cb 0x12342478b23047a 0x27dc0aa831b0106 0x1bec38887450832) (w 0x205c3c387911242 0x228448085e70502 0x212c47388650fe2 0x39403288f300b2))) (q (q (w 0x317c43e406590ca 0x71c653881100ca 0x454209804d10ca 0x3322026c651007a) (w 0x1e4c3c386e71242 0x1444032c5e70bfa 0x17f2041c5d10502 0x57a047c0e91782)) (q (w 0xf44308367056e 0x34c0de4097809a 0xf44308097120a 0x4441ab4097809a) (w 0x2484386812713ee 0x1cf43a080150d46 0x130c289814f0e92 0xf2403488e30ab2)))) (q (q (q (w 0x3943e586290742 0x11dc4e688b30596 0x90412d88790b8a 0x34c62f82570952) (w 0x1fb425188f91132 0x2fe4068847056e 0x31e0d781b105b5 0x71c4868059017d)) (q (w 0x218408a80971336 0x118201ec03d009a 0x322401e404d8cba 0x25e13e824e807b) (w 0x173420780b1046d 0x19ec5b489da8163 0x6b430787590d72 0x8842ef84fb027a))) (q (q (w 0x1d6c52140bf82ba 0x16e444940e39556 0x2a12074ca3b04d2 0x3fe2bb81770a3e) (w 0x168a08ac11d13b5 0xd4c38a411d8776 0x2aaa093c2b103ca 0x394041412b82ba)) (q (w 0x4fe0698256825f 0x39425782cb00c9 0x57e0f285a880cb 0x168a0bbc515134d) (w 0x1974314409d813a 0x14f409e881f0a92 0x205a0c5c8390c26 0x664436812b16ee))))) (q (q (q (q (w 0x12ac45e818b10aa 0x62e01e80171072 0x200414f84a30039 0x60c21e888305ce) (w 0x22f434688550436 0x79c01e80170956 0x1e1c4e086f11556 0x143c2f3827f0d8e)) (q (w 0x10f40c5868d10aa 0x196c46184ab117a 0xf400b86511192 0x62e2b2886c803b) (w 0x232432d88c3003a 0x7601e80170ca2 0x2a44a1882113cd 0x2a6026865d1602))) (q (q (w 0x5743b084211001 0x20e445e83210256 0x5c45d80a91192 0x27d438b4199807a) (w 0xc041f083e30ad6 0x1abc48986f105f6 0x1c2448f89211382 0x1a442a83550e16)) (q (w 0x20043e08b4f0792 0xc844368601020e 0x128453488bd0332 0x220c05488c90bda) (w 0x144c462843d117e 0x229445d801d1072 0x6420ccc017007a 0x82c49a80690dbe)))) (q (q (q (w 0xb8c15f88010f82 0x25ac4c981cb0a26 0x5c01e88bb027a 0x23240208839012e) (w 0x5c01e88c30ca6 0x6f66258600835b 0x21540d68b5910d9 0x264c0e881cb037a)) (q (w 0x17fc29a804112d6 0x66446186531192 0x229445d801d118a 0x2fb40ccc017007a) (w 0x229445d801d118a 0x248a0d6c03d002e 0x162c396819d123e 0x33343c1841902aa))) (q (q (w 0x6f626283210a16 0x26bc169846f17f9 0x177c0de80e510da 0x1fcc40088550946) (w 0x180445e877f0212 0x194c46485250c26 0x23140cc81ad1186 0x22ec452843d003a)) (q (w 0xa2200ec017007a 0x21520ccc6b902ba 0x1e1c4e0819905f2 0x22fc14088170f26) (w 0x20e445d8511111a 0x5c00e8023117a 0x2324461818b007a 0xf421f86510cb6)))))) (q (q (q (q (q (w 0x1354345418b802e 0xf40c580a9118a 0x207445e40a9802e 0x62c462801d0152) (w 0x230a054c017007a 0x2a44648653190e 0x5c00e818b118a 0x128c1de40a9807a)) (q (w 0x21b434688551002 0xf400b80a90ef2 0x13dc36387930cf6 0x215443688bd04fe) (w 0x230c34687790046 0x194432d888d1192 0x2a400e88c5087e 0x2f5c00b803d1176))) (q (q (w 0x66200ec0a9003a 0x207a011c13d1682 0x147c256403d8a92 0xba417584168153) (w 0x6b6069840e8317 0x6f645180dd13e9 0x4f42a082250f2d 0x8160b48a3083db)) (q (w 0x42a105c0cb0e75 0x31da112c4110f7a 0x37c475423d88b2 0x14ec37888e88483) (w 0x1b040f38bea848f 0x91e12386f11556 0x22da144c0d10e75 0x338a146c8f30a06)))) (q (q (q (w 0x2a147c59b059a 0x2d215dc3d107a6 0x10f445940b587d6 0x276c50985408593) (w 0xba6026830a85cf 0x612175c0f51029 0x186c5c084e90366 0xe0432085c10c32)) (q (w 0x13b217dc2d30ae6 0x1e3a182c3350a4e 0x144c17e86fd0b7a 0x1d44a8431d827a) (w 0xc9e2a282ee8647 0xd4a199c9df07f5 0x23021a0c2e3053a 0xe2c042434382ae))) (q (q (w 0xd2e50a8620810b 0x17640618c67159d 0xdbe15c862e86af 0xbf45a9438b8ab2) (w 0x2e0c00b8cc08743 0x10ac2e384f08757 0xef662d89fc8767 0x242a1e1cb050c4d)) (q (w 0xf8600e83c58c9a 0x10c421784710971 0x15fc19d84e887c7 0x1034235849487cb) (w 0x172c21543f58822 0xbc4179842a881f 0x40c08382848843 0x110600e88c68877))))) (q (q (q (q (w 0x16c460144618c9a 0x9bc272864088d7 0x34543fd84718b8a 0x232430085ff0206) (w 0x11863008a7308c2 0x180223dc23306a5 0x74539447d8206 0x314a242c8c70c02)) (q (w 0x1f043ba80690792 0x2324169827b02aa 0xc84242847d0c9a 0x118445e8507087a) (w 0x1cda244c8010946 0x11cc11a821718b2 0x14ac23e86cd04ee 0x11cc1698a4e88e7))) (q (q (w 0x11ce24284891072 0x11ce2398c871149 0x11ce2398bf91171 0x61a242c7750e79) (w 0x171432186410776 0x12261698d1504f6 0x230c23086531192 0x5240ce446188e6)) (q (w 0x129e32c84408943 0x11cc46180f51172 0x1cc40c446188c2 0x181c0b881a31722) (w 0x12b629589ba88e7 0x14c2257c1db1339 0x68e0ce81a30436 0x12de25984b1065d)))) (q (q (q (w 0x325c19344c1970e 0xcd41be845306b6 0x135e00e8856864f 0x1bb438180210cf1) (w 0x6fc0c44021865a 0x1e4c35c81390c1e 0x19e20dfc789123e 0x2d243b88269044e)) (q (w 0x17a42e980210ae2 0x1e4c37387870002 0xec0558d068043 0x23dc22a826304ca) (w 0x57414085e90f0a 0x10ba01dc6b90dce 0xf9c07a818f185a 0xc7c1a740ab889e))) (q (q (w 0x2f451f4227874a 0xc7e1ef83fa84c7 0x10ca196c5050bf9 0x19142e18579068a) (w 0x113c21544558c86 0x139613f893289c7 0x88436988430db1 0x11dc4de84cc89db)) (q (w 0x11444aa44cd8b72 0x2fe432d889a88a3 0x5642e2827689ff 0x196439c451585a6) (w 0xdcc27f8b83003a 0x242a27fc37906da 0x1464482452f803a 0x14ee068840c8a33))))))) (q (q (q (q (q (q (w 0x8b456380531529 0x3b4078874a8a8f 0x13743af81ee8abf 0x2f2400584fe83df) (w 0x21f411086fc89bb 0xd5e15483568acb 0x256448f88ff07ed 0x3224464456b8bba)) (q (w 0x7240e888128adf 0x15bc486457d835e 0x9ae0ae826a8adf 0x16822c1c033136d) (w 0x7440e4857d0aaa 0x57419080e88aab 0x8cc0c240e98bea 0x65c13c458f9a4a))) (q (q (w 0x123c24685c50aaa 0xb44390815f0c52 0xaa4171890f0e3a 0x10c20afc21b053e) (w 0x2c9a2aac3b70776 0x113c206459781ee 0x166e017803307ce 0x16c08545a9973a)) (q (w 0x259414088f31056 0x2bc5d082f710fa 0x8e434c844f1396 0x17441f3813502a2) (w 0x15bc2d4884b11ce 0x2be464859b1192 0xcc1f389031741 0x166e2278033173a)))) (q (q (q (w 0xf9c217833f0415 0x1a644e486fc8417 0x10bc18d84df02aa 0x166c20280b707ce) (w 0x27042f188c9015e 0x23cc26284d10e9e 0x239c2e882f7026a 0x1a642cd45a98ade)) (q (w 0x15922d6c8c9015e 0x4d447985a9098a 0x166c05b82f711ce 0x15962d688c9015e) (w 0x1592105c4050415 0x166c019820b12ea 0x1596464856f015e 0xc54298838d0b45))) (q (q (w 0x1cec5c5816f1932 0x74457480cb0b0e 0x54c43e81af0392 0x16b4105823904fe) (w 0x101401983e70bee 0x23242b780af0b36 0x131437e420b8aca 0xcc5ce820a880b)) (q (w 0x11a405683d68417 0x654591873b060a 0xf441e98027008e 0xcd459a835b06c2) (w 0x295c4ba844b16de 0x2e8a056c4f314b2 0xcc41e98b23097e 0x14b403c836106ca))))) (q (q (q (q (w 0x23242b780af0416 0x6562b785f7038e 0x5cc21780470349 0x57a182c521067e) (w 0x9144b1887d0b2e 0xbc05b81350d32 0x17442fe87930cf6 0x2bc10580ad11ce)) (q (w 0x11243f888c90ade 0x22dc1bb83e7081a 0x23242b7820b032a 0x165c63f8b22815b) (w 0x1034204802f091e 0xd7a0afc3e7097e 0x86c1828cc50b2e 0x32fc2f1852102e2))) (q (q (w 0x2bc1f38377015a 0x232422788c90ade 0x9fc4e58864815b 0x113c0af8ba2815f) (w 0x82c05680af10fa 0x2e8a056c56f1192 0x15bc05688d9003a 0x2be09e8404815b)) (q (w 0x111445b8c871219 0xc4429d415f8886 0x29e411a873b032b 0x82e1f38b8b05d6) (w 0x1e448186d10511 0xf9c5c580f50416 0x14b403c89ba8417 0xf441e98b228513)))) (q (q (q (w 0xc16204835d08d2 0xc1417b80af11cd 0x1a6419b82210862 0x1b44085873b016e) (w 0x2054479820b10fa 0xc1646483e7173a 0x4f441582f70819 0x2e244328aeb11ce)) (q (w 0x16c037873b0196 0x20544798973060a 0x212c1408195173a 0xf9c105887d0512) (w 0x112421f88b711b2 0x23240568b65121a 0x271a0afc15f086a 0x13ec26286af02ba))) (q (q (w 0x82c18084ec8417 0x82e2f982210a82 0x24f2144c55b13d9 0x3bc217430196f2) (w 0xdac1ba8494860b 0xe9c198800a86bf 0xebc1c7832e86ef 0xd1c65843a788d2)) (q (w 0x101600e886287af 0x101425fcbf910ad 0x20a429dc659080b 0x2784558456590c2) (w 0x1fa425f456f8986 0x216c64488550902 0x20bc2028a6910b2 0x12fc29d885e897f)))))) (q (q (q (q (q (w 0x218225fc8610aca 0x321c42f453b8a76 0x218425f88530a76 0x11ee23d82e2897f) (w 0x229dc6190c81 0xff60c184bf07fa 0x13061c08b970981 0x822b2c65710c5)) (q (w 0x12ec26f8b070076 0x6fc48f89c10ece 0x17f43c987890f0e 0xdfc42c84c5088a) (w 0x174c2c4885d109e 0xd242f485f715ae 0x216c282884d02ba 0xff442b88650982))) (q (q (w 0x2e52010c4bf0306 0x12ec26385630636 0x1e1c4e0885902ba 0x2b5c2e984450bfa) (w 0x141442685e90bee 0x12fc0c184c110b6 0x841fe8857096e 0xff442b886508a6)) (q (w 0x1ee450e84788043 0x111c2fe87910e22 0x17dc56b851b0bd2 0x8442984bf0ba6) (w 0xc2c2b24021909a 0x219425f802105a6 0x13c65e83448043 0x21944f288628077)))) (q (q (q (w 0x138a0dfc6510cae 0xec40df430b87ce 0x60451843fd874e 0x20bc1ea809f0d92) (w 0x15ec2b981590042 0x19440df885f10ca 0x11b426b83a70cb6 0x27c442a838f065e)) (q (w 0x114c608409f87fa 0x27e04f8564837f 0xeb4197c92b083d 0x2d245f443a78762) (w 0xff6037835c875b 0xd72260cb6706c1 0x30aa212c4251966 0xdac59744df80ea))) (q (q (w 0x1014328886089c7 0x12cc4f245878c3a 0x197431745978af2 0xa54580459b8aae) (w 0x16a630989e50af6 0x135c2d4859b096d 0x168a2cdc58710ca 0x262410d85a98c7a)) (q (w 0x155c010865d105e 0x27c43284d7096e 0x8630e840510c2 0x27e21981030855) (w 0x101632e8b3105ad 0x27c442a802110ca 0x1592010c5870b36 0x219225bc41309ae))))) (q (q (q (q (w 0x8632880210b2e 0x9e226bc33f085d 0x2b4a2b2c23501ee 0x704269458781a2) (w 0x102401884748383 0x166e30c8b288063 0x190c14a81ff13c9 0x28a420542958c26)) (q (w 0xdf419a84c08b5b 0x135412344c188a6 0x16ce27f8746848f 0x20ea078c0f11569) (w 0x22ca2dbc839002e 0x14662ca88470a32 0x1656462801711a9 0xcf60bc833d18f1))) (q (q (w 0x16fe06580d106e5 0x6940efc23303bd 0x11cc03c888b04f6 0x116419145e38a4e) (w 0x16cc28f83608647 0xd92302c2f105de 0x178a186c30d07a6 0x15741b745e382e2)) (q (w 0x15761a2842e86df 0x212164c43f0591 0x3d42af4085838a 0x157e16889b0838b) (w 0xc1205fc27d017d 0x12cc1d3430587de 0x39e2fa80e6874f 0xe82196c5e50659)))) (q (q (q (w 0x17744cc43a18bba 0xcbe259832e8c1f 0x15aa105c27d0415 0x13ec057456b85fa) (w 0x18462f9864e815f 0x6f2047c5f3011d 0x141c074418b8316 0x6f62f983ac81d3)) (q (w 0x8a1d6c4470fad 0x13ec0cc402389f6 0x10962e184248333 0x23c20f6c6d503d9) (w 0x239230bc8b50a06 0x23c230dc8f109ee 0x338a310c90709fa 0x1444424462d83c6))) (q (q (w 0x146c424463391ca 0x192452c464f916a 0xbcc66b874c8cc7 0x1c7413a466985e2) (w 0x6265a281888cf3 0x17f233ec0cf04b5 0x23b2340c5d3088e 0x21dc47088450c22)) (q (w 0x1a1600e88488c23 0x183a1ffc5b907fd 0x16ec3c746898b72 0x270449245bb9372) (w 0xcb43c987870dce 0x1a2e2f2850502ba 0x1a560ae85f30f8d 0x1ce234cccd91215)))))))) (q (q (q (q (q (q (q (w 0xdc2354c0cf0192 0x10c5c88a670392 0x34520e4c25d0e72 0x18821b8c0ed046a) (w 0x13cc239861712f2 0x724303861a88e7 0x72627984730292 0x13cc0e485090c35)) (q (w 0x16942b9861a8393 0x1cf410d84c3077e 0x120c61a8921195e 0x21ec40787ef0946) (w 0x427984370392 0x431986991216 0x117454641c99216 0x14342898907116a))) (q (q (w 0x11ce42481c911ca 0x23c42838a491169 0x13cc42481c908e6 0x142618384ec88e7) (w 0x14364788a690391 0x1f32310c4830fdd 0xf1c310858d00d2 0x17fc29188e5116a)) (q (w 0x72447884731092 0x1982286c50d120e 0x1d41a64523816e 0x2ecc0858231069b) (w 0x1fa463288b48b1b 0x212428688e50c42 0xe8c503450d8392 0x1fbc40787cd0906)))) (q (q (q (w 0x14321d1c43707b6 0x1432330c1c91432 0x198234cc1c917da 0x142c47243a38746) (w 0x2392330c907116a 0x198440e88f109ea 0xc0e48699120e 0x231a1d1c50d0746)) (q (w 0x42a286c3a300b2 0x2bfc2b746618f3e 0x11dc03788b50c9e 0x2a8c4a2873905ee) (w 0x19842e582310b0e 0x42c3e6880f0946 0x10fc42483a3118e 0x1e2c40b88e48cc3))) (q (q (w 0x17f234cc4c30e82 0x24843c8841b0b56 0xbdc23c87090e22 0xa0434c8477035a) (w 0x172c116887b15c2 0x10fc2f383a3118e 0x193c565880f0946 0x22d442487cd15fe)) (q (w 0xe8c463866108b2 0x6440c58206835b 0x1e1c16086b91242 0xa0440b80830f26) (w 0x534505887b15c2 0x203c2f388fd026a 0x33620c5c01500d2 0xb742bb85c50c82))))) (q (q (q (q (w 0x62c12d812304b2 0x10fc472865b120e 0x22d442487cd0c9e 0x231c286866108b2) (w 0x62e40784a30746 0x19444e0812b0e0d 0xc8447283550e12 0x62c0d64191887e)) (q (w 0x2bfc034819111e2 0x22d442482390f9a 0x231c33084590c9e 0x242a0c5c50d0746) (w 0x231c0c581919912 0x190c487418b8746 0x11a40418065057e 0xa0447285cf0c66))) (q (q (w 0x172c43d894516ea 0x212409f8b3b0b8a 0x128c0c8843f01b2 0x14340c58103101e) (w 0x243a09fc3a3118e 0x18cc321828100ca 0x11a423680430b9e 0x21244a28b751276)) (q (w 0x231c2868b89087e 0x147c1a340658746 0xd741b28caf00aa 0xfd4208836b071e) (w 0x1942e582591872 0x104c09f82b505ba 0x40c40781910202 0xe8c463850d0316)))) (q (q (q (w 0x2ac41bd84c280ab 0x1cc4490870f0e7a 0xbdc23b856e80cb 0x106c1ec8aa3128a) (w 0x22d43278aff00ca 0x6442f3843f00aa 0x40c3e6880f0946 0x143442483a3118e)) (q (w 0x258a02ac18b01b2 0x9fc2ea89ef1426 0x3cc077873880cb 0x8f45c4834c827f) (w 0x6da0c8c0d30216 0xa45ba807b08d2 0x235c25e89cb07ce 0x644069810b0316))) (q (q (w 0x28cc4c2810a8053 0xa60c8802901a6 0xb74485864319b1 0x3184644846d08d2) (w 0x272c1f380f316ea 0x34c02a88d7097a 0x34c02a40298052 0xa6014844f11ae)) (q (w 0x8b406780c9129d 0x2a042968cae80ab 0x32439c833700f2 0x231c1d188d708a6) (w 0x2d820c5c0cf0052 0x7c42a281a70b3a 0xcd40f841918a5a 0x2aa4657852d0322)))))) (q (q (q (q (q (w 0x3d4079813f0296 0xe8c46b84531206 0x64603c8029118e 0x235c228818b1215) (w 0x64401488c70746 0xe8c46b84511216 0x243a0c5c029118e 0x32bc53682dd17be)) (q (w 0x64612d8bbd0ca2 0x59c2588c731311 0x1944657890f05ae 0xfbc09f866f028e) (w 0x235c0c8814b0e72 0x64601488c70746 0x239424c856b1789 0x6b609a814705ae))) (q (q (w 0x120c0d688090245 0x243c10d8aff0fde 0x111c0c88651195e 0x22d401488c715de) (w 0x2fe448541238316 0xe8c46b81230323 0x235a091c029118e 0xa446383a317f2)) (q (w 0x2b9424c896683e3 0x2bfc0d6819d0326 0x32bc328821b121e 0x2dc1d188d70906) (w 0x32439c89850fde 0x2bbc0918107019e 0x22d40f8890b088e 0x48e01488c70316)))) (q (q (q (w 0xfec1ee83df0225 0x9c39c411387f2 0x10b40db83ef19ba 0xe8c0c888d68317) (w 0x2bfa0c8c029118e 0x62c24c84c30b1a 0x235c3f784830216 0x17f43c887450746)) (q (w 0xa0431985d30bd2 0x48c42486311a3e 0x64401488c7088a 0xcdc57f84c28317) (w 0xf64216842f0932 0x1fbc24186a90a46 0x1e244ac83a311ae 0x17a42fe87910e8a))) (q (q (w 0x347c14086330ba6 0x111409188490c62 0x62c0c88029118e 0xefc0948afe8317) (w 0x12c425984c30032 0x11e2094c4990852 0x18cc42488b515ca 0x231c22287cd0246)) (q (w 0x190a0c9c1910052 0x103c2e1825705ba 0x1a2c47841ad8856 0x64c0d6831b066a) (w 0x1e4438887450252 0x21ec2f482810bfa 0x3d409f80fd0202 0xe8c46b818b01b2))))) (q (q (q (q (w 0x48c31985d31092 0x1fbc2418191088a 0x28d2094c029118e 0x126421982d70b96) (w 0x1d141aa84c30636 0x17f43c88caf0e22 0x347c03485e90502 0x41c08188b515fe)) (q (w 0x235c318812908a6 0x18cc2e988490746 0x64422287cd0246 0xa446387ef0906) (w 0x3452014c19119b2 0x1a9c440412388fa 0x190446b83bb112e 0x48c2e2865902b2))) (q (q (w 0x3122094c2d30b12 0x5c4147418b8572 0x1c7423184a08323 0x17dc25f4193859a) (w 0x6de1e488de835b 0x21820f8cce7037d 0x217a11ec1ad096e 0x195c32d88630042)) (q (w 0x8f442b81ad10c2 0x6b61ba859a8043 0xd4a028c3b900a1 0x8f610d82b714e2) (w 0x130c09a856b0e7d 0xf24283825b1196 0x233421a810714e6 0x321c5348601114e)))) (q (q (q (w 0x2c0c23b865111aa 0xd9c65388d91076 0xadc11e87c305c6 0x2fb432888d4851f) (w 0xb8c1b388d9051e 0xa2147c2b7047a 0xd3614783478cae 0xd361a68bed11a9)) (q (w 0x55c37386b90311 0x49e093862882af 0xa7c0c4c0c308fd 0x76c01043658fc6) (w 0xee61de86c686f7 0x247c4e080231195 0x1b1c3c987890f0e 0xa0414780210baa))) (q (q (w 0xeee5be88cd0a0a 0x250a147c28f0041 0xef632888d90cba 0x31521eec9891075) (w 0x1f8c45384518186 0xafc1dc81551462 0x1e244ac827f0bd2 0xd944c4446d8d8e)) (q (w 0x2704011883b08da 0x1e243c3867b123e 0x8413f86c70f26 0x174c48b847716aa) (w 0x12ac46684f71172 0x8e32888d9077a 0x18940b383bb07b9 0x23641de80230ab2))))))) (q (q (q (q (q (q (w 0x8e46589170ca2 0x32dc09386251311 0x123c2468b830c26 0x194446c83bd0046) (w 0x20ec05f828e86cb 0x49c2a488cb06ca 0x12ac4668613196e 0x12345c1865111b2)) (q (w 0x1341de8023091e 0x1aa011c65111b2 0x8c43789af0d4e 0x8e32888d9077a) (w 0x8e011865b11a5 0x4e4104807f0cfd 0x13648f85511876 0x49e011865711ad))) (q (q (w 0x231a09cc2b70041 0x190a104c01d0cae 0x7445343658c32 0xef62598b148777) (w 0x223a1eec0f309ad 0x1964469446d845a 0x242464388b688ff 0x202c64387fe8943)) (q (w 0x12f625187fe896f 0x86c14889470781 0x192c233841c8523 0x17c41d28bc7009a) (w 0xf0427981d9098a 0x17fc0ed84c30f7e 0x1f7c4a680bb17da 0x22a4181829105c6)))) (q (q (q (w 0x1d8439e864d0942 0x39420d87311242 0x7c2f888ad08ae 0xfec25b84a307ee) (w 0xe8c2ec848112b2 0x22c421a83db002e 0x17dc4d5845d127e 0x25340818918803f)) (q (w 0x25641fd801f10d6 0x17641ed845d086a 0x26ac00b83a30902 0xa1200fc93f0bee) (w 0x24fc05b894d0206 0x4f412740bb88ba 0x87c126835717da 0x12f448d80d91a2a))) (q (q (w 0x84154864d0942 0x1c7c33d89210876 0x22a405d83fb0e52 0x22c41ed84350fbe) (w 0xe8c24085d908ba 0x24fc2fb89ab002e 0x5c32683a28177 0x208c026891c83b7)) (q (w 0x1cd439686a3003e 0x1f7c25180e50836 0x10d422b87bf096e 0xe8c2ec83db115a) (w 0x26ac2fa893f002e 0x13cc5f683c10bee 0x17fc28e88ab098a 0x7e22e88b11152))))) (q (q (q (q (w 0x2ec2f88a691155 0x26ac458801f10d6 0x7e30085f708ba 0x13656580c90b65) (w 0x2ee46b83a3118d 0x2ba0d6c4b10359 0xa4611089db0a12 0x602181c48107f5)) (q (w 0x260c2d043c183ee 0x12c45e443fb8b4e 0x7c657890488cf 0xcd41fe85b28943) (w 0x119a1fec45306fa 0x326c1f38b3d163a 0xddc2aa832e88cf 0x12c444f44b79792))) (q (q (w 0x19ec2a18064897b 0x5840b189a3042a 0xee430887eb0f26 0xb5416c81810bfa) (w 0x225447a82bf02ce 0x9fc2ea85e904ba 0x71c23388c3088a 0xcd4476833708a6)) (q (w 0x128400e88d31162 0xc0225fc01f120a 0x158c47688e105b2 0xc6c19a84bf147a) (w 0x111413f85d50bd2 0x114c0e384671186 0x2414250801d11a6 0xf0a180c8b1003e)))) (q (q (q (w 0x10c21e1c38f0722 0xc1426f83c3084a 0x12f425b8301085e 0x234c45881c708a6) (w 0xc0600f84a1003a 0xa7c3f5867b0311 0xe442fe862f0f26 0xd742798445071e)) (q (w 0x326c187899f1186 0x234c13f85d50bd2 0x12444404189803a 0x2f2458e83e7060b) (w 0x234c229804f0312 0x62603a8613003a 0xcd419884291651 0x3cc07785b30312))) (q (q (w 0x234c0e386130602 0x7c48284a1003a 0x7465741899162 0x7c482830191a6) (w 0x10966308a548787 0x6140b38a110539 0x3240778902853b 0x263443a8b5488cf)) (q (w 0x10c45828caf038e 0x16cc229833701e6 0x241406980cf0192 0x2bf412d44a18042) (w 0x25ac36b84a1096f 0x241465781c7056e 0x12dc36b44a18042 0xf0a25bc2b712d6)))))) (q (q (q (q (q (w 0x22c400f81890942 0xf0e68a81c68313 0x1fec6738c21085d 0x114c0e382d3147a) (w 0x32bc00e88d301ea 0x21dc458801f120a 0x4c40e344a18312 0x114c63f8585195e)) (q (w 0x241407a85e30abe 0x4c42e583c28263 0x1284482830101ea 0x62443b88b1003e) (w 0x47e23d811e8263 0x239c07d875d098d 0x3ee4b088f31096 0x11e024804704f5))) (q (q (w 0xb441a9855b0139 0x1261b582cd0e3a 0xae404ec6571169 0xc0632888b68313) (w 0x8640c482e305a6 0x22d432e83008313 0x262408f43c38cae 0x62438e83c308f7)) (q (w 0x5c32b81c88787 0x282a0e4c0f5114e 0x7c0e483c30312 0x2e9445a41898262) (w 0x9ec2e282dd0c9a 0x1c6c5058179156a 0x161c0854179940a 0xeec22783e701ea)))) (q (q (q (w 0x193445a41c981a2 0x5e60bc81c90787 0x22dc1698b7d0139 0xeec1e1417982f2) (w 0x1ec68a86d1116e 0x3411a80ed0c0e 0x229409881790012 0x325c3fd407b8312)) (q (w 0x113c1f380f50156 0x3b41dd809c81db 0x6e204ec651116e 0x27445240ed8a6e) (w 0x8203dc18900f6 0x53433e409d854e 0x120424387e0829b 0x6261a3802082f3))) (q (q (w 0xf4c144851f0091 0x317c36e404985a6 0xb8c0a785590092 0xadc5ab823d15e6) (w 0x8411681890eee 0x10320a7c07b0262 0x544017803308b2 0x103408182788393)) (q (w 0x1c188802b02fa 0x147c0e481d70112 0xd4c38e804905a2 0xae2e285c3059a) (w 0xf4425c818f1705 0xd4c024802b0b4e 0x743148615059a 0x472015c71d0ab2))))) (q (q (q (q (w 0x1b7208ec4b907a2 0xb341a980490056 0x8a015c71d0ab2 0x8e40154023803a) (w 0xae098807b029e 0x14b41fd80790321 0x1c741a985590056 0xb44166813100f6)) (q (w 0x11ec015c2d103ca 0x3d401140498262 0x12417182190356 0xb8a024c1310056) (w 0x194407d41918426 0xde403a810b016e 0x188c2e6823506ee 0xc6c264853d0aae))) (q (q (w 0x3ee22980f5085e 0x47413b8469199d 0x18d40aa80fb023b 0x7c467380f504f6) (w 0x79407f82130046 0x7c407a811c81f7 0x3ec2a480230426 0x1240f2802b00f6)) (q (w 0x794102814f0262 0xae098807b0092 0x1262bf833b065d 0x21dc00b86590745) (w 0x1ec5fc886e80f7 0x1ec644886c80f7 0x3ee25187f880f7 0x3fe3f080170fc5)))) (q (q (q (w 0x15aa08eca830c01 0x2b34014872d0902 0x242408e85ed002e 0x4d4422813711c2) (w 0x22c421e80d913e6 0x3d446984a3103a 0x13406782851016 0x8b4091822d01e2)) (q (w 0x3c61f8811c809b 0xf6c09887270fd5 0x241c07888c3086e 0x8442288e1003a) (w 0x136292807b009a 0x1360268bf911a5 0x243a078c2d30315 0x16e42dd411d8cb2))) (q (q (w 0x322405d418b863a 0x196400e81ab97f2 0x194c46c41c9809a 0x2fe40e4812903e3) (w 0x472026c04d00f6 0xffc504407b8ca6 0x26d41228a890db6 0x122c09e82a90186)) (q (w 0x17642eb88ba823b 0x6e64ea81b88253 0xbf4289813d0315 0x136534804c8317) (w 0x7262ba833b09dd 0x17641ed84370605 0x4c2102c0170746 0x142c47d42138cb2))))))))) (q (q (q (q (q (q (q (q (w 0x2f7407985b2848b 0x55c07382e6854f 0x97417286e70cf6 0x82073c13d0442) (w 0x3bc5ee42cd884a 0x15ac38542a7854e 0x188446342e788f2 0x116c2208a728607)) (q (w 0x30c0c5431d8c02 0xf2c3e1432f812e 0xadc24182450e16 0xbf407f832f0042) (w 0x10d44d588cb11a6 0x180400b8a690b6e 0x17dc18e83f10176 0x1365fc8525009a))) (q (q (w 0x3fe5fc8a6908fd 0x1c9438784790f91 0xf6c09b82fd07ee 0x2a0c42288e10902) (w 0x3fc22e84350a4a 0x1964534845b0252 0x17d429f40ff809a 0x91632c801e826f)) (q (w 0x136300804d01fe 0x20e207fc2570041 0xbca12bc83705fa 0x3c26e42b78016) (w 0xc6c552431d8022 0x26604c87c8865f 0xc7215bc00f056d 0x26cc1a3c48d091e)))) (q (q (q (w 0x12041fb40498092 0xe8a1ddc3db086e 0x1e321e1c01714c2 0xc420543118622) (w 0x18aa018c615091a 0x2f8c12343cb935a 0x2704544849f0936 0x120438f87250efa)) (q (w 0x131427c82570776 0x212441c883d0252 0x20cc41d82e91912 0x7c1a4804d107e) (w 0x4a65fc86310b12 0x30a21ddcbf91075 0x741dd41298252 0x18da094c1291092))) (q (q (w 0x116c41c43bb8ada 0x211400b8c1887a3 0x4a662383d10252 0x1bf21e8c4f50a95) (w 0x18021fbc3070286 0xedc4f241298252 0x324a1dbc4b3083e 0x24dc43484090cba)) (q (w 0xf9c1db89ad0796 0xfee309801d1076 0xffe2e1861916e9 0x4a442383fb1819) (w 0x195c23943fb9096 0x211c0008017083f 0x4a461944258252 0x139c20286ba8883))))) (q (q (q (q (w 0x211c5aa86d70736 0x6f437644738252 0x95c531883f074a 0xfe426185b90996) (w 0x27043a28143140e 0x1e443b786e712b2 0x93c3c987890f0e 0x211c22285e91082)) (q (w 0x30c11084830252 0x25820dec37f1072 0x17f427982578516 0x126425886ab037a) (w 0x21142cb883d080a 0x212423980210cb6 0x1114212883b0882 0x93c1fd88390ba6))) (q (q (w 0x4a442385e91096 0x95e12b88488517 0x13cc32d8657108a 0x174c21a824f0bfa) (w 0x21221d2c129108e 0x6f432b802105f2 0x12cc25886ab107a 0x17a41d2849907e2)) (q (w 0x1fd20dec129108e 0x12640de883b186a 0x17a41d287871242 0x211c35d8129108e) (w 0x107c00041bd8252 0x4a4423883b0b6e 0x114401043a587e2 0x195c4248b7b107a)))) (q (q (q (w 0x196c42282d70906 0x25640de8129108e 0x114c41b41bd8f12 0x95a0dec3a5037a) (w 0x6f42fe84f30cae 0x93c2e9865b108a 0x10d409488470bd2 0x19742cb83ca837b)) (q (w 0x195c42288490c26 0x93e09488470cb6 0x93c41d86570d09 0x6f441c8129108e) (w 0x6f63ea884b0516 0x21245be865d023d 0x211c32d8657108a 0x47e41882d30252))) (q (q (w 0x47a127caf30041 0x32ea08fc84b037a 0x194408f41bd8a3e 0x4a60948846823f) (w 0x190212bc10f0525 0x4a20f9c57b03e6 0x2464010411f823e 0xdd4258803a8253)) (q (w 0x8c611880208077 0x2dba145c0d91261 0x51c010429381e6 0x8de11c8236828f) (w 0x8212ac2550041 0xabc010425984b2 0xad615a8020855f 0x82069c0d30041)))))) (q (q (q (q (q (w 0x8e406b425b84b6 0x326064802081af 0x82067c0cf0041 0x8b4010414b8296) (w 0x9461288020845b 0x82129c2530041 0x8e40a8422f845e 0x54e11c815282a3)) (q (w 0x821d2c9450041 0x9401043cb958e 0xfee5488020804b 0x6d2111c2230041) (w 0x2bec01041b58472 0x107e3cf8020880b 0x82212cb7b0041 0x1b5c01044419676))) (q (q (w 0xbe617c802088a3 0x82239cb030041 0x2634010436786ce 0x12866568020893f) (w 0x2fc202cc0590041 0x30c401044bf8472 0xa1614280208997 0x222226ec6930041)) (q (w 0x12a401044df8472 0x6a60d480208953 0x82284c68d0041 0xacc010450b8fe6) (w 0x2c611c80b08567 0x82257c4af0041 0x151c010450d9596 0x8e611c88848a3b)))) (q (q (q (w 0x82014c0290041 0x33740104523977a 0x14de33e80208a4b 0x8202ac0550041) (w 0xd34010446d88da 0x5360a68020869b 0x8211ec23d0041 0x119c010453f96aa)) (q (w 0x10ee21d802088cf 0x22f2010c4b70041 0x1b0a25bc8c5009a 0x1a3c07582c1058e) (w 0x265a002c0050cd6 0x12ea075c4eb14ba 0x13ae2f9815d175e 0x80e16a82e10405))) (q (q (w 0x22cc3058b9f06b5 0xcd465c83fc86b7 0xe3c1c8862e87fb 0x242c1d380410f4a) (w 0xe9e4828659038e 0x150e48580410c5d 0x149c1d982730c8d 0x170c2188c6f0afe)) (q (w 0x9ce19a842b0b8e 0x1861a180610cd5 0xece234838f0f49 0x175c5a987530e45) (w 0xf9c2258b1c8a8b 0x152e19b8bce8a8f 0x2fc0ee82870801 0x1a540c283090e56))))) (q (q (q (q (w 0x158c2bd853f1176 0x28f42ab88bd0fc2 0xdfc46188c716fa 0x12c42598cc10cae) (w 0x230c14082d712ee 0x12c431f41dd9192 0x2fb4462453f8c32 0x128c5b28ccc8aab)) (q (w 0x21b40ae880101ca 0x162400f88b908c2 0x13445e88bb1072 0x88413f82688adb) (w 0xe8e00b83a28adf 0xe8a2bfc0b704b1 0xf8448645858cae 0x13cc47782fb0b1b))) (q (q (w 0x35647c843901aa 0xe8c240877d11c5 0x166c06a88508b37 0x14e43db40d58746) (w 0xbf41d1848107b6 0x35442384390a26 0x161443c84a311c6 0x256462a88e281ab)) (q (w 0x95a29cc4c30e7e 0x28c10382c50542 0xf7c17f80950cca 0xfe408985bd0b6a) (w 0x1cf43438959140e 0x129426187490e7e 0x120c06183c90bc2 0x144c2b5409580d2)))) (q (q (q (w 0x30c25285388147 0x86448241138906 0x3c4485865905c6 0x1fb4089890d05a6) (w 0x14e2089c7cb0792 0x171448681590932 0xb7448582770c9a 0x1f2c1e481130572)) (q (w 0x44e3f684830186 0x278a103c6411219 0x129404a84c3064a 0x211c2838069040e) (w 0x23bc2af81fb0b8a 0x282c2c78d2504f6 0xf2424181130e3a 0x226407a87cb0fda))) (q (q (w 0x256419940958886 0x2352089c5e10daa 0x23e406a8879012a 0x56c0708268812b) (w 0xaac37a876c81ab 0x2ab417142078aa6 0x7c212bc167030a 0x2fb446982710246)) (q (w 0x118c17142ab91aa 0xaac0c982750466 0x7c20c9c1c500e6 0x2fb446981930912) (w 0x1ea0c9c8d5009a 0x1342af848903ca 0x64c46a8bed11a6 0x614237860080f7))))))) (q (q (q (q (q (q (w 0x9c4231819d0292 0x32820f8c0730466 0x7c4669812303ca 0x23540c9807b038a) (w 0x48e54486ca80f7 0x64e301852b08fd 0x134446981350959 0x31543928a8907a2)) (q (w 0x233426282fd09f2 0x42424085d9009a 0x234c1a687e30186 0x232c53989ab0cb2) (w 0x64e46a819311aa 0x26020e2c4830fc5 0x5042a6849d0542 0x183c1d084c3059e))) (q (q (w 0x2a2439f85670ad2 0x1c944ac869b1382 0x30c1fc87290e3e 0x1f8c3e188d90352) (w 0x221c46781070ca6 0x10d403d886f0be6 0x234c1e385ff09e6 0x2334262880317da)) (q (w 0x26ac46582fd009a 0x235c3008a73038a 0x232a03dc8d50326 0x2334147872b0612) (w 0x235403d883b009a 0xb2c32988d30fc6 0x1c4423c87c28327 0xbf414286f30eae)))) (q (q (q (w 0x41c08184f31196 0x17fc21a8a731356 0x20ec02688cd0c02 0x23540c9886f00f6) (w 0x17fc4d485348327 0x235403d804d0c02 0x235c0c988d905d2 0xad416e84dc8327)) (q (w 0x2dc20282590932 0x315437981350986 0x256448f856b0e86 0xbf4558870b0e1e) (w 0x232c28383c90886 0x1344668589003e 0x1f0c45c817908fe 0x235403d883b1912))) (q (q (w 0x19340c9407b8326 0x180203dc07b11b2 0x1ec40141938876 0x315409a857e80f7) (w 0x71622189590ad6 0xee20f8c12700f5 0x9fc2f481e703d6 0x7ae11880fe83cf)) (q (w 0x1ea12cc01d11a9 0x59c4c44271803a 0xfac1f482b684eb 0xa3e0f18640850b) (w 0x8b426581750cf1 0xaae32c852e82eb 0xade0798c831921 0x15aa0e0c1c30381))))) (q (q (q (q (w 0x1daa121c9590486 0x258a131c55304c6 0x2352162c6c712a6 0x96a174c8b3183a) (w 0x18436143338296 0xfea030c25d05ca 0x256417e8405099a 0x48c39242e5923e)) (q (w 0x177462a82fd09f2 0x22cc4d5896c8247 0x47a1a6c0f30826 0xf46279851319d6) (w 0xf7e3148b130c55 0x27ba181c1790605 0x12421f4c5df09da 0x1e221fdc36b06ea))) (q (q (w 0x12c50b443b8226 0x113c06980f30216 0x8617c802088c7 0x47a237c2bb06b9) (w 0x4e407f41a7834e 0x138c273849e88ff 0x25aa244c431160a 0xe6e09c84510736)) (q (w 0x12761cb839106b9 0x3fa256c5230c81 0x172c07f44cb8b92 0x53615a814c899b) (w 0x262268c0f50795 0x194443e40999472 0x3d4083848889bb 0x15609c844100aa)))) (q (q (q (w 0xfc432b802903e2 0x11e424187b28883 0x1c443c482fd080a 0x17f45c683010f22) (w 0x110465f84dd0502 0x195c0148139023e 0x11fa180c5d3088a 0x2322220c0c90462)) (q (w 0x118c16644798ca2 0x11e4166c0d3089e 0x7c432b80290272 0x23cc140881e88c7) (w 0x1524328887d11ce 0x93c09a85c50c52 0x1b240de84210a6e 0x2a643d081fd03fe))) (q (q (w 0xb8c15983fb05b6 0x110408f823d08e6 0x4e4166805508a6 0x7f62fb81c7088a) (w 0x118c0fe87990601 0x7c432b8029023e 0x53408382a683fb 0x6b458081670042)) (q (w 0xe6c1fd831d09ce 0xb340fe82f908a2 0x7c432b80290272 0xc74273889e83fb) (w 0x11441cd80fd07f6 0x6a602c81a90a16 0x32ba180c4b10231 0x262c5e741a98352)))))) (q (q (q (q (q (w 0x1e429689bb0296 0x622231c46708a6 0x7f40f881a90a12 0x41c4ab847e8353) (w 0xd3c24c831b0912 0xf24385873f0986 0x2e7449687cf05ca 0x2e3446488b714b2)) (q (w 0x4e423189110ca2 0x52c0148059111a 0x170c30a8c84869f 0x12a424f810701fa) (w 0x1714117809c88cf 0xd3c0ce825503ee 0x4e4171846708ee 0x6a40f886570052))) (q (q (w 0x122204ec1fd0436 0x424672844105e2 0x1cc03680590202 0x2740d481fd03e2) (w 0x2762fb81a9038e 0x694477816d095d 0x315427984f9016e 0x130c39f895905ca)) (q (w 0x17743e584a50792 0x110c3b18477101a 0x4e4220846711c6 0x86c23180291166) (w 0x231448681c70c9a 0x2740f8805917f2 0xbf42028bc48353 0x7f628984430792)))) (q (q (q (w 0x9b412acbad178d 0x87c20780d90636 0x13ec262815d0216 0x23bc0678075049e) (w 0x26ac1a681bd0842 0x1e840ff81fd1166 0x110408f82b305b6 0x11dc17182bf118a)) (q (w 0x11cc1fd8a990f96 0x17bc40684a50352 0x71c11e805510f2 0x19340148139059a) (w 0x238c04e890d03e2 0x3240f54055813a 0x7ae5d6826c8353 0x22cc4d5898b085d))) (q (q (w 0x226a0fec89b01e6 0xb9a0ffc0ef01e6 0x8f6289844305fa 0x1560f88bf900a9) (w 0x2fe415a82d710a1 0x2412127c1390052 0x80a159c6590af6 0x2c1464b898b00a2)) (q (w 0xdb415986410b86 0x4e4014837b03fe 0x2fe41de82b502ce 0x12c4157811b0942) (w 0x14942ae4051849e 0x1c085802700ea 0xacc32042db819e 0x80a172c5230567))))) (q (q (q (q (w 0x5fc26485cd0c72 0x26c172814b04a2 0x1c06782db084e 0x134412784b300a2) (w 0x59c09c802906f6 0xd72028cbf9056a 0x8f4459835b074e 0x4d4019811f11c6)) (q (w 0xffc291816d118a 0x59c3e58641154a 0xa43f68487056a 0xdec02885810272) (w 0x4040678bf90962 0x9c256409b8852 0x59c067809b0216 0xdec0288581056a))) (q (q (w 0x135c2e18640804f 0x128401381ff06da 0xabc25883bd0236 0x1442c082b502ce) (w 0x16043228bf906f6 0xad40b3837b00a2 0x1cfc0e288e2804f 0x1f2c27983c90986)) (q (w 0x1964482835314ba 0x10d424385c50c72 0x47a028c2b30932 0xef204dc8e3047a) (w 0x26ac462824f00a2 0x1fb40b38027089e 0xad4157837b0052 0x7c402a8bf90272)))) (q (q (q (w 0xccc04d4027813a 0x23ba028c25b026a 0x238c2b584f907a2 0x130c39f81a91136) (w 0xf2426584350932 0x1204028825b026a 0x41c3e582f90052 0x46e5fc82cd118a)) (q (w 0x46c16b81470135 0x1f2c240825b026a 0x231417c8029020e 0xf7a04dcbf9059a) (w 0xa4309896b03a2 0x41c12d411b8cb2 0x26c5fc89050236 0x27402a80271356))) (q (q (w 0x1144014409b83e2 0xa9a08dc4770902 0xef40b38bd9029a 0xe6c17c8b1707f6) (w 0xb345fc802908a2 0x2fe404d88510297 0x9c0f8809d00aa 0x1cfc4ac8a9e82ff)) (q (w 0x2fe40d4889a838b 0x12c4214846e8353 0x14416b810b1166 0x6a40a680250066) (w 0xb34462811b04b6 0x226a012cbf90f96 0x2fe401280cf0192 0x127417685a8804b)))))))) (q (q (q (q (q (q (w 0x170c1de83630682 0x7f41a6898b173e 0x12f4003800d1166 0x714261405181e6) (w 0x10c4217849907b2 0x6a609188e2829b 0xf240a6833f11de 0x4d412980510886)) (q (w 0x12f408c87cb0296 0x26c012800d01e6 0x9c16688c50236 0x2fe40bf8105016e) (w 0x71604e81f100aa 0x1a41a882fd11c5 0xcfc02b81a3023e 0x110c1e4814d0636))) (q (q (w 0x53605b80f30692 0x5340fe85cb00a1 0x1f2c0a58105038a 0x3cc25e8119000e) (w 0x46c04d8025001a 0x5fc01382cd118a 0x2740f8805517f2 0x12c266842e80a3)) (q (w 0x9407980510216 0x154013809b02fe 0x3fa012c1f1013a 0x51c29a40278b8a) (w 0x17fc300845d04ae 0x8bc1558051809a 0x96c013802501fe 0x8bc02840558b12)))) (q (q (q (w 0x304351840280a3 0x39409b8a6b0e6a 0xafc169831310f2 0xd4c12b82e30376) (w 0x128c21b88f90826 0x5740f584ba8137 0x2762b1857311de 0x1a9c1ea84590749)) (q (w 0x18fc2d18897075e 0x175c04d88c5013a 0xafc24388e3023e 0xb8c3f681d1028e) (w 0x39401487cb04ae 0xc4c43c82f906a6 0x104c22b880d120a 0x15412d8027004a))) (q (q (w 0x8b411785cb043e 0xebc1ea409b81fe 0x18fc2d18897013b 0x334181823c8183) (w 0x166423a839f16da 0x45c060863d0af2 0x124c0e881cf023e 0xbe418b82e30ada)) (q (w 0xbb422d825717da 0x1804028801f0a52 0x8bc118809b0bfe 0x104c02a80ff0b96) (w 0x96c09a8027004a 0x9c0108188804f 0xa400e80248043 0x19643268908804f))))) (q (q (q (q (w 0x2013c0270042 0x192405640518cc6 0x74014405180a2 0x94010805080ab) (w 0x1540108af704b6 0x7e44794051804a 0x2b440880e507b6 0x74014864d10fa)) (q (w 0xd4c21a82e3057e 0x7c117811f0c02 0x13407f8bed0326 0x8412d802500a2) (w 0x2432028c0270b12 0x144643864d19ca 0x15430e8021004e 0x8ac52f4021804a))) (q (q (w 0x4e4012800109e6 0x8aa013c021056a 0xaac001890509e6 0xad4170837b004e) (w 0x9e01280210272 0xd4c2bd8a5d02d5 0x257a028c4f30a32 0x1f2c04dc9210792)) (q (w 0x20342518137019b 0x22cc43c8179004a 0x10dc01081390052 0xdea07fc3f1004a) (w 0x3fc000816700a2 0xabc15a8025004e 0x20b44af40278042 0xc8425180e50cea)))) (q (q (q (w 0x14432c880a80a3 0x14432c88ec80a3 0x158426c40518132 0x15ec5ef88970c32) (w 0x196443b409998d6 0x4e4014817900a2 0x94026843707e2 0x26410985ff09e6)) (q (w 0x94209811f05c2 0x59c1bd81390052 0xc01082b5004e 0x9401385ff09e6) (w 0xaac16c8000804f 0xabc15a802500c6 0x1461a4813118ca 0x18e01285170555))) (q (q (w 0x18c07fc0010555 0xd240988051023e 0x168a028c02518ca 0x1cf426183bf0ac2) (w 0x225c40681371242 0xd4c2bd8c6b0932 0x10dc0bc837b02ce 0xad4012841310f2)) (q (w 0xfc409c8029055e 0x12d2031c05118ca 0xdec2bd8c6b0a76 0x13cc5df80250826) (w 0x41a982b502ce 0x94013805100c6 0x262013c021055e 0x94209837b02ce)))))) (q (q (q (q (w 0xd4c0108139056a 0x230a028c021055e 0x18e09c80290cb2 0x10442058c390a49) (w 0x23e0ae808e8133 0x46601081390311 0xa40318c8910a2 0x8401380510272)) (q (w 0x4e432c8028804f 0x46457b40518042 0x9c01081390052 0x204404d813680c7) (w 0x193443e88c90f9e 0x104c653843d02f2 0x144031801f1912 0x4e40148025004e))) (q (q (w 0x11f409440278042 0x8401382b50e3a 0x14cc30c8b9e80a3 0xcc3c6835d051e) (w 0xb945ff81030d3e 0x1d457b83cf0796 0x23bc47187e91166 0x94209800700a2)) (q (w 0x1c7409c802902f2 0x841bd8a93056a 0x143408f8027045a 0x2312031c027045a) (w 0x334c031409b88c2 0x8b4010837b0136 0xf5a031c119004e 0xfd420f817506be)))) (q (q (q (w 0x22cc4a080991872 0xfc409c80250826 0xad438e846d00b2 0x84031837b1526) (w 0x14408c8027045a 0xd4c2bd80ec8133 0xaac1f08905121a 0xabc15a8139004a)) (q (w 0xdec549805100b2 0x9c116802100c6 0x8604c83490232 0x319428080ff0049) (w 0x9c32a897a804f 0x9402a802118ca 0x2bdc0144027823e 0x53c3ee85950796))) (q (w 0x34c06780250826 0x2032028c01f0042 0x1c7c4908055826e 0x2dc43c8437040a) (w 0xd24028801f0042 0x51804a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,761165517469425716),(2,17614015394803177156301048845757890564),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,119860593524764),(11,16979255381),(12,1135026966690889852),(14,2072663),(15,16711024712),(16,1212468),(17,16980295801),(18,704564),(19,905315891662348340),(20,16912449588),(21,9372085500763611988040),(22,13221855373),(24,626464763342037829934531534982),(28,1035947774888738918),(29,9408875425917187055816),(30,71633319388158909175234596),(31,136347495686231),(32,140204712976573),(33,9297839136966555172918),(34,130868802688602808906743815),(35,104465886683271),(36,77078356133924825579839701),(38,2040039),(39,1148538315999994054),(40,905289503316025396),(42,103372307702591694010228791),(48,27038962371686821130885031877121731659566615248900),(50,51177732271744540592822693277680771078),(53,140204712902839),(61,14362280022),(65,2454421654342791547861161648398358),(66,1207024624592855044),(70,1148538315932745878),(71,2454443940286366640565195148435478),(74,74957828417530803249389599),(75,92362802389045),(78,122609573920968),(79,122060220809414),(80,157907801620961818285468319413683729276948),(81,1032472521535549691716440498212),(83,1148557008099377206),(84,1085494517682479280),(85,8486470664937690030214),(86,139649050722388),(87,255046175978743030759926603796),(88,5071162016309453935514758474547253),(90,7859114700806403817619),(93,138552828133500),(95,3984960646211910934569),(96,631424986791672484518025560240),(99,139650796011693),(100,10000425012),(102,103674539157498650174357577),(103,10000310324),(105,14295408692),(106,767558489734897463723628421127),(107,954845044417790005),(113,2089338279360887753965761592606728),(115,589388667770196186271525506231580714410013),(116,2089306092919866334079714331009046),(117,596759038582150064513020723366),(120,140204712583341),(125,100061934182454),(127,1116954836974886997),(137,1032469801304868081667202785300),(138,6247232240250835160568904196268059),(142,20771540443742914410735699923753574429),(143,1376296),(145,31133566511757490439618580),(147,14362288214),(149,108202661339699891323461673),(150,2454429081983027260147209089753119),(151,2454421654342791547861161648398367),(152,16107044936),(153,1148555360108077246),(159,1135025313731870844),(162,247607956756593339174915981316),(168,92370050777141),(169,94569074032693),(171,8782575543664582236356120462827556),(172,140204511576247),(175,139654150996057),(178,8376890210369236453171560085528607),(179,17114325164),(187,1080990367828877417),(194,12483674284),(195,1080995317645164711),(196,16912425012),(197,250090487439953623464771133460),(199,122060220833975),(200,132503903371439),(202,972894631594893445),(204,71951726661730808367842515239909629993),(211,1044931881580167208),(212,614054531060580712309235941396),(213,16913473660),(214,1148549861811642583),(217,72846562326915467196104877),(218,138551150108725),(219,99135754527523827993616401),(220,9298244511517264707749),(222,8892402627247341117606),(223,999917328870744247),(224,107598678058756988312461357),(227,17047683312),(228,8892375605649576943782),(237,8523538517),(238,4361243003350225510317978775117865),(239,860288146155643045),(240,299612924825390811113144623135),(241,140200551833772),(242,16980091054),(243,36574101688949639504896047),(244,93696104703966975552249871),(246,567608270036801927830922425464164473708550),(247,19608344260406572436133050232445648910),(248,1753174),(249,9408965510005704491183),(255,1117010915222388856),(256,136347495669845),(258,186922815889428),(259,307042983687456032971234312220),(260,116556353429588),(261,255046176163273525740431646761),(262,33853833920188962826453008),(270,981897982156275784),(273,139100905914420),(274,66498890031611783012221060),(275,59489605733910268203474826212166672452),(276,31133566511758590756855830),(278,12282388532),(283,837769598262722613),(284,8560050449806850555957),(288,14647106643980540108804),(289,69288118900979216125342788609833934901),(290,16711131208),(291,487305287043602413890328299680920874065986),(298,93997819861729392307134505),(300,139104865665144),(304,1148518522240204950),(305,20605305834438426059178568243730358278),(309,767558491468895913001538101270),(312,16980295800),(313,77077544396112542662516937),(314,1148550408748499113),(322,117112150016204),(324,8892375591354986004653),(325,12618253041644019048499),(326,9371981927318366920809),(327,1148555359906357420),(328,255046176605932330365764313108),(329,1040449725718405255),(330,140204712902876),(333,126457259802705),(334,9408686252190030200986),(341,136347495833687),(342,65894427121819315724681364),(347,9371927892924904915079),(349,1085487370991116421),(350,1148548759615365286),(353,93997782959226897801060393),(354,36573843362456871457030164),(356,136352864346199),(359,386578382959305066761281567924922548912145),(363,140203907596460),(372,6937198167393267421107041015103510),(373,1040449725517078711),(375,108311694327940),(376,109411205955716),(377,116008275722372),(378,124804368744580),(381,1148550411701772471),(384,1148540514955649170),(385,16913170525),(386,9335178533159902544076),(388,93997782959210404992327709),(389,122060220833990),(390,72846340893926240267346056),(392,4706088545755149238312969694134405),(393,136353804632183),(394,112163609419908),(396,1116958685332824137),(398,131956026753228),(399,102762974726248130400124947),(401,117111478468741),(403,70126220901799928511668391),(404,108202698242201285713911815),(405,93091014604860055328366597),(406,113643491678315167663718441),(407,9408911461309530554439),(414,9408879933364500881543),(416,9224457508831194661018),(417,2150098843603716459575852614696964),(418,1035941177416278150),(419,1139542661952872654),(421,63143218449827566906698596972170543164),(427,309511609325692409056575504413),(434,140202632503486),(435,1148557009375191092),(436,15053020595190753755202),(438,112709740839044),(439,139102986543277),(440,17114259603),(441,113809252466820),(443,981902929958609095),(444,120406322233476),(446,127008023060627),(448,140203907670193),(449,139102986657980),(453,139104395952301),(458,139101979844796),(460,9298140916629932490885),(461,140204712763444),(464,107598382910852910686052425),(465,8322211925),(469,9335034403677772824780),(470,5131749246880417983070683349295145),(473,9150589484786903531640),(475,9408979007059281985743),(476,2454463747326441687233791936340006),(477,4259615216634865371870020713575019373090258988),(478,9408956492909435781240),(480,1035932929870848134),(481,102762974703728482190598164),(482,138555109138552),(486,1117024657037140041),(494,1040450275608510599),(496,136347965653079),(497,9371918885175290282134),(498,9408884439714182652111),(500,2089338271200011277764908911198212),(507,2109620692289528150187708707405829),(508,12544200349672429617172),(509,14832795855),(510,72544072545535535267520708),(512,37480832969660160073408558),(513,389300641935207681905832873525591345864708),(524,12617996333166656798742),(526,262474421489161483201370275844),(530,1148557009375043636),(541,933434598162037659675272847380),(550,93393873465262491872837670),(552,140204712886324),(554,5172611205551537461992838841680006),(555,67),(560,136903426236500),(562,77078319244940828550234284),(565,130870610820823696716103700),(567,596752993362621062023832731781),(568,9408888943310924046503),(573,1085493966785708215),(578,106691540967680800759291942),(587,3088737),(590,8744729581171271843976),(595,116555816558676),(597,140204713058535),(603,116556286443604),(606,1148538315999994006),(607,116558232870965),(608,70126220901794977823129734),(611,13208413748962578186278),(612,1884387),(623,53199082504204645391433781),(624,1116958685332578345),(625,17047478477),(626,93696215663658443332821014),(629,272377942209160294035299385385),(639,80273342496881),(650,140202632208534),(654,140200014569524),(668,5030334715728194114621744093929492),(670,92367097372725),(671,140203706245335),(672,93091014622876103306788905),(673,77078171648469690242531448),(674,20771378191899166632398626289141383188),(675,1148536116775346377),(677,574469468155730462854784016516),(682,1085484069771214932),(690,118209782268051),(692,108203030288100962167349295),(693,1032473428561973812063675949092),(695,93696215663654594907783190),(696,13503584177088541343790),(702,9372031484513433788581),(705,990910679572848773),(706,8120885333),(707,972894631594369157),(710,139654620708951),(711,100616992293014),(713,130869429986006400537894943),(715,1148557009375387855),(719,586820152427797783963521949737),(726,8117526774611486638166),(729,131951194325124),(735,117111881113734),(743,16912425077),(770,69823435981488475943780484),(772,1148550411030290604),(773,1085495618804056136),(774,1085494518957596873),(779,9298194951023394496617),(781,1135033558257049705),(783,900766659550552085),(790,1148520721599004838),(805,2150128559605231334346751075393563),(814,140204713058493),(815,614054531060445587826398273565),(818,1787965337157812228),(819,140204713058480),(820,7969961794035753451574),(821,1823994134176776196),(822,1842008532686258180),(824,886396201694690895436865437737),(825,1032474637598514425730978979908),(827,3514653),(829,3547445),(832,113643491687322916473086008),(833,9924825742699498405954),(836,107598235323379625314820132),(840,124824800887933254664364063),(843,2352987313126665153439487945244684),(845,3547421),(846,3383583),(848,3514655),(849,3547423),(850,231981141728482844655400983932343267865469223761395716),(851,122610379309262),(854,103366958029716727928602697),(859,3481897),(860,3547433),(862,307042983687519092713074475052),(863,1783483730447679532),(865,1819512527466643500),(866,36572293687334791633207316),(867,13872496536165005320245),(869,107598678058758090038738980),(872,118211795378312),(874,3416373),(878,1139540462325563580),(883,3547447),(884,487343502470207877911899766312926108500004),(885,72845750530553640209686664),(887,36573806527533662142373929),(891,13208413752811003355174),(893,1022566885453503851782761398294),(895,113643491687314119574593577),(896,1116958684124471319),(903,3481929),(904,3514697),(908,80273342496868),(909,900800198816596040),(910,12819292332),(917,11437445230550093045801),(923,954843394345042004),(924,1134987379439861884),(925,1143994578694602878),(933,963850593599782998),(936,3514711),(944,3481959),(948,1035908187637710950),(951,933434598162037657476048125972),(954,124825428261900238379884582),(958,31133566520768538924982345),(960,1139531116745236680),(971,1032473428561865710277509947433),(974,3416445),(976,12617900199),(977,3383679),(978,1117012568181407864),(1006,1116993323036344440),(1021,140200014823574),(1022,80273342496798),(1035,13872496534515737878569),(1039,36573991003988746660413476),(1040,140204712763580),(1042,631424382328659081766752018552),(1043,1139548157296091301),(1075,140204511731887),(1087,12818784323),(1088,1139548160786137292),(1094,14228070517),(1099,14967029965),(1101,1116972980930379896),(1103,999919528296767638),(1111,15053101672080754704428),(1147,108203214755541699262930991),(1160,116561655308377),(1162,12618036865563303231567),(1167,3416421),(1168,3383639),(1171,3383607),(1178,93694961032856553415680031),(1179,140204713017564),(1180,287233222348656069942127542292),(1182,108203214782563847118823494),(1184,119305065365576),(1187,13208945173718607781929),(1188,389300641935232441916208542080267184160785),(1189,819701865049923605),(1192,972894627567829125),(1193,3088693),(1196,3416405),(1197,1035883995092918293),(1198,28413151353713250357772308),(1200,126455112474729),(1203,36573474445606290262097940),(1205,140204713017532),(1210,1144040757646008425),(1213,1116974629257904180),(1214,139104060145843),(1215,54981286076437),(1220,132503903371433),(1221,968384434159108228),(1223,1143983580289343509),(1226,126457259958377),(1227,124809201172684),(1231,8560262140434176327816),(1239,140204712779959),(1248,3383655),(1250,8191327264456335212694),(1254,9335169515514951745656),(1257,10478313616807741784076),(1259,14905446626656480772125),(1260,12618117933655130685462),(1261,93091014604860055328464916),(1262,972895730301067411),(1266,140204713033950),(1271,93091568025198314727579684),(1279,124523196739434889154707524),(1280,732891939054749636707565772838),(1283,12544182333624451244061),(1285,127005875339414),(1288,140204578291884),(1291,972895731307823254),(1295,93091014622876103441031209),(1298,1116992771199787031),(1299,972895729294057607),(1300,119311306784854),(1302,136355549012088),(1303,812122821652252239999162458182),(1310,140204713033918),(1313,732891031327367257607480066056),(1322,972895731307806868),(1324,1144024264971591785),(1326,1085498367650930864),(1327,131954818097257),(1329,1148550411634450633),(1330,102763306749625409193877524),(1333,2393611563733162676467502080507924),(1344,70125667485961969869168776),(1348,3481957),(1356,139652943814862),(1360,262463237744553761983627837444),(1362,9408911461310067622054),(1363,99139185693987379016704008),(1365,13208332683068834390054),(1367,792726454156722215),(1373,140204511314031),(1374,108203214782563847118823462),(1377,126451958226985),(1388,1116992766971650089),(1389,7969930299079092404295),(1392,1135007169977704471),(1394,1135017065582338117),(1398,626473226597632962875423891666),(1399,1135017065582633065),(1402,136354877857879),(1403,139654620749944),(1407,138551887888465),(1408,140204712902846),(1410,1130522268155822230),(1414,12544308437712955416644),(1422,9408812373322977894601),(1428,9408965509455546138830),(1430,138553432187084),(1445,108203214755541699464142895),(1448,9408924972660920287408),(1455,1148550411634589886),(1457,9408924972110828986569),(1459,108312969494662),(1465,9408924972660920205478),(1466,9298140916629932490900),(1467,3088743),(1470,1148557009375518910),(1477,7969961829224622252167),(1479,15827729787694709129230),(1487,9150670547930928717944),(1488,7969952822025300115588),(1492,9408857413717297979570),(1503,9408924972659309617328),(1507,108202698242201285109932073),(1510,70125667467949770584162437),(1511,70125667485961969869062276),(1512,70126220951332925597876358),(1514,70125667485965818562945222),(1515,16711753897),(1516,9408979020254428250318),(1517,8191327264457543311495),(1520,1148557009375371469),(1529,9408924972110828871878),(1531,1076488417469587590),(1532,2040023),(1537,130870499888153826834022420),(1538,7261394823392441142168785078640663),(1543,972878136772558983),(1553,972895730301067430),(1555,8855513643798457016494),(1559,569517707998579934010404946054),(1563,2089338279360887753966861708214294),(1568,19608465930102068645621777045601361942),(1577,124523196739434889154707464),(1578,12544240884268099248148),(1582,990910679573217413),(1592,1148555360108077278),(1594,100616455241875),(1598,20106622192376148360051614625915256854),(1599,972895731106570390),(1601,76775017775289307506557078),(1604,2040021),(1605,999917878961954963),(1608,999917878962176135),(1610,2393557084698699248605933741490198),(1611,972895731106242695),(1613,1139528917520589001),(1615,139102986592444),(1617,1085495064887869575),(1623,16913399929),(1630,999919528296767623),(1631,139650191532151),(1633,138555109081201),(1640,2039957),(1645,118210252169394),(1650,17047715961),(1651,118211661512887),(1657,120960574890117),(1659,1071984270166999175),(1660,118209782366374),(1662,118210252169382),(1670,1035941177416278183),(1674,140200014921878),(1677,9408924972109151125670),(1682,100617260728470),(1688,9408979020254427988142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9402885050001 0x25ea02cc027023e 0x7c02c80638412 0x840698025004e) (w 0x18c01240278692 0xd24010801f01a6 0x5c0c4805080b3 0x200bc02500b2)) (q (w 0xc012405189fa 0x13d45eb88e28007 0x9c01280510006 0x34c00b84a7002e) (w 0x18a001c0250042 0x3344012802101a6 0x334401040178042 0x22cc4ca8000804f))) (q (q (w 0x5c00184d5004a 0x140c18c4003804e 0x2032028c003004e 0x1ab425180510002) (w 0x2dc102871f1242 0x5c21b83db0042 0xe0018027004a 0x47a013c5850049)) (q (w 0x41c540405180da 0xce403784f301a6 0x8406480cf1136 0x166001802711de) (w 0x21e2031c3cd1165 0x243417d805580aa 0x1c7c490806303b6 0x16445984390786)))) (q (q (q (w 0x13cc01387ed11de 0x17640018021016e 0x152013c0250746 0x324067889b0a3a) (w 0xf0c38f89210872 0xe8c2ec80b71166 0x8401380010fda 0x41d18af7004a)) (q (w 0x3fa02ac025004e 0x2f3a02cc025004e 0x164098851f020e 0xce4037834901a6) (w 0x324067889b00aa 0x9c00088ef0042 0x334400b8003004a 0xa6c4ae40018042))) (q (q (w 0x236c17e88070946 0x30c2458349009a 0x91402687e70002 0x270455588048007) (w 0xd5c49c871f04be 0xf6c2f080c314ca 0x88412284390006 0x5e24087d10002)) (q (w 0x3943be897f1271 0x42f080170946 0x5e24082450006 0x126406c85150fb1) (w 0x863f2877d0452 0x1ab424c851501f5 0x24e438f80d91242 0x5c01080c314ca))))) (q (q (q (q (w 0xf6c00085e10902 0xe12284390006 0x5e001864d0fe1 0x13e4123854f0741) (w 0x7c356849b11ce 0x1c9454489c108ae 0x13432688f3122a 0x281c38f89210006)) (q (w 0x10dc1ed8001002e 0x2fe403d40038cb2 0xe2fb8003002f 0xc2fb83a3002d) (w 0x8657686268007 0x6ac2fb8bf904e1 0xc2aa88c2804b 0x83403040278bee))) (q (q (w 0x1a415186b902ae 0x82c3b280df00ce 0xc840958c3701c6 0x57427c85f30442) (w 0x13605f8551027a 0x13200bc5f7002d 0x4013811f012e 0x17dc25b88bf004a)) (q (w 0x5c00f846110da 0x196400188bb0006 0x7ba001cc89004a 0x2f8443d40178126) (w 0x21e432d865710ee 0x325c63f800f0ff6 0x19a40798003097a 0x2a6418a8408803f)))) (q (q (q (w 0x285c63f84e31316 0x19a4079801f1922 0x86c0ce401f8da2 0x241c09a813d023e) (w 0x2394224865b058a 0x960008657116a 0x73411b8ba91311 0x86c26f819d0362)) (q (w 0x82c08f82390a62 0x97400084c911c6 0x243400188b311de 0x1b4400082a90c9a) (w 0xc00f83dd0fda 0x24da013c0570636 0x1e0425c800f072e 0x9c48589cd0812))) (q (q (w 0x3cc50b8003076a 0x5da013c0f3085a 0x13627989611946 0x1566728781056d) (w 0x3c1cb89370049 0x13402a84bd0966 0x42c05b83dd003e 0x3244204802701e6)) (q (w 0x1e046414025992e 0x3cc63f8a9880ab 0x17f424b84c280b3 0x195c57f88b50892) (w 0x325c007804d091e 0x11dc23480590966 0x17a41ee8499004a 0x7c013827f0baa)))))) (q (q (q (q (q (w 0x285a00fcc910002 0x1b44079801f1316 0x962008a00803f 0x1b6416082c70d6e) (w 0x276c362861d070a 0x102405b8495015e 0x13dc13f822114aa 0x9e0ae80bf027a)) (q (w 0xde41b0852d023e 0x1da417782f106da 0x13fc2d987fd0c0a 0x4368801f0e32) (w 0xbc4375404d88a6 0x168a02cc5b305de 0x17046384061871e 0x9ea031c4b307ca))) (q (q (w 0x90c3cb406781f2 0xbf40c5878907e6 0x14f42238681075a 0x62a036c11f0a22) (w 0x1ee29e811f088e 0xf9c64d803106ed 0x2e3c3724031866e 0x25e251893501ca)) (q (w 0xe0a04cc21903ad 0xc7204dc4b91532 0x162064c4b10966 0x2f4202cc07908a6) (w 0x30c00940cf8a3e 0x1d2c229871b00f6 0xdb41bc8373003a 0xa7c31440138e32)))) (q (q (q (w 0x31406c83e9160a 0x2fc148856f0a92 0x33c01c815d0586 0x9742f4806d043a) (w 0xbd42d980130cd2 0xdcc178801d0e96 0x1c6409e836d06f2 0x1ff2009c53d023e)) (q (w 0x8740678039004e 0x97405b82c50892 0x1cdc2278669081a 0x13fc2d9813d0026) (w 0xbc400e874b05ea 0xde4177837305e6 0x47c38c851106da 0x9e22784088027))) (q (q (w 0xafc0828aaf0771 0x19ec124829f1312 0x1b1c1628793026a 0x86c38d84490a1e) (w 0x16cc38c801300b2 0x9fc2f485d50e72 0x411080031136 0x113c3348a55016e)) (q (w 0x1ce4177801d0e96 0x166296811e8073 0x4c13a84910715 0x16cc328873b0cba) (w 0xdb439c83790072 0x4c5fc87a48027 0x1ce41bc80390756 0xf82009c37306da))))) (q (q (q (q (w 0x196c15540398ca2 0x1ee1d783b280db 0x287a067c5e909c9 0x12cc13940d384fa) (w 0x38e22c819481bf 0x642076c5e90add 0x9f414840f985aa 0x3fe22983fc81f7)) (q (w 0xfda083c5e90771 0x70c1034119818a 0x4a60b383648237 0x472095c27d0331) (w 0x17d4073411d8bb6 0x1622b800481cf 0x47a09bc215023d 0x52408f4139842e))) (q (q (w 0x526107811e828f 0x47a0a5c21b023d 0x149c08f414d8a42 0x5ae108811e829f) (w 0x47a03cc079023d 0x1c408f407380e6 0x5a60b4811e80e3 0x47a0b6c16d023d)) (q (w 0x5c408f417382e6 0x1de03b811e82e3 0x47a0bac19b023d 0x5bc08f4177832e) (w 0x5e60cf811e82df 0x47a0bfc19d023d 0x68408f4189834a 0x5ee0c1817a823f)))) (q (q (q (w 0x5420bec18302f9 0x60c29941518306 0x4e00980008307 0xd820c8c14b0311) (w 0x69a0c9c07900b2 0x19ec4f74105820a 0xb4c23d41958f26 0x66616982bc832f)) (q (w 0x64a009c6570025 0xc44d419388b2 0x8c2e740138026 0x174c18f419b8bfa) (w 0x17f45bb86f6833b 0x67e2f285cf11ca 0x68603985650025 0x5320d1c16f0025))) (q (q (w 0x170427484f102f6 0x6120d2cc710ae6 0xc4209cc13902d6 0x5f20b5c00708b2) (w 0x9fc00041ab836a 0x716028801e8387 0x4a033c16f00cd 0x10545e341cf8196)) (q (w 0x17c449389c104d2 0x88406986d302ba 0x1bda0edc4fb098a 0x34540aa85c51576) (w 0x2dd20f5c2d30ff6 0x171430c8d1501fa 0xbf408e41f98b86 0x7f603c81a6823b))))))) (q (q (q (q (q (q (w 0x80e19c817309dd 0x285a102c07312a1 0x251c02c4207985e 0x7a104c5a70b46) (w 0x7e1f38007144e 0x71600383e70389 0x4e2107c2550e55 0x4e667c81890466)) (q (w 0x1132108c3b51a19 0xf9c10342138636 0x8560b881a0840f 0x159413b81f702f9) (w 0x62207bc23501ee 0x77e13d827903be 0x8cc13d81690309 0x6420f1c26103c6))) (q (q (w 0x5340c4419182de 0x40c68a41f782e2 0x40c0fc421783f2 0x12622780488437) (w 0x1b7210ec1770af9 0x9e40b781710156 0x156404c897d073a 0x52c171871d0716)) (q (w 0x174106422981ea 0x2e41a18a01031a 0x55c15282a100ca 0x1ae4069813d13b6) (w 0x176110867b0656 0x1639580d50009 0x189c111838f03e5 0x2e630985571042)))) (q (q (q (w 0xcb20abc95301a5 0x6362ea82830876 0x7ce1a280ef0119 0x836061848312cd) (w 0x17f42d885af0141 0x174406184830ede 0x111409e82830a22 0x1f6408d81568143)) (q (w 0x1f9c13c881f065a 0x2df414380b302fa 0x2640b38185053a 0x4c0a88283027a) (w 0x89c35e411b8fca 0x27043888b0d0282 0x1e444ac856b0ce6 0xbf426287890f0e))) (q (q (w 0x1b1c0cb87d882af 0x1f9c3ef85e502ae 0x169c2b984f300b2 0x1f6c08d814b0b46) (w 0xdfc30988670fca 0x25f45f0888d0736 0x18bc1ce838f08ee 0x27a08dc4450aae)) (q (w 0x2fdc0abc2e30c7a 0x52c2d185a700b2 0x8ec002808e8447 0x1dbc43886e70276) (w 0x63419682a50f26 0x237440288db0bca 0x111408d80c30142 0x11dc5f0888d014a))))) (q (q (q (q (w 0x2b0c51e85630506 0x59c5be817d04f2 0x54404c829d0166 0x25f4317839d0736) (w 0x4c30988670aae 0x140ee886c800b 0x2df4059817d04f2 0x54404c8167053a)) (q (w 0x25f41c7839d0446 0x2f842ab839b0c5e 0x219c32e801307de 0x22404c40058c26) (w 0xd64046408982a2 0x1642d380ef097a 0x8642ac81f30112 0x2c0463882d706ce))) (q (q (w 0x197400280110962 0x162cb86130026 0xb5c0a58147034d 0x13cc56180770113) (w 0x33c49387870d8e 0x23e06c8b01057e 0x1d6187807508dd 0x12c421484230016)) (q (w 0xd02047c597011e 0x184c32e897d0602 0x12c400585571602 0x1b9c13382bf1602) (w 0x23c4ca85fd0f26 0x17a42ea80090b2e 0x2606c827f0442 0x2c5f080751221)))) (q (q (q (w 0x10d42cb84b10852 0xb5c10c820880eb 0x244445e88bb0576 0x165c0058be10aae) (w 0x24f445d408f888a 0x13c18d8031117a 0x1b8c3b0808f0076 0x279415f8563019e)) (q (w 0x111421a85e91602 0x36400485f900ea 0x25aa004c01d024e 0x47a03ac5570cba) (w 0x1dc16b808f828e 0x13cc56189950296 0xb5c0a5808e8133 0x2a03bc07700b2))) (q (q (w 0x165c44f808f80ea 0x236c1ec83ac8167 0x57421988bd1156 0x113c2298107068a) (w 0x17a42cb80b3086a 0x2ce58082bf04fe 0x165c1a2808d011d 0x2c15d8bcc81df)) (q (w 0x3bc2298059113e 0xf0404c80b300e6 0x23a04cc5971602 0x165c00480990962) (w 0x195c00e8127000a 0x55a004c6510cb6 0x23e29f83ed068a 0x1f6403b80a110d9)))))) (q (q (q (q (q (w 0xe2c10c808f091a 0x1d400584b105ae 0x21c4433865d0302 0x142cb86130012) (w 0x196c32b801d024e 0xd1404640098ca2 0x12c41f681bf01ea 0x23e32e819680ef)) (q (w 0x12c416b40098012 0x2421280b90016 0x7409380050b2e 0x26328865b0cae) (w 0x19741c080610c5d 0x14fc00580618aae 0x194400280090ae6 0x7409385970cb6))) (q (q (w 0x18400740058cae 0x262cb85730a7e 0xb143c4856b0c3d 0x48c43540618d8e) (w 0x18603088731296 0x184053897f0589 0x26609a817e80c3 0x58433d805100ca)) (q (w 0x17f4083879302aa 0x1f842f4827f09ee 0x21b445e88bf1176 0x3152059c5d5006e) (w 0x262c49e88ab12b6 0x99c06c808d0636 0x1e1c37389591382 0x17a436387930f12)))) (q (q (q (w 0x265205cc27f0442 0x2e621a80b908a6 0x265403080570131 0x3cc0288453011a) (w 0x184c0ac80090166 0x32f421a8219057e 0x123423b8b0106ce 0x18625882d70716)) (q (w 0x236c053815d020d 0x1f62053cac30506 0x13aa059c0a10172 0x2cc43688bd0442) (w 0x12340308283014e 0xd9c1c5843508ee 0x32f42b182bf10fe 0x14fc580815905ae))) (q (q (w 0x184c03a800f0962 0x24003800d0b2e 0x1600e8127000a 0x1e4c3c389c10255) (w 0x58447b81ee8013 0x1afc0f481e71696 0x27040ce82a10cca 0x50437389590226)) (q (w 0x4643c987890f0e 0x88413f86c7058a 0x7606184c50bca 0x15cc531853f001d) (w 0x168c141859e80c3 0xf4c02c88f111ca 0x14fc0078a5d00c2 0x19e169806680eb))))) (q (q (q (q (w 0x67415282ff0289 0x1e244ac811307f2 0x74363827f058a 0x23c430b80290186) (w 0x111401b88fd113a 0x21ec45a87ef0606 0x29e1f880bb00ce 0x5cc29f81c901d5)) (q (w 0x52c0538573029a 0xa2053c3f10176 0x29c059c8e50142 0x7447240a78fde) (w 0x186c01b88fd113a 0x21ec03088f10052 0x52c02c8067177e 0xc0c3f780a70166))) (q (q (w 0x195c1f884450176 0x9043b9401d800a 0xea403a857103e2 0x3b4263856303ce) (w 0xcac0c48155033e 0x1e1c373867b1382 0x88413f86c70f26 0x1645df8071113a)) (q (w 0xde47284f70296 0x18603880590321 0x10d421f81c5024d 0x21ec01b87ee80cf) (w 0x15cc101403780c2 0xdc014406180b2 0x71201bc06111e2 0x54a030c8c7089e)))) (q (q (q (w 0x5bc023817f039a 0x4b443d82d3032e 0x7c401483210946 0x13540a5800700c2) (w 0x203c01b88b50a06 0x194432d88c700ce 0x12c08f40378cae 0x11942d08b7303a2)) (q (w 0x23c42b9814d02e6 0xde32b814b006e 0x12c40f8843f025d 0x12641d7880f132e) (w 0x21ec3208c71057e 0x33dc17d8a5d0b82 0x23941c0857316a2 0x21ec5708082808f))) (q (q (w 0x31f2025c2bf05a6 0x21ec57081550502 0x12d41da833d154a 0x19045af85c10c32) (w 0x15cc0f884a30096 0x147c45a844911ca 0x113c64b4047808e 0xe34013406187ce)) (q (w 0x265c2ad85a3071e 0x17040b38c710966 0x14fc03084f1154a 0x15cc02383e7067e) (w 0x9e463880f0702 0x23f440b80090051 0x112419640298ba2 0x21ec4c58009116a)))))))) (q (q (q (q (q (q (q (w 0x113c079801f085e 0x3447e80010506 0x231c1f385d1000e 0x7ac5bb819a808f) (w 0x443d80430506 0x11c0f8843f0052 0x23c42f2850511ca 0x1c00e8037004e)) (q (w 0x760028657001a 0x19ec0f5828b0a81 0x1e1c4e089210f26 0x23942ea8283065a) (w 0x59443d8197053e 0xcb43c384d50946 0x203c2ea843f0506 0x31c424c804a804f))) (q (q (w 0x239400c86190c82 0xe042b980a914c6 0x23f407387ee8053 0x9da01bc0010506) (w 0x66432084710436 0xdc43d82d305f6 0x146c37f88e50f26 0x23c42b98029116a)) (q (w 0x179c4638001004e 0x195c00281f1087e 0x298c29f8018804f 0x3d40f540298ae6) (w 0x1e1c00489c110f6 0x23c40008283065a 0x151c47285cf0052 0xde46388fd116a)))) (q (q (q (w 0x81c37380d904d5 0x2ac227879310f6 0xd2400082830dfe 0x3452021c8f10bca) (w 0x15cc16986410b8a 0x174472404781ea 0x436387930fde 0xa042f488fd113a)) (q (w 0x146c021804710f6 0x9201bc8c7006e 0x1d9416082c70d72 0xc6c1bf8bc7041e) (w 0x131425e842f0032 0x1fba012c0bf02ba 0x9406c80ed0612 0x203c2a383e702ba))) (q (q (w 0x65c0d58cfc804b 0x23c4012887b05a6 0x22d42a388e50052 0x11242fc85fb0002) (w 0x231c0138037086a 0x7400286570cb6 0x19042b9817c804b 0x3d468a85c510ce)) (q (w 0x98a013c2d319fa 0x134c3cb81c101aa 0x1b9c48f813d0316 0x1e4c3c488e515ca) (w 0x22d41bf851b0dfe 0x17042598b630032 0x174c44e864116be 0x14fc11085e90506))))) (q (q (q (q (w 0xde1f880bb0ae6 0x19b42698389115d 0x2f40ad891f0146 0x62c0838789018a) (w 0x2bbc45a813d102e 0x5ec0de88e515ca 0xafc0b382d50376 0x22742b9880f006e)) (q (w 0x21ec00082830ba6 0xde1f880bb004e 0x23c4196800911c9 0xa0c013887b006e) (w 0x174c22288fd0002 0x196c01283f10176 0x2600e80050cae 0x302012c1b501f1))) (q (q (w 0x168402c81750da2 0x52c171863b0c7a 0x113c09f842c806f 0x24436a80648087) (w 0x24d404b86e10126 0xfac01b804303e2 0x4d40e881470026 0x1fbc40788fd113a)) (q (w 0x9fc3e68167057e 0x52c17182d310f6 0x69418d89d8806f 0x784372861b0ea2) (w 0x10fc57084a3126a 0x11e43d827f101e 0x2240bf814d0781 0x49c1f3804300e6)))) (q (q (q (w 0x195c0a58025008e 0x168a021c2d3057e 0x11e2ad81d70726 0x12e27981fd15dd) (w 0x69c2d280790139 0x784103812680c3 0x5fc22481090202 0x53402c83c1116a)) (q (w 0x18f4023804b00c2 0x59c43d80370086 0x7417182bf05a6 0x240a5880f0002) (w 0x81a01bc0050cae 0xc84093844f027e 0x1b1c3c8871106aa 0x4c57f837110f6))) (q (q (w 0x1124478805b00e6 0x27fa021c657116a 0x128c19082f70eea 0x2bfc0f880d1006a) (w 0x6041b880ab0026 0x1124021817f02aa 0x53402c88f1116a 0x52c012880f09e6)) (q (w 0x186c02140358cae 0x69c2d080790ae6 0x195c0ea81d3006a 0x2d400940478296) (w 0x69c08280730202 0x104408181e28097 0x21c0bf80d10302 0x10c045802d073a)))))) (q (q (q (q (q (w 0x13cc0a68059006a 0x61414c82970096 0xb60a58025008e 0x21ec13f81950d8d) (w 0x5dc45a862d0892 0x4d42ea84f300b2 0x3f43538410806b 0x78c5b385790206)) (q (w 0xbec0558609051e 0x6040c4404786e2 0x61401a80470086 0x2844099861b053e) (w 0x7340b3814b004a 0x740048001005a 0x10e32b8005006e 0x160c1868b2d0111))) (q (q (w 0x10c22c807902a6 0xb40e68185006a 0x9400e8037053e 0x1432b80010012) (w 0x1e2430d85fc805b 0x21ec2f2827f0226 0x4cc14f8cdb11e2 0x61450882e3052e)) (q (w 0x111401285d502ce 0xd60a587ef0186 0x62400c80770301 0x1e45df80290512) (w 0xb12014c14b00b2 0xf0443d817f026a 0x1264106403785a6 0x60407a8ae508aa)))) (q (q (q (w 0xb8c0e6817f15fe 0x1fbc0618445006e 0x52c01280290c2e 0x256462a88e4806f) (w 0xdc443d86c70f12 0x185c01b80730026 0x22d43f780c3088a 0x692014c0250052)) (q (w 0x14fc0d980190966 0x15cc0a682fb14ba 0x2ec18180350052 0x4012802d118e) (w 0x1400e80090296 0x31c17140058cae 0x4d40fe40098572 0x9fc08386c514b2))) (q (q (w 0x5e403981528033 0x6600c81550312 0x1e240de8a590bf9 0x794089857702da) (w 0x6415f82e3053e 0x17540af898f0906 0x9fc65f814d0fe2 0x52c004800110fa)) (q (w 0x1cc0828ba08033 0x69c1f3844f00f2 0x5340a580ad1192 0x7dc0288214803b) (w 0x660a5801d0032 0x4c4ee82111915 0x14403981090342 0x163c10e8228803b))))) (q (q (q (q (w 0xa607a816903ca 0x171438e82dd104d 0xa413c8cfd02fe 0xac07a8349003a) (w 0x3154473401d8296 0x22dc363878912b2 0xb12014c15f051a 0x1e40d3813512ea)) (q (w 0x263c241802900b2 0x1fc40a5800102be 0x1e4071804c8053 0x364076402d87ce) (w 0x5fc0098155040a 0x295201ac44f0da2 0x1f3c06583c9154e 0xd402d80730026))) (q (q (w 0x1e4c3c886e70e22 0xb414688b70d8e 0x2b4464844f038a 0x6400e887d0052) (w 0x66000815f0296 0x144440b805d0f25 0x22843f888e70506 0x443e8cbf1202)) (q (w 0x4f434483ac803b 0x8c00e80188053 0x196c002815f19ca 0x284473401d8ca2) (w 0x113c02a818e805b 0xd2401688c907ce 0x7401580f50fe2 0x8c32d80010032)))) (q (q (q (w 0x160028ce50ca2 0x227c61381090311 0xa406c8137011a 0x554373891f019e) (w 0x1b1c08387930f12 0xafc43b85e904fe 0x2c0403581290b02 0x40d684b10a7e)) (q (w 0x661a48a5f11c2 0x7d4091813502f1 0x1bbc24180c303f6 0x23b429887eb147a) (w 0x20840f2804105aa 0x238417e8019063a 0x422483490bee 0x242465780230262))) (q (q (w 0x6632d80050ca2 0x641b583750609 0x2424657861307e2 0x6632d8651000a) (w 0x78c1a384230041 0x184c4d7806b01e2 0xa0c228401d87ce 0x21dc4d7801d068e)) (q (w 0xac405840298386 0x220449b862b072e 0xeda015c61308a2 0xf9c0158347089e) (w 0x4f401e89368057 0x8b44d7801d068e 0x23b426485cd0056 0xf9c47080290092))))))) (q (q (q (q (q (q (w 0x8c30980191186 0x4c44848caf0892 0x16328865b000a 0x2c00780110025) (w 0x6c34180848017 0x3e09081250222 0x4602880730025 0x660e581d1034d)) (q (w 0x6e0ef81470345 0xdc407a81e3034e 0x267c18e401d80f2 0x1e4229804f01be) (w 0x2a011c335029e 0x29742b9853f00c6 0x2e0a58573029a 0xdac19883b117a9))) (q (q (w 0xa65ec89e50306 0xb4c0138ce71715 0x324018842a8057 0xb622583e71936) (w 0xc602c80790619 0x5c409c85650021 0x3d46924035829a 0xa545f083bc806f)) (q (w 0x32c1ee8012807b 0x61c320404387ce 0x11e13b827b0b8a 0x16b462e81c5039d) (w 0x104c46283e71452 0x12e23b82010093 0x2b6411080af11c5 0x4c477801f10f2)))) (q (q (q (w 0x2dc065804305ee 0x28a42d68c5d0812 0x11dc20988c507ce 0x1fb2025c04b0402) (w 0xc025404d890e 0x165c4e6803c8097 0x194c1db890c807b 0x1241f38a29068e)) (q (w 0x1464828413118a 0x124202ac0951019 0x27c1f68c9f1042 0x126458081670572) (w 0xc6c516890d0986 0x2564387873f145e 0x110c4718c550e4a 0x12c02883f10186))) (q (q (w 0x241445983c70fda 0xab462e804280a3 0x841db83468087 0x184c20983e71452) (w 0x16e0c588e28043 0x30c221809504fa 0x24344068021118a 0x22cc3f68051145a)) (q (w 0xec1cc81fe8043 0x104c51483e7040e 0x24140108cc28077 0x1b4407180128043) (w 0x114c46283e7038a 0xae464f401380f2 0x2ca40b383fb163a 0x262028c6131602))))) (q (q (q (q (w 0x28f4126814903f6 0x18bc0b3829f03ca 0x12741ae838f06de 0x114c0ff8429061e) (w 0xef400985e100f2 0x3d4169804680bb 0x5fc0178152808f 0x34c40d7814903f6)) (q (w 0x2a24374402f947a 0x13d436986d91382 0x30144a44061898a 0x1d643a786a31382) (w 0x5c4eb40638be6 0x252412f80e10cd6 0xc1c26d87650d46 0x133c36585910b16))) (q (q (w 0x184126824b00c6 0x131427a80c30bc2 0x29456d85f30442 0xe3c09a814701ae) (w 0x6ec1b7839502fe 0x59c1e082dd05be 0x1f2c25f802f057e 0x1fb444c88f90216)) (q (w 0x23bc1f88079120a 0x5e43c837f11c6 0x43c03f83291541 0x48409282cf021a) (w 0x19dc3178569053e 0x1b6c3e5838f1382 0xc3c24e835d0da6 0x7fc214805d002a)))) (q (q (q (w 0x11c43c8221002e 0x14424c83bd0966 0x23bc47184f5098a 0x30c329890d0046) (w 0x1e4406801307e2 0x1fb444c88f90096 0x5e0108453120a 0x8e462802d038d)) (q (w 0x21e4016c0fb11c5 0x243401484b3008e 0x114c48288ef0ca6 0x5c01180c307e2) (w 0x276a00bc7ed0042 0x150a011c22104fa 0xe5407f8391071e 0x37c020804f0f4a))) (q (q (w 0x5c19a8a2d121a 0x330c01084530c3a 0x5042014017920a 0x1b9448f86a10d96) (w 0x5543e5826d0dc2 0xbdc01980d902fe 0x295400a8587040a 0x16fc2ef84f91742)) (q (w 0x273447184a50596 0x52c0e28049101a 0x5c3f6889911f2 0xf9c2f982211166) (w 0x5620988c51452 0x8640682cb0cbd 0x23bc43c87ed002a 0x16d41dd4015878a)))))) (q (q (q (q (q (w 0x444087838700fe 0x48409283f9140e 0x1cf434d89590f46 0xf2426187490e7e) (w 0xa625284430186 0x1fb4061823f0351 0x36c17f86a4805f 0x92c1fc8c5502c6)) (q (w 0x19ec4ac826504ce 0xbc3a4873f0dce 0xa426182a50542 0x129416587cb0792) (w 0x226447c804b101a 0x30c2f085f30442 0x22cc00a84430fda 0xea00ac8ef10f2))) (q (q (w 0xf42098a29038a 0xa600a890d002e 0xc6c13580d9142d 0x2b64471820b0612) (w 0xf448582a90052 0x5c3f684131452 0x21e447785f31166 0x199a014c015121a)) (q (w 0x17c022402f8296 0x24c0b080e1064a 0xda4325800f0cda 0x4841138111021a) (w 0x1a6c4e0870f0a9e 0x1ca438f87250a8a 0xbf427c81430282 0x238c09184c518aa)))) (q (q (q (w 0x2034017890b0552 0x17cc44c88f90096 0x30c00b887911de 0x30c01684430fda) (w 0x544868029118a 0x21e445987ed11de 0x169403d830a801f 0x1244e685750676)) (q (w 0x560a6814b118a 0x5406184430a71 0x20343e584a50792 0x2c48687ed0096) (w 0x2c48683c5002e 0x2734021400b802e 0x562098a2907ce 0x1b8436a81150f2d))) (q (q (w 0xbdc1658c9504ce 0x36452a8499101a 0xcec63f85bf0616 0x138447185ef002a) (w 0xf43c083dd121a 0x104c46283e71452 0x88445980170fda 0x30c221805a802b)) (q (w 0x5645987ed002a 0x290c03f807d0685 0x43408787cb00d2 0x226447c89d30242) (w 0x1b6c33b86d90d6e 0x2dd2014c2a901a6 0x14fc4068029016e 0x238c326890d0ae6))))) (q (q (q (q (w 0x12c20983e71452 0xa648580170fda 0xa4462811d11c5 0x2c56c80151216) (w 0x22cc3f68879001e 0x28a400f80aa8017 0x154462400f8826 0x974459800f002b)) (q (w 0xa64e6838a801f 0xa4485802715ed 0xf9c514801f18fe 0x282c00b80350826) (w 0x97400a80f5001e 0x602005c8b30016 0x19ac25f86c303b2 0x38406d810f0216))) (q (q (w 0x19dc4a4812101b2 0x1fc040807d0d3a 0x93434b86d30db6 0x1c1e0400f8442) (w 0x3c14f82e302a6 0xfc406185e10f96 0x193448580130012 0x226402588790596)) (q (w 0x69c09a818911f2 0x1fb400b80590296 0x1e4406890d094a 0x163a004c00b08a6) (w 0x2407a81690afa 0x1640a58189034e 0x260058079002e 0x60400388250a95)))) (q (q (q (w 0x2400e8667004a 0x1640a580790312 0x1e0058453002e 0x243443c80210fd9) (w 0x226a004c00711de 0x114c00f832301ee 0x84c126400f81ea 0xdc673821f085e)) (q (w 0x4e07a81af05a2 0xe2c5ed83fb1531 0x554009858f02fa 0x26a009c0f508a6) (w 0x33f44e2833105ba 0x5607a84531846 0x9bc0be84bf181d 0x4c14f847b0f42))) (q (q (w 0x4f427d84c5002a 0x17ac229801711c6 0x1fb406188ef121a 0x2400788c50bc2) (w 0x24341e2800b000e 0xb043ae86708013 0x154439580d503da 0xc2427d82a90a9e)) (q (w 0x238c406890b017e 0x5c3f683f1007a 0x17cc110800b0692 0x2314061802c801f) (w 0xac43c8ad9001e 0x5c3f680070012 0x1e477800b08a6 0x69c0c481730981))))))))) (q (q (q (q (q (q (w 0x2628f814b00f2 0xa4c1f380e31135 0x7241f1400f86fa 0x994133815501b2) (w 0x238c01186d3124e 0xb2c00788c50186 0x21e456c82210bde 0x203428f84530fda)) (q (w 0x1c0048335121a 0x1832004c0170016 0x3d417583e30b8e 0x1c004833508a6) (w 0xc9a004c0170016 0x346c02785c7173e 0x147c19a800917e6 0x2c2298017000e))) (q (q (w 0x20420e40078006 0x1c12c890a8013 0x235403689048017 0x163446a400f800e) (w 0xe446a4013800e 0x6e40d34015800e 0x52c0a680178ae6 0x23bc06682e8803b)) (q (w 0x235416488b3003a 0x5342b9834a803b 0xba420d88ef0b6a 0x1cfc39e879d1242) (w 0x1f2c18983c90986 0x4c00e801106e2 0x52c2ed861d090e 0x203425182c91166)))) (q (q (q (w 0x763f6800711aa 0x11d200bc14b002d 0x45c0858193080e 0x604006805300ae) (w 0x168417182d30c7a 0x54c0d88019039a 0xa1430c801702d6 0x1c22c80310f4a)) (q (w 0x2efc03c81a70312 0x3601280590296 0x30c394846b14d5 0x23141ed8437140e) (w 0x4c3f68487001a 0x69c09a880d0946 0x52c00e807900b2 0x187400388d5001e))) (q (q (w 0xcba006c00b0bb6 0x24d420c8155057e 0x1b4c49389210df6 0x23bc2b988e30a82) (w 0x1c46a822101d2 0x6dc3e540179166 0x141c17487310e1e 0x235416488b30642)) (q (w 0x9f400b4019800e 0x4cc2388216802f 0xb4c17d8199118a 0x15cc00b8879012a) (w 0xe4486801911de 0x22cc30e880d0946 0x5e00388d50592 0xc84283877518a5))))) (q (q (q (q (w 0x1c01f88d48033 0x1b4c06988e2803b 0x9f400388d502ca 0x2dc6018764803f) (w 0x87c0aa8225157a 0x226c68a87fb00de 0x15e43538cf30fba 0x13ec32086430ac6)) (q (w 0x250447181f9027a 0x2bd44778349118a 0xdc4169800711aa 0x1fb42438c410043) (w 0xe448685db0c3a 0x21e400388d515ea 0x7440688ef003e 0x164c3a4401f802e))) (q (q (w 0x121c09984c3057e 0x2b641df87ed0c32 0x2d445df87a510f2 0x182c1c08a6305f6) (w 0xe4486880d003e 0xd2400388d5003a 0x9f40ed401d802e 0x7c0108878803f)) (q (w 0x238c00388d511de 0x1b4c15f8690803f 0x2b640ea80d305c6 0xbec23285a110f2) (w 0x7c30585730702 0x10dc471880d0026 0x3c00b8349003a 0x2c30e85db001a)))) (q (q (q (w 0x2352006c00711aa 0x121200bc00700da 0xf240d384c309e6 0x5543e581cd090e) (w 0x78c23d87ed0022 0x243416983710ff6 0x128c06c88ef002a 0x1c46a80e510f2)) (q (w 0x31d400840158296 0x52c00a81f702e2 0x20340728879001e 0x235445982c90016) (w 0x4600680d9000e 0x2bdc1b8801b03c5 0x69c40680e510f2 0x5c482814b00b2))) (q (q (w 0x235400880790016 0x4600680d9000e 0x56003870111a9 0x23bc03483c90031) (w 0x190c09987cb0932 0x1fec16985c502aa 0x5443c80131a2a 0x235445982c9001e)) (q (w 0x4400680d9000e 0x12ac0478a24802b 0x2200bc8d51216 0x93409284170276) (w 0x1c7c33d869b1242 0x10dc50380c30e52 0x1fb4010845f07b6 0x15e44778af50f4a)))))) (q (q (w 0x190409987cb112e 0xb4c10f85c50c86 0x37407288791a2a 0x176c026880d0946) (w 0x4c00780170c3a 0x3406c8011002a 0x1e00388d511f2 0x1c00582a90fd9)) (w 0x80050006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h48 h64 h76 h80 h81 h92 h96 h114 h122 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3970 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1171 85),Z2143,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z262,Z4080,Z262,Z262⟩,Z1403,(R u48 Z2341 48),Z3351⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4160,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1728,Z2654,Z3641⟩,⟨(R Z988 u81 81),(R u37 Z1906 37),Z2850,Z3840⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4001 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1239 57),Z2196,Z3183⟩,⟨⟨Z372,Z4101,Z372,Z372⟩,Z1506,(R u48 Z2388 48),Z3465⟩,⟨(R Z694 u16 16),Z1773,Z2680,Z3708⟩,⟨Z1038,Z1958,(R Z2907 u128 128),Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1302,Z2231,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z477,Z4119,Z477,Z477⟩,Z1565,(R u64 (R u48 Z2447 48) 64),Z3522⟩,⟨Z901,Z1812,(R u101 (R u85 Z2736 85) 101),Z3760⟩,⟨(R u21 Z1081 21),(R u48 Z2016 48),(R u121 Z2939 121),(R Z3907 u72 72)⟩⟩,⟨⟨⟨Z151,Z4047,Z151,Z151⟩,Z1358,(R u37 Z2278 37),Z3318⟩,⟨⟨Z529,(R Z4144 u114 114),Z529,Z529⟩,(R u96 (R u80 Z1646 80) 96),Z2619,Z3574⟩,⟨Z954,Z1868,(R Z2804 u114 114),Z3789⟩,⟨(R u21 Z1133 21),(R u57 Z2076 57),(R u57 Z2956 57),(R Z3950 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3975 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1194,(R Z2164 u122 122),(R u57 Z3112 57)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4084,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,(R u21 Z1449 21),Z2346,Z3412⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4164,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,Z1734,Z2658,Z3652⟩,⟨Z1011,(R u37 Z1913 37),Z2859,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4011,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1251 57),Z2214,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u1 Z417 1),(R Z4106 u114 114),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1519,Z2395,Z3495⟩,⟨(R Z748 u16 16),Z1784,Z2690,Z3715⟩,⟨(R u21 Z1046 21),(R u37 Z1970 37),(R u57 Z2916 57),Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1311,(R u48 Z2240 48),(R u64 Z3265 64)⟩,⟨⟨(R u76 Z488 76),Z4123,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1571,(R (R Z2537 u81 81) u114 114),Z3534⟩,⟨Z921,Z1818,Z2753,Z3764⟩,⟨(R u85 Z1103 85),(R u48 Z2029 48),(R u121 Z2943 121),(R Z3914 u72 72)⟩⟩,⟨⟨⟨Z160,Z4052,Z160,Z160⟩,Z1365,(R u101 Z2304 101),Z3323⟩,⟨⟨(R Z533 u12 12),Z4148,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2641 u123 123),Z3582⟩,⟨Z967,(R u37 (R Z1888 u5 5) 37),Z2813,Z3811⟩,⟨(R u21 Z1143 21),(R u121 Z2096 121),(R u57 Z3003 57),(R Z3955 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3980 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1215,(R Z2169 u122 122),Z3129⟩,⟨⟨Z305,Z4090,Z305,Z305⟩,(R u21 Z1467 21),(R (R Z2377 u78 78) u112 112),Z3441⟩,⟨Z622,Z1753,Z2662,Z3658⟩,⟨Z1015,(R u101 Z1934 101),(R u64 Z2874 64),Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4018,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1271 121),(R Z2221 u123 123),Z3211⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1530 96),Z2420,Z3505⟩,⟨(R u21 (R u1 Z847 1) 21),Z1796,(R Z2694 u114 114),Z3721⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),(R u57 Z2922 57),Z3888⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4037,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1319,Z2257,(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨(R u76 Z500 76),Z4128,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u96 Z1584 96),Z2565,Z3560⟩,⟨(R (R Z933 u81 81) u114 114),Z1840,Z2771,Z3776⟩,⟨(R u85 Z1109 85),Z2043,(R u57 Z2948 57),(R (R Z3940 u78 78) u79 79)⟩⟩,⟨⟨⟨Z177,(R Z4057 u114 114),Z177,Z177⟩,Z1381,(R u101 Z2313 101),Z3329⟩,⟨⟨(R u76 Z546 76),Z4152,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2646 u123 123),Z3601⟩,⟨Z971,(R u101 Z1892 101),Z2830,Z3820⟩,⟨(R u85 Z1156 85),Z2117,(R u57 Z3013 57),(R Z3960 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1223 96),Z2192,(R u121 Z3143 121)⟩,⟨⟨Z345,Z4097,Z345,Z345⟩,(R u85 Z1481 85),Z2382,Z3456⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R Z1763 u114 114),Z2666,Z3668⟩,⟨Z1028,(R u101 Z1938 101),Z2891,Z3871⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4023,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1288,Z2225,Z3251⟩,⟨⟨Z465,Z4114,Z465,Z465⟩,(R u96 Z1541 96),(R (R Z2432 u79 79) u112 112),Z3515⟩,⟨Z896,Z1801,(R u37 (R u21 Z2710 21) 37),Z3735⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1997 101),(R u57 Z2926 57),(R Z3901 u72 72)⟩⟩,⟨⟨⟨Z139,(R Z4042 u114 114),Z139,Z139⟩,(R (R Z1338 u92 92) u122 122),(R u76 Z2264 76),(R u64 (R u48 Z3278 48) 64)⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,Z1597,Z2610,Z3568⟩,⟨Z943,Z1849,Z2794,Z3783⟩,⟨Z1129,Z2064,(R u57 Z2952 57),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4062,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1391 u92 92) u123 123),(R u48 Z2330 48),Z3338⟩,⟨⟨Z558,Z4156,Z558,Z558⟩,Z1723,Z2650,Z3620⟩,⟨Z982,(R u101 Z1898 101),Z2840,Z3829⟩,⟨(R u85 Z1167 85),Z2139,(R u64 Z3069 64),(R Z3965 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3971 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1180,Z2154,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z264,Z4081,Z264,Z264⟩,Z1409,(R u48 Z2342 48),Z3372⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4161,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,Z1729,Z2655,Z3644⟩,⟨Z989,(R u37 Z1910 37),Z2852,Z3841⟩⟩,⟨⟨⟨Z61,Z4003,Z61,Z61⟩,(R u57 Z1242 57),Z2203,Z3193⟩,⟨⟨(R Z378 u16 16),Z4102,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1507,(R u48 Z2389 48),Z3467⟩,⟨(R Z695 u16 16),Z1774,Z2681,Z3710⟩,⟨(R Z1039 u92 92),(R u37 Z1959 37),(R Z2909 u128 128),Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1305,(R u48 Z2234 48),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z478,Z4120,Z478,Z478⟩,Z1566,(R u48 (R Z2457 u16 16) 48),Z3524⟩,⟨Z903,Z1813,(R u101 (R u85 Z2742 85) 101),Z3761⟩,⟨(R u21 Z1085 21),(R u48 Z2022 48),(R u121 Z2940 121),(R Z3908 u72 72)⟩⟩,⟨⟨⟨Z153,Z4048,Z153,Z153⟩,Z1362,(R u37 Z2284 37),Z3319⟩,⟨⟨Z530,(R Z4145 u114 114),Z530,Z530⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2626,Z3577⟩,⟨Z956,Z1869,Z2806,Z3791⟩,⟨(R u21 Z1140 21),(R u57 Z2080 57),(R u57 Z3000 57),(R Z3951 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3977 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1201,(R Z2166 u122 122),(R u57 Z3117 57)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z4087 u114 114),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,(R u21 Z1456 21),Z2348,Z3422⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4165,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1735,Z2659,Z3653⟩,⟨Z1012,(R u37 Z1915 37),(R u64 Z2861 64),Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4013,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1256,(R Z2217 u123 123),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4107,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1524 u32 32),Z2399,Z3498⟩,⟨(R Z749 u16 16),Z1785,Z2691,Z3716⟩,⟨(R u21 Z1057 21),(R u37 Z1971 37),(R u57 Z2917 57),Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4033,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1312,Z2251,(R u64 Z3266 64)⟩,⟨⟨(R u76 Z489 76),(R Z4125 u114 114),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1572,Z2557,Z3539⟩,⟨Z923,Z1819,Z2764,Z3773⟩,⟨(R u85 Z1106 85),Z2030,(R u121 Z2944 121),(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4053,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1366,(R u101 Z2307 101),Z3325⟩,⟨⟨(R Z534 u12 12),Z4149,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2642 u123 123),Z3585⟩,⟨Z968,(R u101 Z1889 101),Z2823,Z3813⟩,⟨(R u21 Z1144 21),(R u121 Z2100 121),(R u57 Z3010 57),(R Z3957 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3981,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u96 Z1217 96),Z2170,(R u121 Z3132 121)⟩,⟨⟨Z308,Z4092,Z308,Z308⟩,Z1470,(R (R Z2378 u78 78) u112 112),Z3445⟩,⟨(R Z640 u5 5),Z1756,Z2663,Z3661⟩,⟨Z1016,(R u101 Z1935 101),Z2882,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4020,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1274 121),(R Z2222 u123 123),(R u64 Z3213 64)⟩,⟨⟨(R u65 Z443 65),Z4111,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1533,Z2425,Z3508⟩,⟨(R u21 (R u1 Z849 1) 21),Z1797,(R Z2695 u114 114),Z3722⟩,⟨(R u85 Z1064 85),(R u101 Z1988 101),(R u57 Z2923 57),(R (R Z3896 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1322,(R u76 Z2258 76),(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨(R u76 Z501 76),Z4129,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u96 Z1586 96),Z2567,Z3563⟩,⟨(R (R Z934 u81 81) u114 114),Z1842,Z2777,Z3778⟩,⟨(R u85 Z1110 85),Z2049,(R u57 Z2949 57),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4058,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1384,(R u101 Z2316 101),Z3331⟩,⟨⟨(R u76 Z547 76),Z4153,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u101 (R u65 Z1703 65) 101),Z2647,Z3602⟩,⟨Z972,(R u101 Z1894 101),Z2837,Z3821⟩,⟨(R u85 Z1157 85),Z2124,(R u57 Z3014 57),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3993,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z1226 96),Z2193,(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),Z4098,(R (R (R Z348 u69 69) u72 72) u79 79),(R (R (R Z348 u69 69) u72 72) u79 79)⟩,(R u85 Z1484 85),(R u48 Z2383 48),Z3458⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1765,Z2667,Z3670⟩,⟨Z1031,(R u101 Z1939 101),Z2892,Z3872⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1293,Z2226,Z3253⟩,⟨⟨Z466,(R Z4116 u114 114),Z466,Z466⟩,Z1544,(R (R Z2433 u79 79) u112 112),Z3517⟩,⟨Z897,Z1808,(R u37 (R u21 Z2716 21) 37),Z3756⟩,⟨Z1076,(R u101 Z1998 101),(R u57 Z2927 57),(R Z3902 u72 72)⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R (R Z1340 u92 92) u122 122),(R u76 Z2265 76),(R u64 (R u48 Z3281 48) 64)⟩,⟨⟨Z524,(R Z4141 u114 114),Z524,Z524⟩,(R Z1605 u79 79),Z2615,Z3569⟩,⟨Z944,Z1865,Z2795,Z3784⟩,⟨(R u21 Z1130 21),(R u57 Z2067 57),(R u57 Z2953 57),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4063,(R Z190 u72 72),(R Z190 u72 72)⟩,(R (R Z1392 u92 92) u123 123),(R u48 Z2333 48),Z3339⟩,⟨⟨(R Z564 u79 79),Z4157,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1724,Z2651,Z3632⟩,⟨(R Z983 u81 81),(R u101 Z1901 101),Z2841,Z3830⟩,⟨(R u85 Z1168 85),Z2140,(R u64 Z3071 64),(R Z3967 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3973 u79 79) u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,Z2158,Z3105⟩,⟨⟨(R Z270 u5 5),Z4082,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1415 u12 12) u32 32),(R u48 Z2344 48),Z3390⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4162,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1731,Z2656,Z3645⟩,⟨Z990,(R u37 Z1911 37),Z2855,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1245 57),Z2207,Z3204⟩,⟨⟨Z406,Z4103,Z406,Z406⟩,Z1517,(R u48 Z2392 48),Z3488⟩,⟨(R Z697 u16 16),Z1775,Z2682,Z3712⟩,⟨(R Z1040 u92 92),(R u37 Z1961 37),(R Z2910 u128 128),Z3881⟩⟩,⟨⟨⟨Z113,Z4030,Z113,Z113⟩,Z1309,(R u48 Z2235 48),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z479,Z4121,Z479,Z479⟩,Z1569,(R u57 Z2490 57),Z3525⟩,⟨Z906,Z1814,(R u101 (R u85 Z2745 85) 101),Z3762⟩,⟨(R u21 Z1086 21),(R u48 Z2026 48),(R u121 Z2941 121),(R Z3911 u72 72)⟩⟩,⟨⟨⟨Z154,Z4049,Z154,Z154⟩,Z1363,(R u37 Z2290 37),Z3321⟩,⟨⟨Z531,(R Z4146 u114 114),Z531,Z531⟩,Z1659,Z2627,Z3578⟩,⟨Z957,Z1870,Z2811,Z3792⟩,⟨(R u21 Z1141 21),(R u57 Z2083 57),(R u57 Z3001 57),(R (R Z3953 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3978 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1206 u32 32),(R Z2167 u122 122),(R u57 Z3118 57)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4088 u114 114),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u21 Z1462 21),Z2361,Z3424⟩,⟨⟨Z619,Z4166,Z619,Z619⟩,Z1749,Z2660,Z3654⟩,⟨Z1013,(R u101 Z1932 101),Z2863,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4015,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1265 121),(R Z2219 u123 123),(R Z3209 u122 122)⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1526 u32 32),Z2400,Z3500⟩,⟨(R u21 (R u1 Z836 1) 21),Z1787,Z2692,Z3718⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u57 Z2918 57),Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4034,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1313,Z2252,(R u64 (R u48 Z3267 48) 64)⟩,⟨⟨Z495,Z4126,Z495,Z495⟩,(R u96 Z1580 96),Z2562,Z3545⟩,⟨Z926,Z1822,Z2765,Z3774⟩,⟨(R u85 Z1107 85),(R u48 Z2031 48),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4054,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1367,(R u101 Z2310 101),Z3327⟩,⟨⟨(R u76 Z541 76),Z4150,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2644 u123 123),Z3589⟩,⟨Z969,(R u101 Z1890 101),Z2824,Z3817⟩,⟨(R u21 Z1145 21),(R u121 Z2102 121),(R u57 Z3011 57),(R Z3958 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3983,Z35,Z35⟩,(R u96 Z1219 96),Z2179,(R u121 Z3137 121)⟩,⟨⟨Z309,Z4095,Z309,Z309⟩,(R u85 Z1475 85),(R (R Z2379 u78 78) u112 112),Z3452⟩,⟨(R Z643 u5 5),(R Z1761 u114 114),Z2664,Z3663⟩,⟨Z1018,(R u101 Z1936 101),Z2886,Z3866⟩⟩,⟨⟨⟨Z87,Z4021,Z87,Z87⟩,(R u121 Z1277 121),Z2223,(R u64 Z3220 64)⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,(R u96 Z1537 96),(R (R Z2430 u79 79) u112 112),Z3509⟩,⟨Z883,Z1799,(R Z2696 u114 114),Z3724⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u57 Z2924 57),(R (R Z3897 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1336 u92 92) u122 122),(R u76 Z2259 76),(R u64 Z3275 64)⟩,⟨⟨Z505,Z4130,Z505,Z505⟩,(R u96 Z1588 96),Z2594,Z3564⟩,⟨Z936,Z1843,Z2778,Z3780⟩,⟨(R u85 Z1111 85),(R (R Z2059 u72 72) u112 112),(R u57 Z2950 57),(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4059,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1389 u92 92) u123 123),Z2325,Z3335⟩,⟨⟨(R u76 Z548 76),Z4154,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u101 (R u65 Z1704 65) 101),Z2648,Z3604⟩,⟨Z979,(R u101 Z1895 101),Z2838,Z3823⟩,⟨(R u85 Z1159 85),Z2135,(R u57 Z3015 57),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3995,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1231 u72 72),Z2194,Z3158⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4099,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,Z1496,(R u48 Z2386 48),Z3460⟩,⟨Z677,Z1770,Z2678,Z3696⟩,⟨(R Z1036 u92 92),(R u101 Z1940 101),Z2895,Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4026 u114 114),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1296,(R u48 Z2228 48),Z3257⟩,⟨⟨Z469,Z4117,Z469,Z469⟩,(R Z1551 u78 78),(R u48 Z2437 48),Z3519⟩,⟨Z898,Z1810,(R u37 (R u21 Z2719 21) 37),Z3758⟩,⟨(R u21 Z1078 21),(R u101 Z1999 101),(R u57 Z2928 57),(R Z3905 u72 72)⟩⟩,⟨⟨⟨Z147,Z4044,Z147,Z147⟩,Z1341,(R u76 Z2269 76),(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨Z525,(R Z4142 u114 114),Z525,Z525⟩,(R u96 (R u80 Z1635 80) 96),Z2616,Z3570⟩,⟨Z945,Z1866,Z2799,Z3786⟩,⟨(R u21 Z1131 21),(R u57 Z2070 57),(R u57 Z2954 57),(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z258,Z4064,Z258,Z258⟩,Z1396,Z2335,Z3341⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4158,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1726,Z2652,Z3635⟩,⟨(R Z985 u81 81),(R u101 (R Z1904 u69 69) 101),Z2842,Z3833⟩,⟨(R u85 Z1169 85),Z2141,Z3076,(R Z3968 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1188,Z2161,(R u57 Z3111 57)⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4083,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,Z1447,(R u48 Z2345 48),Z3399⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4163,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,Z1732,Z2657,Z3651⟩,⟨Z992,(R u37 Z1912 37),Z2858,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4009,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1248 57),Z2209,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1518,Z2394,Z3491⟩,⟨(R Z747 u16 16),Z1782,Z2683,Z3713⟩,⟨(R Z1041 u92 92),(R u37 Z1969 37),(R Z2911 u128 128),Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1310,Z2237,(R Z3263 u123 123)⟩,⟨⟨(R Z480 u12 12),Z4122,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1570,Z2511,Z3528⟩,⟨Z920,Z1817,(R u101 (R u85 Z2746 85) 101),Z3763⟩,⟨Z1102,(R u48 Z2028 48),(R u121 Z2942 121),(R Z3913 u72 72)⟩⟩,⟨⟨⟨Z157,Z4051,Z157,Z157⟩,Z1364,Z2299,Z3322⟩,⟨⟨Z532,(R Z4147 u114 114),Z532,Z532⟩,(R u37 (R u1 Z1666 1) 37),Z2639,Z3579⟩,⟨Z962,(R u37 Z1879 37),Z2812,Z3810⟩,⟨(R u21 Z1142 21),(R u121 Z2093 121),(R u57 Z3002 57),(R Z3954 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3979 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1213 96),(R Z2168 u122 122),(R u57 Z3124 57)⟩,⟨⟨Z300,Z4089,Z300,Z300⟩,(R u21 Z1464 21),Z2372,Z3427⟩,⟨⟨Z621,Z4167,Z621,Z621⟩,Z1751,Z2661,Z3656⟩,⟨Z1014,(R u101 Z1933 101),(R u64 Z2868 64),Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4017,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1268 121),(R Z2220 u123 123),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1527 96),Z2401,Z3501⟩,⟨(R u21 (R u1 Z842 1) 21),Z1788,Z2693,Z3719⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R u57 Z2921 57),Z3887⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1314,(R u76 Z2253 76),(R u64 Z3269 64)⟩,⟨⟨(R u76 Z499 76),Z4127,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u96 Z1583 96),Z2563,Z3559⟩,⟨(R (R Z932 u81 81) u114 114),Z1839,Z2770,Z3775⟩,⟨(R u85 Z1108 85),Z2034,(R u57 Z2947 57),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4055,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1378,(R u101 Z2311 101),Z3328⟩,⟨⟨(R u76 Z542 76),Z4151,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),Z3598⟩,⟨Z970,(R u101 Z1891 101),Z2829,Z3818⟩,⟨Z1154,(R u121 Z2106 121),(R u57 Z3012 57),(R Z3959 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3985,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1221,Z2191,(R u121 Z3138 121)⟩,⟨⟨(R Z323 u5 5),Z4096,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1478 85),(R (R Z2381 u78 78) u112 112),Z3454⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R Z1762 u114 114),Z2665,Z3665⟩,⟨Z1019,(R u101 Z1937 101),Z2889,Z3868⟩⟩,⟨⟨⟨Z88,Z4022,Z88,Z88⟩,(R Z1282 u81 81),(R u48 Z2224 48),Z3237⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,(R u96 Z1539 96),(R (R Z2431 u79 79) u112 112),Z3512⟩,⟨Z894,Z1800,(R Z2697 u114 114),Z3733⟩,⟨(R u85 Z1068 85),(R u101 Z1996 101),(R u57 Z2925 57),(R Z3900 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1337 u92 92) u122 122),Z2263,(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨(R Z510 u78 78),Z4131,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1592,Z2604,Z3566⟩,⟨Z941,Z1844,Z2793,Z3782⟩,⟨Z1128,(R (R Z2061 u72 72) u112 112),(R u57 Z2951 57),(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z183,Z4061,Z183,Z183⟩,(R (R Z1390 u92 92) u123 123),Z2329,Z3337⟩,⟨⟨Z554,Z4155,Z554,Z554⟩,Z1712,Z2649,Z3613⟩,⟨Z980,(R u101 Z1896 101),Z2839,Z3825⟩,⟨(R u85 Z1166 85),Z2138,Z3052,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1235,Z2195,Z3166⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),Z4100,(R (R (R Z350 u69 69) u72 72) u79 79),(R (R (R Z350 u69 69) u72 72) u79 79)⟩,Z1500,(R u48 Z2387 48),Z3463⟩,⟨Z678,Z1771,Z2679,Z3707⟩,⟨(R Z1037 u92 92),Z1957,(R Z2906 u128 128),Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1299,(R u48 Z2229 48),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z476,Z4118,Z476,Z476⟩,Z1553,(R u64 (R u48 Z2441 48) 64),Z3521⟩,⟨Z899,Z1811,(R u37 (R u21 Z2720 21) 37),Z3759⟩,⟨(R u21 Z1080 21),Z2011,(R u57 Z2929 57),(R Z3906 u72 72)⟩⟩,⟨⟨⟨Z148,Z4046,Z148,Z148⟩,Z1349,Z2276,Z3317⟩,⟨⟨Z528,(R Z4143 u114 114),Z528,Z528⟩,(R u96 (R u80 Z1640 80) 96),Z2618,Z3572⟩,⟨Z946,Z1867,(R Z2802 u114 114),Z3787⟩,⟨(R u21 Z1132 21),(R u57 Z2074 57),(R u57 Z2955 57),(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z261,Z4079,Z261,Z261⟩,Z1398,(R u48 Z2340 48),Z3349⟩,⟨⟨(R u76 Z595 76),Z4159,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1727,Z2653,Z3639⟩,⟨(R Z986 u81 81),Z1905,Z2849,Z3835⟩,⟨(R u85 Z1170 85),Z2142,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z3969 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
