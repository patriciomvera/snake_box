import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2613815 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3244399) (lf 141838207991812) (lf 141838207991812)) (lf 123705863954585) (lf 106115691421873) (lf 66528037642343)) (node (node (lf 918828892453707908) (lf 123155772080156) (lf 918828892453707908) (lf 918828892453707908)) (lf 792726454291169416) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 7822230220957683957892) (lf 2064508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030849681) (lf 136903762026649) (lf 141304359002353)) (node (lf 837756402579759250) (lf 35738221912093) (lf 123710025162911) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 29140078370853) (lf 14295867589) (lf 68727060930605)) (node (node (lf 6493974569610265067656) (lf 136350046027806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094009381) (lf 132506252353741) (lf 1024053)) (node (node (lf 100615582834835) (lf 131956428636256) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 53332555817045) (lf 141303956250817)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 53332690051153) (lf 3522871))) (node (node (node (lf 11208417415) (lf 1179664) (lf 11208417415) (lf 11208417415)) (lf 30239321546759) (lf 647245) (lf 69826572574767)) (node (node (lf 7748434236364146507923) (lf 1474612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 119311307415701) (lf 1144052860663316666)) (node (lf 7896026205551422750854) (lf 1396149973036613654) (lf 139103053766813) (lf 3350935)) (node (lf 8191075032088930599054) (lf 69823350956063) (lf 8302034753247350751392) (lf 3293511))) (node (node (node (lf 92918464454789) (lf 116558433779736) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298439) (lf 13758931085) (lf 1144045712428351662)) (node (node (lf 99516071190675) (lf 139650191573046) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 122610110881991) (lf 210015244632158)) (node (lf 720660063086346376) (lf 12685107355) (lf 69825498701915) (lf 3424537)) (node (lf 18143888220177) (lf 140200551866551) (lf 61029942616103) (lf 3539287)))) (node (node (node (node (lf 9798992004) (lf 3375473) (lf 9798992004) (lf 9798992004)) (lf 88521223381137) (lf 106115557105825) (lf 16175145191)) (node (node (lf 96217938927759) (lf 138548935098396) (lf 96217938927759) (lf 96217938927759)) (lf 1044931881915957384) (lf 16040714383) (lf 9445818463007429755056)) (node (node (lf 47830433718291) (lf 126458065109076) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 1117012018962530456) (lf 141304358969569)) (node (lf 981886983952621714) (lf 95509714816837451367415836) (lf 140202699612375) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 1630279) (lf 16175177901)) (node (node (lf 7674638256168252850312) (lf 100066832859176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686309) (lf 1080978823360118928) (lf 141303956185305)) (node (node (lf 118208171548823) (lf 136354877866086) (lf 118208171548823) (lf 118208171548823)) (lf 33538661720085) (lf 68725987057749) (lf 9482770506747171700928)) (node (lf 1302559) (lf 139100905906333) (lf 1585320401457250336) (lf 3277119))) (node (node (node (lf 1122313) (lf 126453501706256) (lf 1122313) (lf 1122313)) (lf 56628540137479) (lf 1794255) (lf 132507192058063)) (node (node (lf 46730922074131) (lf 131953475846196) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 972894631594852500) (lf 139105067180253)) (node (lf 18143619768329) (lf 1396149973036613654) (lf 139103322218701) (lf 3522821)) (node (lf 8191210140077751713934) (lf 69823216672799) (lf 9445746396616225063072) (lf 3244363))) (node (node (node (lf 756688309476966532) (lf 131951596797976) (lf 756688309476966532) (lf 756688309476966532)) (lf 1035927981531652230) (lf 8707854109071898083468) (lf 62129454063665)) (node (node (lf 117110136283283) (lf 123158187999296) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605713) (lf 999917878962176150) (lf 1720444884026638398)) (node (lf 972865490711117960) (lf 16845889723) (lf 53332690001951) (lf 3522845)) (node (lf 53328528777233) (lf 140200551833759) (lf 1612345848116068390) (lf 3375457)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 123705863938193) (lf 869299194305052832) (lf 132506789404841)) (node (node (lf 113810124955783) (lf 100066161770526) (lf 113810124955783) (lf 113810124955783)) (lf 1433773) (lf 62128917192781) (lf 1859795)) (node (node (lf 30238247673863) (lf 139652204838996) (lf 30238247673863) (lf 30238247673863)) (lf 132504104607913) (lf 14967087323) (lf 141304358772929)) (node (lf 85837127663781805736280084) (lf 103916399665309) (lf 122609976598687) (lf 3391797))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (lf 11342749829) (lf 1468229558850871302) (lf 16980484269)) (node (node (lf 1234000593027235859) (lf 117659019165736) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11611185293) (lf 14698602707) (lf 16712007896)) (node (node (lf 100615985488019) (lf 138554572243056) (lf 100615985488019) (lf 100615985488019)) (lf 99517816152213) (lf 68725987057693) (lf 3162371)) (node (lf 88521357582479) (lf 35738356244535) (lf 123710025179297) (lf 3408193))) (node (node (node (lf 22541666164741) (lf 139647641436176) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196615) (lf 7315529805) (lf 132507191861423)) (node (node (lf 29139004497941) (lf 1490998) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 52232641372183) (lf 141304224522429)) (node (lf 1261025489527685128) (lf 104465887019174) (lf 121510330736797) (lf 3211529)) (node (lf 35736342749213) (lf 140200686117051) (lf 15637979301) (lf 3178833))) (node (node (node (lf 86321394720901) (lf 86871887822876) (lf 86321394720901) (lf 86321394720901)) (lf 57727112241161) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 117108257235077) (lf 138551351017536) (lf 117108257235077) (lf 117108257235077)) (lf 62125695639569) (lf 123709622509781) (lf 140204578824415)) (node (lf 50029859676187) (lf 1548349) (lf 69825364451415) (lf 3227943)) (node (lf 53330676293657) (lf 9371810785588751483038) (lf 127008828350631) (lf 3514795)))) (node (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (lf 123708011454609) (lf 1153027620231053472) (lf 16712016041)) (node (node (lf 927837191354310790) (lf 117658348077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 1417261) (lf 12396716465226540220432) (lf 1024121)) (node (node (lf 47832446984211) (lf 136353804124246) (lf 47832446984211) (lf 47832446984211)) (lf 8855234388183685070992) (lf 14698569883) (lf 141304224686305)) (node (lf 103914654638235) (lf 106115557138589) (lf 8265145767599913156766) (lf 3359031))) (node (node (node (lf 13355786375) (lf 92368640737296) (lf 13355786375) (lf 13355786375)) (lf 12148056197) (lf 127008023044231) (lf 69826572574823)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 15906218125) (lf 1531274456545656852) (lf 16980598971)) (node (node (lf 118208171532423) (lf 139654889193596) (lf 118208171532423) (lf 118208171532423)) (lf 99517749035156) (lf 139103322218715) (lf 3252619)) (node (lf 105014032031895) (lf 35738356211743) (lf 141302345474257) (lf 3522881))) (node (node (node (lf 84122371432583) (lf 98966247473176) (lf 84122371432583) (lf 84122371432583)) (lf 127004935774343) (lf 15906513101) (lf 140203773255855)) (node (node (lf 46732801155093) (lf 126456051843126) (lf 46732801155093) (lf 46732801155093)) (lf 12819226767) (lf 1540282755446259734) (lf 1153060609606779068)) (node (lf 119307280507029) (lf 855784546461073558) (lf 9298167940976811278492) (lf 3178773)) (node (lf 53328528793625) (lf 106115691307167) (lf 127558517031076) (lf 3359063))) (node (node (node (lf 95118293049477) (lf 105563585773596) (lf 95118293049477) (lf 95118293049477)) (lf 10920940892388331929608) (lf 14966989007) (lf 141303419363565)) (node (node (lf 117110136348821) (lf 1835104) (lf 117110136348821) (lf 117110136348821)) (lf 97318524493969) (lf 123709622509721) (lf 1153061709118423230)) (node (lf 120409073885339) (lf 33539064504349) (lf 140202833862875) (lf 3424553)) (node (lf 106113677910173) (lf 1441187619047702560) (lf 1044962122311188646) (lf 3457383))))) (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 106113677910161) (lf 106115691421857) (lf 62129454243881)) (node (node (lf 87420906365063) (lf 126454307012636) (lf 87420906365063) (lf 87420906365063)) (lf 1044931881915957412) (lf 13893165199) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 2080894) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 136904298930329) (lf 141304359002337)) (node (lf 981871590655615122) (lf 68723839311917) (lf 140202833862863) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (lf 29139809902597) (lf 13758931077) (lf 1639378441399271468)) (node (node (lf 7674566190327676371080) (lf 138549069316126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315234853) (lf 123709085556881) (lf 696373)) (node (node (lf 118207768879251) (lf 136354475212896) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 68725987057755) (lf 141303956119745)) (node (lf 8117414157133615939732) (lf 103915996946589) (lf 1585320401457348688) (lf 3277117))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (lf 56628540153895) (lf 181425459019852) (lf 13503521126143398363182)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 121510330671253) (lf 2072701)) (node (lf 1253401) (lf 170428463505446) (lf 123709890928845) (lf 3449251)) (node (lf 8191210140627843104918) (lf 69823216705591) (lf 9445746397716005191840) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 819750800968704134) (lf 15906611405) (lf 1974385)) (node (node (lf 117108257235091) (lf 1572928) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 122610110881943) (lf 210015244632126)) (node (lf 972865490711134356) (lf 16845873339) (lf 53332690034719) (lf 3473689)) (node (lf 35736342732825) (lf 140200551866527) (lf 61029808136231) (lf 3440987)))) (node (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 141300197728433) (lf 16712016103)) (node (node (lf 113810124972175) (lf 139648446742556) (lf 113810124972175) (lf 113810124972175)) (lf 1044931881915941000) (lf 8781650092566125265038) (lf 2056419)) (node (node (lf 17044108140551) (lf 131955623329876) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607917) (lf 1117015867454570648) (lf 141304358969537)) (node (lf 1286173) (lf 106115557187765) (lf 122610245099679) (lf 3326251))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (lf 11611218085) (lf 56630687948871) (lf 139104396091597)) (node (node (lf 7674638256168252833928) (lf 105564391079976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685025453) (lf 14430150867) (lf 140754200363224)) (node (node (lf 100615582834823) (lf 138553901154406) (lf 100615582834823) (lf 100615582834823)) (lf 4094074901) (lf 53332555767837) (lf 9482770506746634698944)) (node (lf 52229017165847) (lf 7084401006900703232156) (lf 1585320401323032608) (lf 3326271))) (node (node (node (lf 22541129293831) (lf 131951059927056) (lf 22541129293831) (lf 22541129293831)) (lf 10847144907794660253702) (lf 14631420108) (lf 132507192058031)) (node (node (lf 29139004465171) (lf 136351522422836) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 990909030104334484) (lf 139105067180221)) (node (lf 18143619751945) (lf 1396149973036613654) (lf 123709890863261) (lf 3547567)) (node (lf 1318945) (lf 96114251522628260181950494) (lf 1892579) (lf 3260747))) (node (node (node (lf 24740957921293) (lf 136349643374616) (lf 24740957921293) (lf 24740957921293)) (lf 1384489) (lf 1695823) (lf 13577312605488510992464)) (node (node (lf 99516339658901) (lf 126456722931776) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 972895731106496662) (lf 141304358887647)) (node (lf 1269787) (lf 12550824091) (lf 69825498701903) (lf 3490079)) (node (lf 53330676293661) (lf 140200551768223) (lf 13208364209916567142438) (lf 3440993)))) (node (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (lf 123708011454621) (lf 1153027620231151792) (lf 136904835915945)) (node (node (lf 113811198828687) (lf 105563719991326) (lf 113811198828687) (lf 113811198828687)) (lf 1532077) (lf 53331750395921) (lf 1859763)) (node (node (lf 47830433718279) (lf 123159664394326) (lf 47830433718279) (lf 47830433718279)) (lf 132503030800529) (lf 16846135515) (lf 141304224751857)) (node (lf 85837127663781805736280076) (lf 139100906021045) (lf 140202699579551) (lf 3473717))) (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (lf 99517413499013) (lf 127008023109831) (lf 15906480301)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 14430134419) (lf 140754200363224)) (node (node (lf 118208171532435) (lf 139654083887216) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 68725718556701) (lf 3187075)) (node (lf 105014166282383) (lf 35738356244511) (lf 141302345490593) (lf 3440961))) (node (node (node (lf 22541666230281) (lf 85772107743256) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 7315628109) (lf 140203773452495)) (node (node (lf 46731190542357) (lf 116560447045686) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 188022797295686) (lf 139104127525053)) (node (lf 1261025489527668744) (lf 104465887019158) (lf 139103053717661) (lf 3326217)) (node (lf 53328528793629) (lf 106115691372719) (lf 15906414757) (lf 3211601))) (node (node (node (lf 95117487743109) (lf 92369446043676) (lf 95117487743109) (lf 95117487743109)) (lf 10920688686960707141640) (lf 6375989319) (lf 13577312605488242360368)) (node (node (lf 117110136316053) (lf 139650862661696) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446929) (lf 136903762043093) (lf 140204578824383)) (node (lf 87421711769747) (lf 35738222026805) (lf 52232909938719) (lf 3309863)) (node (lf 53330676293649) (lf 9371806279240076607646) (lf 131407143297191) (lf 3539297)))) (node (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (lf 8264866511433774596240) (lf 1153027620096835744) (lf 136905372803241)) (node (node (lf 1187857) (lf 123155906297886) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 132506252353743) (lf 991317)) (node (node (lf 47832447049751) (lf 138552827412566) (lf 47832447049751) (lf 47832447049751)) (lf 12282405043) (lf 16846119067) (lf 141304224686273)) (node (lf 103914654638229) (lf 139101174472885) (lf 9371954918371161129118) (lf 3424567))) (node (node (node (lf 10134610055) (lf 98965710602256) (lf 10134610055) (lf 10134610055)) (lf 810742502202318980) (lf 117661570228358) (lf 62129856897103)) (node (node (lf 14161207443) (lf 139649252048936) (lf 14161207443) (lf 14161207443)) (lf 8707709976289488437388) (lf 117112149942421) (lf 17114816731)) (node (lf 118209782210711) (lf 846776247694688404) (lf 123709890977949) (lf 3260675)) (node (lf 105014031999119) (lf 69823350956087) (lf 141302345441489) (lf 3547567))) (node (node (node (lf 92918464454791) (lf 100065759117336) (lf 92918464454791) (lf 92918464454791)) (lf 100617059360903) (lf 14027432077) (lf 1144046262788341966)) (node (node (lf 83417800140907063963435012) (lf 131953610063926) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040583343) (lf 1540282755446259734) (lf 1139548160517701820)) (node (lf 88520954929289) (lf 4228358203) (lf 9298154428528259072156) (lf 3277077)) (node (lf 35736342749201) (lf 140200686117039) (lf 129757540286628) (lf 3424599))) (node (node (node (lf 112710479093893) (lf 1277980) (lf 112710479093893) (lf 112710479093893)) (lf 10920940892388331913224) (lf 16040730831) (lf 132507057856721)) (node (node (lf 117110136283269) (lf 1884262) (lf 117110136283269) (lf 117110136283269)) (lf 132503030849705) (lf 136903762043033) (lf 1153061708313116862)) (node (lf 102815008776339) (lf 35738221977645) (lf 123710025195679) (lf 3457321)) (node (lf 123705863954589) (lf 11806208975238779502624) (lf 1071984270166769830) (lf 3178861))))) (node (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 123705863954577) (lf 141300197744829) (lf 66527500754985)) (node (node (lf 96216999387271) (lf 131951865233436) (lf 96216999387271) (lf 96216999387271)) (lf 8560081976655523119240) (lf 16040845519) (lf 9445818464107209818288)) (node (node (lf 17044108140563) (lf 117661971955796) (lf 17044108140563) (lf 17044108140563)) (lf 97318390276241) (lf 1117015867454570708) (lf 141304359002305)) (node (lf 981886983952629915) (lf 68723839311901) (lf 123710025097375) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (lf 1315075283132653572) (lf 14295801989) (lf 16980517101)) (node (node (lf 7674638247921714299016) (lf 139648580960286) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009357) (lf 132506252353681) (lf 2039929)) (node (node (lf 87421443301511) (lf 138553498501216) (lf 87421443301511) (lf 87421443301511)) (lf 12550824083) (lf 53332555816989) (lf 141303419248833)) (node (lf 8117414157133615939724) (lf 139100905971885) (lf 1585320401457348640) (lf 3326269))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (lf 30239724199943) (lf 1695949) (lf 13503584176538181550126)) (node (node (lf 15944596496403) (lf 117659824472116) (lf 15944596496403) (lf 15944596496403)) (lf 4228243495) (lf 990910679573217476) (lf 1711436585126035516)) (node (lf 18143619768341) (lf 170428463505430) (lf 139103322218709) (lf 3482023)) (node (lf 8191210140627843104910) (lf 69823216705567) (lf 9445746397716005126304) (lf 3162443))) (node (node (node (lf 92919001391241) (lf 123155503644696) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487942) (lf 14832738445) (lf 62129856946257)) (node (node (lf 99516339626131) (lf 116561118134336) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446959) (lf 119311441649815) (lf 210015244501054)) (node (lf 972861642219094152) (lf 12819325107) (lf 53332690001999) (lf 3490073)) (node (lf 53328528777241) (lf 105015642808479) (lf 1612349146718330950) (lf 3277149)))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (lf 123705863938201) (lf 141300197728417) (lf 15638257833)) (node (node (lf 113811198713999) (lf 92369580261406) (lf 113811198713999) (lf 113811198713999)) (lf 385069) (lf 1712209) (lf 2056403)) (node (node (lf 30238650343447) (lf 136353669906516) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833297) (lf 1794139) (lf 141304358904033)) (node (lf 51131384569877) (lf 106115557187741) (lf 140202699612319) (lf 3178801))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (lf 99517145063557) (lf 56630687883271) (lf 139104396091565)) (node (node (lf 1204243) (lf 1376296) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 14698586323) (lf 17181909224)) (node (node (lf 118207768879239) (lf 139653412798566) (lf 118207768879239) (lf 118207768879239)) (lf 1387141674136010772) (lf 68725987057741) (lf 9482770504547611443392)) (node (lf 86441664369572614550798358) (lf 9298023808194401632412) (lf 123710025179345) (lf 3350935))) (node (node (node (lf 22541666164743) (lf 136349106503696) (lf 22541666164743) (lf 22541666164743)) (lf 10847144912193109417990) (lf 1679437) (lf 140203907735759)) (node (node (lf 46731190509587) (lf 139650057355316) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 990910679573102740) (lf 141304224653533)) (node (lf 1261025489527685140) (lf 100617327796375) (lf 139103322218653) (lf 3383707)) (node (lf 18144022470681) (lf 106115691405495) (lf 15906709701) (lf 3293515))) (node (node (node (lf 42333143965709) (lf 138548666662936) (lf 42333143965709) (lf 42333143965709)) (lf 26940786663433) (lf 5436465223) (lf 13577312605488510992432)) (node (node (lf 117108525703317) (lf 131954281152576) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 999917878962077846) (lf 141304358887615)) (node (lf 17044376608787) (lf 16845856923) (lf 53332689936415) (lf 3227941)) (node (lf 35736342700049) (lf 7084410014100092207262) (lf 131407277777095) (lf 3473761)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3424633) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677861009) (lf 1153027620231151776) (lf 16712081641)) (node (node (lf 927828394321764486) (lf 1294366) (lf 927828394321764486) (lf 927828394321764486)) (lf 1532079) (lf 62128917192721) (lf 1728691)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607889) (lf 14832853147) (lf 141304224751841)) (node (lf 85837127663781805736230924) (lf 139100906021021) (lf 140202699514015) (lf 3506485))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (lf 12148121765) (lf 118211393151111) (lf 1135039063399170220)) (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 12684992653) (lf 981902380739747986) (lf 17114833147)) (node (node (lf 118209782145171) (lf 138555109113976) (lf 118209782145171) (lf 118209782145171)) (lf 103366241173668) (lf 105181121517887267174711324) (lf 3195139)) (node (lf 122608365609119) (lf 69823350956091) (lf 141302345474265) (lf 3473729))) (node (node (node (lf 9739988966106397196292) (lf 86871619387416) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 100616656707719) (lf 14027432133) (lf 140203773452463)) (node (node (lf 29138736029701) (lf 117659958689846) (lf 29138736029701) (lf 29138736029701)) (lf 11745419407) (lf 188022797295638) (lf 1153060609606910172)) (node (lf 88520954929301) (lf 100617260679318) (lf 139103053652125) (lf 3178765)) (node (lf 18144022437905) (lf 106115691372703) (lf 129757943185604) (lf 3244369))) (node (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331929636) (lf 7449731143) (lf 13577312604388730732592)) (node (node (lf 99516339626117) (lf 1736788) (lf 99516339626117) (lf 99516339626117)) (lf 91882494582086001678942224) (lf 119311441764505) (lf 1153061709118554334)) (node (lf 102815008792731) (lf 35738222026781) (lf 69825364418591) (lf 3375401)) (node (lf 88521357631641) (lf 1581121) (lf 1071984270166999238) (lf 3359079)))) (node (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (lf 8265006124671490523280) (lf 1613893) (lf 1941613)) (node (node (lf 44532435656713) (lf 126454441230366) (lf 44532435656713) (lf 44532435656713)) (lf 4094042157) (lf 123709085573265) (lf 991285)) (node (node (lf 47832446984199) (lf 139652339056726) (lf 47832446984199) (lf 47832446984199)) (lf 12550840499) (lf 9224371956933029675162) (lf 141304224555201)) (node (lf 121508719763613) (lf 106115557073053) (lf 9371950412022486253726) (lf 3473719))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 126457663250566) (lf 62129856897071)) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 121510599237829) (lf 17114816699)) (node (lf 118209782145159) (lf 103366241058964) (lf 139103053766869) (lf 3293443)) (node (lf 122608365592727) (lf 35738356146207) (lf 141302345441441) (lf 3195205))) (node (node (node (lf 92919001325703) (lf 105563317338136) (lf 92919001325703) (lf 92919001325703)) (lf 127005875364007) (lf 14832738501) (lf 1080995317645164718)) (node (node (lf 83418980840616371454885892) (lf 136351656640566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452239) (lf 119311441748167) (lf 1153060608667254972)) (node (lf 119307280507017) (lf 4228341787) (lf 1826911) (lf 3375385)) (node (lf 53328528793617) (lf 140200686117023) (lf 129757942939812) (lf 3473751))) (node (node (node (lf 112711552835717) (lf 116558702215196) (lf 112711552835717) (lf 112711552835717)) (lf 128104447402121) (lf 14027448463) (lf 141303419347121)) (node (node (lf 6641530511650192507012) (lf 1966192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783057) (lf 136904298930389) (lf 1148555359906676926)) (node (lf 120409073901723) (lf 35738221977629) (lf 123710025162959) (lf 3506473)) (node (lf 88521357598865) (lf 1441187619047604256) (lf 1071983720075411622) (lf 3309933))))) (node (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 123708011454623) (lf 141300197744801) (lf 66528037642281)) (node (node (lf 113809185431687) (lf 136349911810076) (lf 113809185431687) (lf 113809185431687)) (lf 1044928033423917192) (lf 14966972559) (lf 9445818464106941382832)) (node (node (lf 30238247673875) (lf 123159530176596) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833321) (lf 1008925627905638552) (lf 141304358969585)) (node (lf 981886983818403986) (lf 33538661785629) (lf 140202833862815) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (lf 1315079681447600132) (lf 116561924366468) (lf 16175177933)) (node (node (lf 7674638256168252850316) (lf 98967321215016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315365933) (lf 1080987069898670284) (lf 25233924200)) (node (node (lf 100615985504407) (lf 139653010145376) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 53332555767885) (lf 9482770506747171700960)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 12986944728738600452128) (lf 3211583))) (node (node (node (lf 7305658333200028598407) (lf 123154966773776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540203047) (lf 1794253) (lf 140203907735783)) (node (node (lf 29138736029715) (lf 126455917625396) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 990910679573217428) (lf 141304224768237)) (node (lf 13745439023113) (lf 170427993604118) (lf 123709890928797) (lf 3514795)) (node (lf 8191210140627843072142) (lf 69823216672815) (lf 9445746397715736690848) (lf 3195211))) (node (node (node (lf 756683911430455428) (lf 126454038577176) (lf 756683911430455428) (lf 756683911430455428)) (lf 1035927981128999046) (lf 15906480269) (lf 62129856716849)) (node (node (lf 117108525670547) (lf 117660629778496) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 999917878962176198) (lf 1720444884026638398)) (node (lf 972865490711134344) (lf 12819325083) (lf 69825498701911) (lf 3522841)) (node (lf 35736342732817) (lf 140200551833775) (lf 1612349146718330918) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (lf 106113677893777) (lf 141300197630113) (lf 136905372803303)) (node (node (lf 96217938911367) (lf 98966650126366) (lf 96217938911367) (lf 96217938911367)) (lf 163831125229612) (lf 62128917192783) (lf 2056371)) (node (node (lf 47830836387863) (lf 138552693194836) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 1558297154291458074) (lf 141304358904001)) (node (lf 85835946946058649289785356) (lf 139101174472891) (lf 140202699579599) (lf 3375413))) (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (lf 12148088997) (lf 1468220762757849094) (lf 16980484301)) (node (node (lf 1812111379) (lf 116559507521576) (lf 1812111379) (lf 1812111379)) (lf 12684992677) (lf 14295916691) (lf 17181909208)) (node (node (lf 118209782161559) (lf 136355548954736) (lf 118209782161559) (lf 118209782161559)) (lf 103915996995749) (lf 53332555702301) (lf 9482761497348356702400)) (node (lf 88521357615255) (lf 1564735) (lf 141302345490649) (lf 3375425))) (node (node (node (lf 13745036271621) (lf 138548129792016) (lf 13745036271621) (lf 13745036271621)) (lf 100617059377319) (lf 6241787981) (lf 140203907735727)) (node (node (lf 15944596496389) (lf 105565330604086) (lf 15944596496389) (lf 15944596496389)) (lf 11879702671) (lf 1761367) (lf 141304224653501)) (node (lf 1261021641035644936) (lf 105015642742935) (lf 139103053717709) (lf 3178761)) (node (lf 18144022470673) (lf 106115691405471) (lf 15906709669) (lf 3342667))) (node (node (node (lf 9887797121270329483268) (lf 139648178307096) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 57727649128487) (lf 6376005711) (lf 111225344864161882050265136)) (node (node (lf 99516071190661) (lf 136352327729216) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446953) (lf 999917328870719638) (lf 141304358756543)) (node (lf 32437673631771) (lf 9224227824150620029082) (lf 69825498701855) (lf 3309861)) (node (lf 53328528744465) (lf 9371810785588751548590) (lf 128108608413863) (lf 3490145)))) (node (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (lf 123708011454617) (lf 9445602264933595480224) (lf 16175145129)) (node (node (lf 927837190414786694) (lf 116558836432926) (lf 927837190414786694) (lf 927837190414786694)) (lf 12483674284) (lf 12396644407632502292496) (lf 137454121795762)) (node (node (lf 47830836371475) (lf 131955757547606) (lf 47830836371475) (lf 47830836371475)) (lf 8855301943827497320616) (lf 14967070875) (lf 141304224751809)) (node (lf 88521223397525) (lf 106115557138605) (lf 9371954918371161194702) (lf 3522869))) (node (node (node (lf 11208302727) (lf 86871082516496) (lf 11208302727) (lf 11208302727)) (lf 11611185285) (lf 127007486173319) (lf 1957999)) (node (node (lf 14161191059) (lf 136350717116456) (lf 14161191059) (lf 14161191059)) (lf 15906349229) (lf 1744981) (lf 16980599003)) (node (node (lf 100615985488007) (lf 139654620758136) (lf 100615985488007) (lf 100615985488007)) (lf 103366241173652) (lf 123709890978005) (lf 3227907)) (node (lf 87421577519247) (lf 35738356211759) (lf 123709890961569) (lf 3506497))) (node (node (node (lf 9740061023700435124228) (lf 92369177608216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 127005875314855) (lf 14832771277) (lf 131407143362735)) (node (node (lf 46730922074117) (lf 123157516910646) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 188022327394326) (lf 1153060609606910140)) (node (lf 84122774184073) (lf 104465886920854) (lf 8265136760400524181660) (lf 3522835)) (node (lf 35736342749209) (lf 140200686117047) (lf 129757943185572) (lf 3391829))) (node (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 10920940888539839889416) (lf 14027448519) (lf 132507192107241)) (node (node (lf 117108525670533) (lf 1753174) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783081) (lf 136904298930391) (lf 1153061709118554302)) (node (lf 120407194837147) (lf 68723839311931) (lf 123710025195735) (lf 3408169)) (node (lf 88521357631633) (lf 1441187619047702576) (lf 1071984270166999206) (lf 3424615)))) (node (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 178126521466949) (lf 68727060930637)) (node (node (lf 44533509398537) (lf 131951999451166) (lf 44533509398537) (lf 44533509398537)) (lf 7315267629) (lf 132505178595473) (lf 1024085)) (node (node (lf 87421443301523) (lf 126458870415456) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 1810525) (lf 141303956250849)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 1843297) (lf 3506487))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (lf 56628003282983) (lf 126458200121478) (lf 69826572574799)) (node (node (lf 14161240211) (lf 105565196386356) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 121510599237781) (lf 16846119099)) (node (lf 7895918115861830975622) (lf 1499191) (lf 121510733455517) (lf 3326211)) (node (lf 7010483411371519295630) (lf 69823350956079) (lf 9445746397716005191888) (lf 3227975))) (node (node (node (lf 84122371432581) (lf 1245208) (lf 84122371432581) (lf 84122371432581)) (lf 127005338427527) (lf 15906480325) (lf 1144046262788145326)) (node (node (lf 86321931657363) (lf 138550679928886) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715618958) (lf 119311441748119) (lf 2089087)) (node (lf 119307817394325) (lf 12819341499) (lf 53332690034775) (lf 3408153)) (node (lf 53330676293663) (lf 105015911309471) (lf 1892455) (lf 3490135))) (node (node (node (lf 918828891648401540) (lf 117658213859356) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289417) (lf 14966972615) (lf 9445818464107210014928)) (node (node (lf 7822122132367603810436) (lf 2031736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132504104607919) (lf 123709622493337) (lf 141304359002361)) (node (lf 120409073868947) (lf 68723839311925) (lf 140202833862871) (lf 3522857)) (node (lf 106113677910169) (lf 1441187618913386528) (lf 1908841) (lf 3342701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d8449dc8170fd5 0x8cc1d1833c927b 0xc6c1a9493f81ea 0x3d4116833c9283) (w 0x25161e486e49287 0xf461e883db052d 0x139a4a3c399066d 0x20a43ec49498b1e)) (q (w 0x1d143fc85e89297 0x20a43cc47458fba 0xd144a6c75d0fbb 0x3644a8c14d129f) (w 0x254e2b7894481b3 0x17da4aac2dd012d 0x4540a649578d26 0x256e31c86e292b3))) (q (q (w 0x1a5425d822f0675 0x257e34686f492bb 0x1adc4b0c6250da9 0x65c05a818092c7) (w 0x69c1b08188816b 0x252c3ae41978342 0x1b924b3c4d512cb 0x25a63ed8743105a)) (q (w 0x25ae36a868d098d 0x1b524b6c11b0689 0x4a4274496f8d6a 0x384077800892e3) (w 0x25d6414882692e7 0x25de0b980e5033d 0x47c4bcc1250011 0x25f64b484d492f7)))) (q (q (q (w 0x25ba4bfc11b0aea 0xf6414b49818dfe 0x7fc0b343cf879e 0x261628088f49307) (w 0x262642f898791fe 0x262e47f850311f1 0x1c1436c498d90be 0x3cc263498f8d6a)) (q (w 0x228410388ee9323 0x20943d849939246 0x1c2c37f88f0932b 0x24e438b88f2932f) (w 0x18944b74997932e 0x266647888f311da 0x263a4cdc6b50db1 0x20a43f4499d8736))) (q (q (w 0x16a44d0c827133f 0x269637f86aa9347 0x23ba4d3c6010ce5 0x265c49a89370e0a) (w 0x26a61f48356932f 0x1f5a4d5c3e906a5 0x267c3ec47d7904a 0x26b612b85f8933f)) (q (w 0x1edc4d7c7f10fdd 0x13a24d9c5a91363 0x1d1c41749b58b02 0x26e635a86d6936f) (w 0x1eba4ddc3bb0dc9 0x1c0c4cd49bd9052 0x27063ee87ae937f 0xa5a4e1c3fd0686))))) (q (q (q (q (w 0x3cc43e49c58452 0xc0c14b49c790ea 0x272e0fa81c09393 0x273628f861d0db5) (w 0x273e45780f3114d 0x23d44e8c0f31181 0x2756414880893a7 0x1f324ebc6250db9)) (q (w 0xa3c22187890fce 0x276e35788fe93b3 0xcda4eec25506a9 0x278607489df863e) (w 0x104a4f1c0e90011 0x8a419e49e58622 0x27a61cd86d893cf 0x1e2e14787410f15))) (q (q (w 0xd5a4f5c4ab098d 0x27be1ea89ed84aa 0xe6c11483d10825 0x27ce1d386d893e3) (w 0x25c24fac6b9052d 0x3b446149718b26 0x131a4e3c9c701d6 0x154422549f78aa6)) (q (w 0xc6c19b49f98a7e 0x27f6154829693f7 0x23da4ffc8250f21 0xcda500c8ff09f6) (w 0x93c1ab4a03874e 0x281e1f08296940b 0x1ab2504c9bd104d 0x205c40a4a0b8dfe)))) (q (q (q (w 0x106a506c7b3102b 0x13b2507c3110e36 0x20a43fa4a118b02 0x20a634a83548feb) (w 0x16fa509c6b70a39 0x18943404a158a92 0x28662a0844a942f 0x26fa3c4c789051d)) (q (w 0x27544134a1b8a8a 0x27562a689f2904f 0x135250eca0912b5 0x1fa450fc74d0fb2) (w 0x82c07581689443 0x289609180089447 0xc6c5014a27825a 0x4ac09080089407))) (q (q (w 0x82c1d0841a9453 0x28b64e083f89457 0x270a517c0fb13c5 0x169a4e1c3bb05de) (w 0x10942644a3183d2 0xd064e083409467 0x129c22a84590ba9 0x28de350886c946b)) (q (w 0x104251cc3bb0685 0xd0a51dc2d30596 0x208a516c3bb145a 0x20943bb4823932a) (w 0x205c3d947778f22 0x117c31a49958ef2 0x28fe28b8596947b 0x29060e381bf08fe)))))) (q (q (q (q (q (w 0x28b235fc6bf0d2d 0x77c42a4a4383d6 0x1d1c3ef84d2948b 0xeec2b383430f3e) (w 0x1f6e40b87da948f 0x17bc3584a49905a 0x77c1e083fc9497 0x293e35a86f4949b)) (q (w 0x20b43cdc8170f35 0x294e372834314a3 0x17542ec82b30c69 0xab4159828a94ab) (w 0xe9414b4a578c6a 0x296e40b877894b3 0xcdc52cc39314b1 0x297e4e2833894bb))) (q (q (w 0x29863a68799068d 0x134a531c31b0671 0x1a7c4364a658ace 0x1ac2534c86114cf) (w 0x150428e4a6b8a0e 0xc7414b4a6d82ee 0x29c631785d694df 0x29ce19286b90d2d)) (q (w 0x108c1158009052e 0x29d631785d50bae 0xcd253bc0770145 0x7dc0e34a79846a) (w 0xe541d4829694f7 0x28662aa8a18872b 0xfba53ec9a10dc9 0xfbe0e381c106ce)))) (q (q (q (w 0x30239fc7410e7d 0x19f451e4741863e 0x175c14585d9055a 0xabc14b467d845e) (w 0x250419c833707be 0xc8434b4a3d8636 0x2a063f887de94ff 0x1b924efc0e513bd)) (q (w 0x2a161a98a83875e 0x280a543c321052d 0x250442c4a8981ea 0x2a3635b86969517) (w 0x1ab2547c6a310c1 0x26c41fc4a918bde 0xab433f4a938b4a 0x267c2d24a958d0e))) (q (q (w 0x2a6627986aa952f 0x1f7c3a3879f068d 0xff254ec4d91537 0x1af414b4a9f85de) (w 0x2a7608a8a9c9543 0x233a551c2e107fd 0x1d2c3b34a9d953a 0x10641ce83ce8ecf)) (q (w 0x16a2552c1f90836 0x12342d54aa7892a 0x1ce439b80009553 0xb4c16584128e6f) (w 0xb4c16584168e73 0x7c41dd8a9e9557 0x22b447188d111fa 0x2ab60298150953f))))) (q (q (q (q (w 0x201a35fc4b10d7d 0x40c0a64aaf8f16 0x2a1e54383529563 0xc6c19a4ab384ba) (w 0x24ee49d8778956b 0x2acc19083690d2d 0x1dfa55bc25d052e 0x1d2c3d0477f8e96)) (q (w 0x2255cc3430f43 0xcdc4a18abb863e 0x2afe1298296957b 0x10423cbc74b0f2d) (w 0x8e455d4ac1861e 0x2ad2561c33d066e 0x117c2134ac5846a 0x1e163c2828e958f))) (q (q (w 0xa5a3e4c7c90885 0xe4414b4ac98716 0x2af655e8acb8746 0xcf419b822d1575) (w 0x1a3c1b18a5e9577 0x202e406880a94bf 0x16ac33a8acd8fda 0x1bfc3838930959f)) (q (w 0x24e4389893295a3 0x5dc28e4ad395a2 0x29ca56ac6bb0b1a 0x8ac00482970966) (w 0x1bfc4814a738462 0x1d7a56cc90115af 0x109a3c8c791104a 0x2b643564825804e)))) (q (q (q (w 0x1a8c4604ad98bde 0x23f44e188d095b7 0x1a405249c3915a 0x2b76013845508c2) (w 0x203a56fc0d310f5 0x1d2e3dc86750e96 0x2a7c3d9879b1471 0xacc55b879b91a2)) (q (w 0x238a159c8e3047a 0x8dc004479b8f36 0x8f43cd8ab70646 0x2b740d980aa953f) (w 0x14c42085d508aa 0x1d0c3bc82730092 0xebc1f883fd0f66 0x2adc1a982a90562))) (q (q (w 0xbbc10f823d04ba 0x112c3cd88e3115a 0x2a7c34b86b70d72 0x8f447181f10566) (w 0x6ce38987170dbe 0x1a2159c023066d 0x13740d947438036 0x2b6454886b109ca)) (q (w 0x17c442f84330d3e 0xcda0d9c0450bde 0x6cc47e4779855e 0x29ca0d9ca910e26) (w 0x6cc12985f1008a 0x4341e480d88367 0x29ce38986ac81b3 0x23f254fc7170d59))))))) (q (q (q (q (q (q (w 0x2ade2f786ad0e26 0x1a5c1b583650391 0xdac14b4add8d72 0x1b1c318851d0d2e) (w 0x29d42eb844b0d9a 0x17bc2f88253008a 0x10cc35884e109ba 0x29c422544e18bde)) (q (w 0x2b8624a884094eb 0x17bc35681b309c1 0x2b8e31886da89c3 0x1e6a572c4b114e9) (w 0x18c42eb479b8cc6 0x974574c29715cf 0x2b9411e8add0f36 0x2a7c0d984330be2))) (q (q (w 0x217c34f8ad909c2 0x250456d479b8bde 0x1143cd82d504c6 0x4ec4e1479b89c2) (w 0xf7c57449c3847a 0x2b7602282d304c6 0x2b743cd858b14e9 0x6cc21985f11386)) (q (w 0x2a7c47181f10cc6 0x17bc42f869f15b2 0x4341a4479b89c2 0x270c55a88d09387) (w 0x14ac43d8adb074e 0x1d1c3cc87ef0b4a 0xff43d787b70e9a 0x1e6c44a83c10ade)))) (q (q (q (w 0x2a7c47181f105de 0x2b642f7823d115a 0x13840d9885f0d3e 0x7c40f288788367) (w 0x6ce0d98ab689c3 0x1d1e1a4894d02a1 0x1cc639987310001 0x1042399c3c91385)) (q (w 0x6cc480479987aa 0x167c53541b38d3e 0x6ce0d984b70bde 0x1d8c3bdc80d0ef5) (w 0x1f7c4db86e08f37 0x1fbe29585a48fbf 0x13624dbc1e50b49 0x2af413149c38206))) (q (q (w 0x2ade088815094eb 0x1d8255ec1770895 0x2b663d98761902e 0xee41a44add829a) (w 0x159c54b8a6495cb 0x2bae35a86f6952f 0x2242576c6a31189 0x159c54e4aef821e)) (q (w 0xed45574a9d91ce 0x1b8437282c90c86 0x225453d887a955f 0xff41ff83c106fa) (w 0x11fc456884105de 0x26f43ec4a7b8906 0x1d343ec8a64937b 0x2bce0d988f495e3))))) (q (q (q (q (w 0x112a57ac56711ed 0x131c22e8af78a7a 0x153c57b4af98992 0x2401284c515f7) (w 0x12ac2748af90166 0x2bd4022843309e6 0x12ac2744afd8aba 0x2c0627988f695ff)) (q (w 0x16a41d7849514f5 0x2bc43d787e907fa 0xbbc46081f10852 0xffa53dc257115a) (w 0x1d743d7814d0656 0x40c26c87d90e9a 0x230445682ef14f6 0x10ec12b842903e2))) (q (q (w 0x1b1c53f432b808a 0x1c5c4714a7b852e 0x2bc419588fc95e3 0x2bf438984f311ee) (w 0x1ac442f8a9115e6 0x199c2d4432b8bde 0x234452388f695fb 0x13cc54e8b038852)) (q (w 0x8f4214832b1496 0x2bcc548871710be 0x2aea195ca9115ae 0x2be2525c25314b2) (w 0x2a7621d84f30956 0x2976131831b14b9 0x238c523ca4711a1 0x10cc47b8a5d04ba)))) (q (q (q (w 0x1c5c11e8429153a 0xcac56b8045145e 0x2a761358a9115e6 0x28bc54e8a4b1159) (w 0xcae0228af30656 0xc7c265801d0011 0xaac19c828b0d2a 0x2a765178abb0452)) (q (w 0x8b456bc4af0011 0x29bc51783390d2e 0x112453a8559153a 0x297c279843b088a) (w 0x95c1298abb0d62 0x11451785f10bde 0x29be11c800894bf 0x169253ac697095e))) (q (q (w 0x297c4564a9d8fd2 0x176255dc32b0b3e 0x2be60048af3884a 0x2c165178339063e) (w 0x17c4582832f14e9 0x135a582c0450bde 0xbbc47e47d98fb2 0x1f643a687af07fe)) (q (w 0x238c47b81f1022a 0x2c14360870b0e0e 0x217c2f784290d5a 0xdc414a8abb0656) (w 0x2344022843b0892 0x13cc358474d84ba 0x1d362f7874d0fb3 0x1143a68a2f1585)))))) (q (q (q (q (q (w 0x2aee56c81508e9b 0xabc14b836314e9 0x98c18d8a63066e 0x167c5178a5f0e9a) (w 0x1d3619585f1008a 0xeb252fc10309ad 0x23d253ac2b706c6 0x2a720d9c1b30e9a)) (q (w 0x1bf23a6c1e50a62 0x3540a94a9d87d2 0x2c1e0b981a2960b 0xcae350832b1201) (w 0x267e26c899f0b51 0x2402584c10f1129 0x10942664b0b8d42 0x22c42b388ba961b))) (q (q (w 0x12bc1918696961f 0x39c0b980c09623 0x2c5625783231627 0x6ce0d9832b1181) (w 0x129a195c5010d61 0x82405080a900ee 0x28045238902962f 0x97447186ff0d4a)) (q (w 0x8f438b8a4b14ba 0x25cc2f786b10852 0x230448081b3008a 0x243a523c5ef0d5a) (w 0x13ec3584a4b8d46 0x2c6e0d985ef1633 0x28a58ec6a3148d 0x12d453d4b1f80be)))) (q (q (q (w 0x9c00285d715ce 0x12d434b4a7b884e 0xa5c11d8321000a 0x17542ec86c70c62) (w 0x40c0b04a7b94f6 0x2c7453d890e9643 0x2c6c21d84450892 0x95c12e8327008a)) (q (w 0x1ab42f785f1148e 0x6cc2f7832b0bde 0x17c411e8b028be3 0x1a8c47245f19636) (w 0x12bc4fb4a7b8e2e 0x29ee1958a7a9607 0x1ab24bfc3c912fd 0x6cc2f785f114f6))) (q (q (w 0x1a8c48845f1948e 0x291c0d985ef0656 0x17bc2f886ad0dfe 0x29ee35189048be3) (w 0x292a58dc1770345 0x291c2f781b30656 0xdac34b45f18be2 0xb54050436b86da)) (q (w 0x291e0388b1e86db 0xffa04bc2d5012d 0xe5c5644a4b85da 0x2c7615783ac9593) (w 0x23d258fc2390671 0x1a7c0d985ef0656 0x209c33641b38be2 0xd041fe45f18dc2))))) (q (q (q (q (w 0x2c8e22f85d68683 0x19b2592c69f1271 0x6cc47c4b278c3a 0x2a4654889030e12) (w 0x132256ecadd07fd 0x78c1ff4b298956 0xf043724b2b870a 0xbf45644b2d8aea)) (q (w 0xcd2597c419082a 0x3fa598c6d70b9e 0xc241e84b338166 0x1aba59ac4150836) (w 0xaa419a4b3789ee 0x2ce615686d70d1e 0x1b8259dc0890151 0x5c44ec4b3d8c72))) (q (q (w 0x209c339416f82de 0x2cfe40b882c82e3 0x1ab25a0c4fd0d5d 0x2d163078b438e3e) (w 0x2d1e30585cb0bf1 0x2d260028003027d 0xc625a5c075034d 0x106420a82d10556)) (q (w 0x2d3e3918b36969b 0x2ad25a8c57d09cd 0x139a159c31b0566 0x13aa5a9c4b10aee) (w 0x225aac1350966 0x14c4204b57826a 0x2d6e30586ac96b3 0xe7414b4b5d8e46)))) (q (q (q (w 0x161c37c439d871a 0x1ef641087bc96bf 0x2d86021804506a9 0x225b1c55b0b7d) (w 0xcdc55a80b30046 0x120432f4b658636 0x2da62e585f696cf 0x20a41a982d304c9)) (q (w 0xdc0b34b6b8d2a 0x5a400d833896db 0x20b43744b6f81de 0x1062374c7f7102e) (w 0xf4c1ce481785fe 0x179a5b8c4190836 0xf242ba86e98dd2 0x1fde59f87f696e7))) (q (q (w 0x105420d830b079d 0x1fe640687f8967f 0x171a406c5810b8d 0x9925bac49b0afa) (w 0xd441a982cb0256 0x17462e884c896ef 0x2de60b3801902c5 0x1aca5bdc60b0d61)) (q (w 0xd7c58e46b38c1e 0xcf258ec339066e 0x140c5bd4b7d81d6 0x2e06165841896ff) (w 0x2e0e1cb8ac9079e 0x105420d8309079d 0xbf404482de970b 0xe5c5648b83079e)))))))) (q (q (q (q (q (q (q (w 0x1a3c19b4b83970a 0xf4c1858296970f 0x2e2620a841b079a 0x204a5c5c25d06a1) (w 0xa5a5c6c4d51296 0x5d41b74b8f879a 0x292652484d49723 0x2bfa5c9c3d706a1)) (q (w 0x6c19e4b9589e2 0x181447d4b978032 0x2e6e31286d69733 0x2e7648586391211) (w 0x17e24fec2cd13f9 0xc744fe4b9f8072 0x2e8620d8337067a 0x2cea5d1c0f30991))) (q (q (w 0x1a4c19a4ba58816 0x2ea63498338974f 0x1bda5d5c4ab1745 0x11642e44bad85a2) (w 0x2ec62338080975f 0x5ba39fc73f0001 0x73c0c8819500d6 0x5be2bb84ec80d7)) (q (w 0xd520c8c03706a9 0xf4c5644bb384c2 0x2dce31c8b72976b 0x281a1f8c35f07e1) (w 0xa541d64a0787ce 0x2ee616b8350976f 0x2eee35a83e70dee 0xc6c4a082d306a9)))) (q (q (q (w 0x2efe50486e6977b 0xa5a1fdc63907f6 0xfc25e0c6b9177a 0xce21f8c941177a) (w 0xc0a047798ef2 0xbbc1fd4bc3800a 0x15d41e083fa978b 0x2f1e31c866c87f7)) (q (w 0x212a5e4c6370df9 0x2c7a5e5c2ef05da 0x1eec3dc4bcd81de 0x2f3e16583568f73) (w 0x2cb25e8ca071281 0xc5a5e9c5751492 0x28f41f84bd58552 0xfc618d8337177a))) (q (q (w 0x29625ebc3d71281 0x1aba5ecc31b1776 0xf40504bdb8e46 0xbc44204bdd806e) (w 0xf3c20c4bdf91fa 0x18543564be1840e 0x1c00180fe97c7 0x2f9e020835097cb)) (q (w 0x2a825f4c545098d 0xe3c14b4beb85a2 0xb445754bed873e 0x172c2fa4bef97da) (w 0xf4c5e7841897e3 0x2fce00e84c8979f 0x1b525fac12702c5 0x28341fe4bf78b9a))))) (q (q (q (q (w 0x237c1c2887697f3 0x1be43278aa097f7 0xe144414bfd8df6 0xe1443d492b9256) (w 0x181c47e4bff9202 0xc6c09389aa9803 0xe5c185841a9807 0x301e34585da980b)) (q (w 0xf8c37c4c098daa 0x1052605caa1052e 0x5025d0c39b1742 0x1b92606c31b063e) (w 0x12244aa4c0f8aea 0x25e01e809692ab 0x2eaa53ac6cb14e9 0x3ac4a34bab89ea))) (q (q (w 0x27be09b89ee928f 0x2b92523c209148d 0xe9459c4c118236 0x2e161018b849673) (w 0x2e0a5f7c40b17dd 0x2ef451e4b838406 0x1cf639e8000947b 0x239ac7350001)) (q (w 0x1d2400a40018e76 0x2c63ab80b0802b 0xa3a39dc781051d 0x1e1c14747498f06) (w 0x1d5e3e28442851f 0x110a3c0c7c70885 0x1f3422147838f96 0x110e3e784428f0f)))) (q (q (q (w 0x1d92287c7e30a1d 0x1fc43b547658fe2 0x1da63dd87688ed7 0x2c200ac7bb0029) (w 0x207c39d40b18f76 0x1d5e40f87568e77 0x1d2239ac8210e69 0x20843c047499042)) (q (w 0x1db6408876c8f03 0x1efa3b8c8110ee1 0x200c00047bb9022 0xa3e401828e8003) (w 0x1f023c1c8030f05 0x1f9c39e47bf8fce 0x1e1e3f387868e7b 0x1d4a3d5c7ad0f55))) (q (q (w 0x1eb43d247538f5a 0x1eb655983568f4b 0x19f23e0c40117dd 0xdfc444467d8c32) (w 0xee44b647c586fa 0x20c43d083448f8f 0x15e42c1844a8f97 0x1f3e15b86d88f9b)) (q (w 0x1f8e117831f0671 0xfe23f3ca0706a5 0x3c400447f1941a 0xb6c1f6480381c6) (w 0x204635a8a4f0df2 0xc6c40fc22d0671 0x25b624d85be9043 0x2342559cad71321)))))) (q (q (q (q (q (w 0x2faa56bc8950772 0x154c36e4beb8556 0x1f041ed841897df 0xc245c747c197da) (w 0x2e3e20d841505fa 0xbf4609c3d30831 0x105260acb8f17da 0x2f741aa47c18f82)) (q (w 0xb3416c80a0982f 0x306e01183349833 0x1b7436c82ad13e9 0x307627986ae93eb) (w 0xa5a60fc6b50df1 0x1cda184c30905fa 0x15843724c21820e 0x123c24884429847))) (q (q (w 0x309e34684ea984b 0x19d2614c0cf02a5 0x16924e6c5ab139a 0xc745c84c2b8ac6) (w 0x30be17783fe985b 0x1adc2c584b114d9 0x12cc09980c094db 0x3940b9831f1863)) (q (w 0x1e1c3fe86229867 0x30d64d085a48ffb 0x30de29085611846 0xd4a61cc1070689) (w 0xc6c61dc13b07aa 0x30fe2b085a4987b 0x93413a4c418a42 0x23841ee88909887)))) (q (q (q (w 0xf541eb88a4988b 0x14846154c45988a 0x324082814c988f 0x312e2c4844a9893) (w 0x31365758c1f090a 0x1b62627c21f0675 0xa3c3d14c518d72 0xf7460f47a38712)) (q (w 0x6000875a98a7 0x2023adc525187d 0x90c2f44c3f88c2 0xf242b786e698ab) (w 0x316607c84c698af 0x118c36c4c5b8aa6 0x1ad44dc8c4d18bb 0x317e062873c989b))) (q (q (w 0xd1a630c63f0dc1 0x1c1460f4c638482 0x20c03a80a098cb 0x31a624885aa98cf) (w 0x5421e2c3c50dc9 0x3082635c04d0216 0x4341a24c218222 0x31be4ba86e498db)) (q (w 0x22638c59109d9 0x2d5a639c1330272 0xb0c3734b57827a 0x1c144dc42c18582) (w 0x12643ab87d08587 0x1f463808a4e8933 0x296263ac3e9183d 0x406e4c7785ae))))) (q (q (q (q (w 0x14406b81528003 0x31e61cd89fa81bb 0x1a1a63dc7671039 0xe6c55a4c7d8c8e) (w 0x324062853498ff 0x1f243c187370fca 0x320e34786d89903 0xed43724c858676)) (q (w 0x1c0438288ec990f 0x23cc38d89329913 0x1c3c49c4c899912 0x24e6644893111e2) (w 0x132a63dcc7b0d4d 0x11c43704c898956 0x22645c56b0b52 0xecc1fc4c8d804e))) (q (q (w 0x9741ac4c8f86ee 0x2ade0268ab69923 0x324e3b1877b04f1 0x32560a9879b04f5) (w 0x132a64bc26106b1 0x1a9a64cc4ab01f2 0x326e1ff8a0d941a 0x156264ec13b06b1)) (q (w 0x26e264fc4c908ba 0x213a650c3a50c5a 0x266a427c8350aa6 0xb9c3c44ca38e02) (w 0xe9c19e4ca585c6 0x9742fb4ca781f2 0x1ea41e54ca98c96 0xff44ca82788f53)))) (q (q (q (w 0x32ae34586fc932b 0x1be2656cb5709d1 0x1ad43808ca1140e 0x32c63dc83f8995f) (w 0x2762659c4ab09dd 0x1ecc1fc4cb5990e 0x2b640a94cb78ec2 0x2efe5df83fc9973)) (q (w 0x2ff265dc7dd0689 0x27ea65ec70f07a2 0x105a65fc39901f2 0x1b8218ac3150406) (w 0x10a42764cc18c6e 0x254e52889529987 0x1ae436b47338e66 0x30d661a86e4998b))) (q (q (w 0x307c52782db1815 0x32e41fe4ca19942 0x296431686d69973 0x37439b4cc7852e) (w 0x1e1a624cc6b1892 0xd22635c56b0ac2 0x15843e4494d929a 0x13cc26345618ad6)) (q (w 0x164c44a4cc98956 0x26c42d24ccb9206 0x333637f89b89363 0x9e43cdc79b02a1) (w 0x2cbc16d8ac8999f 0x2e0e1018b851706 0xc2e18582ff052d 0x16a2668c68f0671))))))) (q (q (q (q (q (q (w 0x10e4275493d927a 0x33561cc833c99a7 0x335e44a8b831081 0x336644b8b831085) (w 0x1eba66dc301014d 0xeec65d4cdd9976 0x17d416b82629977 0x1ebc1fe4cdf8bf2)) (q (w 0x338e1dd8cbb19c3 0xcda672c2430681 0xb6c32e4c1b9836 0x33a660f8a4f19cf) (w 0x1692675cc5d1999 0x28741fe4ced935e 0x33be2598008943b 0x26862d289a10dc1))) (q (q (w 0x1dc0d34cf18c72 0x18ac2a7896e99e7 0x193c1f586f699eb 0x2e2e1f28b8a99ef) (w 0x33e607c8acb066d 0x33ee2b783c1177d 0xcea67ec7070d55 0x43444c4cff8986)) (q (w 0x4341dc83449a03 0x10be018842e9a07 0x34161db82470685 0x18602d80610011) (w 0x341e0548017014d 0x16a2684c2e907fd 0x93c1a8456d8ada 0x34362c484e69a17)))) (q (q (q (w 0x17da572c10d15c9 0x2a4636f85f51522 0x17b4687c4810879 0x344605d84b48bdb) (w 0x206a689c4fb0d5d 0x5c0404d15935e 0x1fba00bc0a70152 0x1c5435747ef83d6)) (q (w 0x346638486ae9a2f 0x1b5268dc71d1741 0x347e3128d1d8e32 0x1332690c5031a2d) (w 0x1c0334d238a8a 0xc62692c1670202 0xf5c3e042ad855a 0x106c15686dc8f83))) (q (q (w 0x2fb41858c12855b 0x19ca5c4cb89071e 0xe421e4d279016 0x13a4275857d1a53) (w 0x34b6250844a9a57 0x34625cfc037173d 0x1c2c3574d2f8a06 0xd5401b81649a63)) (q (w 0x34d651085a49a67 0x1f0269bc12f09d1 0x17cc13247c18e0a 0x2baa69cc04505ae) (w 0x1c6c5c44d3b8e0a 0x34f602f81689713 0x10f269fc7170d5d 0x350e2748d4188fe))))) (q (q (q (q (w 0x226a2c4b309d6 0x4940b34d4780be 0x1b9a6a4c05903fa 0xf4420a4d4b8c72) (w 0x59a6a7cc051a9b 0x13526a8c059025a 0xd40b44d538236 0x103419e4d5582c6)) (q (w 0x355e00e802702d2 0xcf26acc69d114d 0x8d42eb4d5b846a 0x174c2654d5d8c52) (w 0x1a3c34a86db1abf 0x183c3564d61866e 0x35962e786d69ac7 0x6ce2fa81b30bed))) (q (q (w 0x2f8a6b3c5cb0bad 0x172c2ea4d698e0e 0xb2c0504d6b8c16 0xb6c5dc4d6d8112) (w 0x35be09b80089773 0x3ec58f4d718262 0x13aa6bac31b1ae7 0x9845a34d778956)) (q (w 0xc6c5f389409af3 0x35ee3fb85e697cf 0x2926bec71317c5 0x1041324d7f806a) (w 0xe341848aa49b03 0xe842a9898e871b 0x360e0208008954b 0x6ca6c2c51f1869)))) (q (q (q (w 0x30726c3c60b0b96 0x11142ab4c1d8e2e 0xe361c68b849b13 0x1bec37c8bb91541) (w 0x3d458f4d8b940e 0x29e61cb8a789b1b 0x363e10183090821 0x27aa6c8c70b0df1)) (q (w 0xf344fe4d9389e2 0x151436e4d95956a 0x36662ae84d49b2f 0x2b1260ac2191829) (w 0x4f46bb4d9b8746 0x148c2af8d349b3b 0x368608a84d69b3f 0x27f26d1c71b13ad))) (q (q (w 0x369620d841506ce 0x131a6d3c5cb0d2d 0x32326d4c4c5004a 0x36ae19e8337063e) (w 0x5326d6c0d10299 0xee41fe4daf83e2 0x34c29584b89b63 0x159c1dd89688973)) (q (w 0x1fbe2b387ee92d3 0x34d26d9c64f0df5 0x36d608d856903a6 0x17124c8c4ff1321) (w 0x1ad437e4db7894a 0x36ee117833c9b73 0x25c26dec6470de9 0x65a6dfc4ab09ea)))))) (q (q (q (q (q (w 0x160c37d407b80f6 0xe640c34dc18c9a 0x7fc0c14dc386c2 0xe8436e41838416) (w 0x371e0ff81629b8b 0x1c146e4c3a10db1 0x36966d2833c9b97 0x1bea6e6c6251371)) (q (w 0x165437d4dcf8b0e 0x154c36d4dd18c9a 0x204c4a58da09ba7 0x1ad41cf86d69bab) (w 0x18c46664dd78c62 0x275638a89d49bb3 0x13aa4b2c9650299 0x13a223fc4e908fe))) (q (q (w 0x259426b4ddb89e6 0x377631786dc92cb 0x33224dac4f71369 0x1940b04ddf8aa6) (w 0x1bfc60f4de183fa 0x1ec43eb84b89bc7 0x131c22e84c88973 0x327e64f84c68faf)) (q (w 0x1ab26f2c4331291 0x33741fc4de78e16 0x37a60ef85a499bb 0xff26f5c1d90b49) (w 0x1c243554ded85da 0x37c628186ae9bdf 0x182c3554df38e46 0x136e08a84da9beb)))) (q (q (q (w 0x1332636c3c918d9 0x10c2744df78a86 0x10d42764df989ce 0x345a6fec1391bf7) (w 0x77c1fe4dff89ee 0x13cc6fc4e018772 0x1dac3cf4e038956 0x43468183b9035a)) (q (w 0x1dae09c84ee835b 0x1e7e27b871f0d55 0x17ea702c6250bad 0x7ec2e14e078c6e) (w 0x382e30c86ac9c13 0x348c706c5cd0d55 0x339c37c4e0f92d6 0x159c4dd4ce78dea))) (q (q (w 0x384e0f78aa69c23 0x27da70ac43509dd 0x27de25584f501da 0x1b6270bc3cf0821) (w 0xd8436c4e198d1a 0x38761cf86d89c37 0x37e270dce1b0301 0x75c0d64e1f8d1a)) (q (w 0x2ebe5d786dc835b 0xfe2710c1e307f1 0xc443444e2383ae 0xc7c25980c09c4b) (w 0x131a060c12301c2 0xb4c20c4e27895e 0x18946624e298506 0x38ae1668684998b))))) (q (q (q (q (w 0x18d26fdc12d1bf5 0x172c2ec4e2d8572 0x284e2bb8a129c5f 0xfda718c71d13d1) (w 0x1aec28e4e338776 0x11ec37d4e358af2 0x37e40044e3788f2 0x38ee34686d49c73)) (q (w 0x38f622a8459098a 0x18d271fc3bb0689 0x12c46fc4e41856e 0x391630986b09c87) (w 0x1b8a723c2ef0ce5 0x9419e4e498776 0x175c53884270d9e 0x392e11787d90bb2))) (q (q (w 0xd12726c9a30dcd 0x1c046504e4f8206 0x394632886809943 0x394e0f5837d1935) (w 0x1bd272ac1eb07f1 0x15a42d24e578902 0x396e21e84e69cb3 0x68a72ece370d09)) (q (w 0x27aa72fc20b01d6 0x13a24f5c0f309ea 0xc8c1aa4e618962 0x34ce0958d329cc7) (w 0x39961778639177d 0x1b52733c71913ad 0x39a635a86250e02 0x1aba735c6ff0d5d)))) (q (q (q (w 0x15142624e6d8a02 0x39c612b83549cdf 0x166a739c0f30671 0xebc64b459b888e) (w 0x39d60798c78992f 0xce273bc60f14e5 0x93273cc22f01c2 0xac411d4e7b8ee2)) (q (w 0x39fe1f483589cfb 0x298a740c31b06a9 0x13042ec4e83845e 0x30b61f18c2c9d0b) (w 0x13b4274843919dd 0x152c03b81a099df 0x3a26168865e9d0f 0x3a2e117831d0669))) (q (q (w 0x1aaa4e4c2f71391 0x9c11d4e8d89fa 0x3a462ea82af1d1f 0x275c36a868b0bae) (w 0x21e2749c7130c4a 0x172c4d64e95874e 0xc6c07c83389d2f 0x7cc0ef88369d33)) (q (w 0x29160f88a449d37 0x1d0625780e90e81 0x284e29c84b11425 0x2baa1b3c367030d) (w 0x4541a24e9d940e 0xa5a750c7dd1d3f 0x1b5415b8ea386be 0x7346d64ea58db2))))))))) (q (q (q (q (q (q (q (q (w 0x8c00c82809d4f 0x34362588d0c9d53 0x2e821b3c3670381 0x14140b14eab8e2e) (w 0x4bc27c84ec9d5b 0x3ac631985da9d5f 0x89274bc60d1d2d 0x1cf43b6811d18c6)) (q (w 0x1972112c7890f0a 0x10c23b6c2dd0912 0x159c26a4c6388da 0x3ad63d783f69d67) (w 0x3ade3d789751659 0x342a65bccb70299 0xbb465c4eb987a6 0x15bc3724cb980a6))) (q (q (w 0x207e07d881e9d77 0x31fa75ec13d13b9 0x43c5e94ebf845e 0x2da612e8b689d83) (w 0x2002761cc7b0299 0x14c0a948018f76 0x1e743fc85e69d8b 0x3b2634a83389d8f)) (q (w 0x2b9a54dca9b09a9 0x7fc20a4ecb846a 0x36ee0798dba9d9b 0x147c30e83710db5) (w 0x7cc2d586751936 0x35ea767c2f3092a 0x2dea768c95b0c72 0x157437d4ed389f6)))) (q (q (q (w 0x18643584ed58c6e 0x346276cc4fb1daf 0x18543954edb89ee 0x3b7e38486ac9dbb) (w 0x385a770c7210d59 0xe2c7454e1783fe 0x7860f081529dc7 0x301456483d1102d)) (q (w 0x120421d48179a9e 0x3962772c5f71a9f 0x10a452f4e5983b2 0x3b9e30c8de694bf) (w 0x2e6a634c52718d1 0x1d4c6124ee98e02 0x1c54746475380ae 0x12f625e8d6a9dd7))) (q (q (w 0x454776c9691d65 0x3bc63278bec9ddf 0x19459dc2f91675 0x151470c8be89de7) (w 0x11e42e44e1989fe 0x3bde1e083f89deb 0x2e4277cc44f0a69 0x12342d44b918642)) (q (w 0x3bf61eb8d3a9df7 0x5a26b1c7071ac5 0x12843444eff80c6 0x15245d746898c56) (w 0x12ac2788be8975f 0x38b62338e2c9e03 0x375a6edc4ab1bb5 0x115c71e4dd78e0a))))) (q (q (q (q (w 0x397e1cc8e5e9c7b 0x258a743c2111d0d 0x1c6a249638a7a 0x33ae35a8cea9a8b) (w 0x27c24ccc9391331 0x77c67d49f18e0a 0x355e0128d5699f7 0x38a240bc70f102d)) (q (w 0x1c7460a4e2985ee 0x32e60f68cb8982b 0x39e2725c6191c95 0x1bfc6754e79863e) (w 0x3a4e30a8e9299d7 0x110a781c22918fd 0x317a782c5210a4e 0x1a346af4c5f819e))) (q (q (w 0x321636c86dd190a 0x357e07c83a70aa6 0x217a783cb991159 0x1c0c5274f0996b2) (w 0x36de3868db69e17 0x27ca786c243068d 0x29ca787c6b70a82 0x1a2c2eb4a738c36)) (q (w 0x1b72788c6251736 0x3a43f14f1388be 0x175c22e88249e2b 0x3c6630d86ac9e2f) (w 0x1b724b3c9670299 0x135278dc62d074a 0xc0804f1d8212 0x7d40c34f1f800e)))) (q (q (q (w 0xd1a0e4c1c70392 0xb1c3224f218232 0x1cc43ac80da9e47 0x1d660778d3c81b7) (w 0x34f609180e102c5 0x3c9627f821702d1 0x176c01486171c59 0x2ea41cd842515e6)) (q (w 0x3cc031822d067a 0x15bc2b4891c8053 0x22642b388a49c5b 0x15d426a48a59c5a) (w 0x9441404e2d8236 0x2402e89c9052e 0xe2c1178339063e 0xa40798dbb072e))) (q (q (w 0x20dc0f488708053 0x74c0ee88349b77 0x125447e4dbb9b76 0x3bd677a85c29e4f) (w 0x36a794c6ff149d 0x36e08a8119023a 0x1ff2795c4f11cdd 0x3cb63358673053e)) (q (w 0x34224d1c9a31679 0xad47514d0983da 0x272c0d081a305b2 0x11427649cb8386) (w 0xe42764ea38082 0x5c43734f2f806a 0xf2408d834882e3 0x3cce2b886e09e63)))))) (q (q (q (q (q (w 0x13520e0c2050381 0x10c22b9c10f0ae6 0x127422547c38f86 0x31d279bc4a31e6b) (w 0x18c436a4f398e06 0x3cf60eb81509e77 0x3cfe2d4844f0b49 0x388a7a0c7130d55)) (q (w 0x13d448c4e238782 0x14044314f4390d6 0x21827a1cf4309e6 0x3aea7a2c90509f6) (w 0x1e0c3f24ebb8782 0x27623f2cef90f07 0x3d12174c49905d2 0xd5277cc6a51e86))) (q (q (w 0x18342fb4f4392ae 0x3d1e2e582571e8b 0x20c2330c6610d05 0xf0475d8cb19962) (w 0x1cc43a74ebb83be 0x1dba3a7c0570e63 0x159c373476f8e7a 0x3d2e39f84429e93)) (q (w 0xfe41ff83b11949 0x1444242844a9e9b 0x118c3828d3b183e 0x3d3e1cd82c3133a) (w 0xf427a8c69b10c1 0x3d3e7a78f539bae 0x34ea789c45d1e25 0x1a3c36a4ef19de2)))) (q (q (q (w 0x85c27c85c89eab 0xae415b81a69eaf 0x2fc28c81869eb3 0x14660978afe817f) (w 0x2bfe677843d09d9 0x3d6e0eb810f12cd 0x3d7614882950755 0x1f227afc4390bf1)) (q (w 0x1bf27b0c5650abe 0x940b44f63940e 0x10ea7b2c427003a 0x18242fb4f678072) (w 0x3dae30685d69ed3 0xcdc6d586951745 0x10c25d1c0f31aaa 0x1daa7b6c7c90f76))) (q (q (w 0x2ae440e476b8872 0x59c05981689573 0x3dc612183429edf 0x3dce70184ab1cb5) (w 0x2762661ccc30bd5 0x90c13c4f758c42 0xd446c083529eef 0x3de608a8a609b03)) (q (w 0x1f0a7bdc05304f1 0x10a44e147c38e7e 0x17524e1c5fd06b2 0x13527bec5d71d1e) (w 0xfc0e441198232 0x2db27bfc0070086 0x4546714b6d8082 0x25a426c4ce383e2))))) (q (q (q (q (w 0x31bc3d749698ace 0x10ea7c1c3fd1f03 0x12ac7954f8589ee 0x15142558da89e57) (w 0x20a641484e89f0f 0x20743d082431471 0x3e261c189d89473 0x135a02ac73100a9)) (q (w 0xff2398c42d023a 0x28e43534f8b83e2 0x3e36022843c9473 0xffa7c7c63d13b1) (w 0xbbc75a43298652 0x3cc19b4eb58fba 0xeec3e586e69f23 0x294a7c9c567022a))) (q (q (w 0x3e4c2b389690bc6 0xffa4b4c1150776 0x28241fb49b19362 0xfc21e4a0992b6) (w 0x3e5e011823a9f2b 0x329226dc56709b5 0x4c45894f998e7a 0x532589c4af0646)) (q (w 0xed43714f9b9842 0x3e7e23684d29f3b 0x1b827d0c0510e79 0xbbc1fb46658cca) (w 0x16a42918c249f47 0x44c39f4fa58b4a 0x11443114fa78212 0x3eae61285a89f53)))) (q (q (q (w 0xa7e339829f0cd5 0x2cf25c6cb8d0d4d 0x1a9c4098fad92ea 0x26de29889b69f5f) (w 0xae08a802b068d 0x1e227d8c3af07f1 0x37127d9c3bf076a 0xfda7dac71d0a9a)) (q (w 0x25d44dd4fb7941a 0x11c623889d89f73 0x109a3f8c7f10d4d 0x7cc6f64fbb803a) (w 0xb401882789bdb 0x161c79c4fbd8862 0x1cfc21684d69e73 0xb54132442d9f4e))) (q (q (w 0x39fc1f481c7007a 0x1b8273fc58703f6 0x3a527dfc4d308ea 0x8c07f4e958736) (w 0x9ea7e0cc7918fe 0x31d44794fc380a6 0x26fa7e2c8cf1126 0x178c1a44fc7874e)) (q (w 0x2aac1ac4fc98dc6 0x2aae38e841713ea 0x234444a8f391205 0x234460188949f97) (w 0x3f3e0758a029f9b 0x106a6d1c39b1b45 0x21ba7e8c39b0e3a 0x3d3e42c886d1e9e))))))) (q (q (q (q (q (q (w 0x17e26e5c6b51b95 0x2a0c20a4fd384c2 0xf341e982969fab 0x9ea7ecc3531faf) (w 0x3f42009c00f0026 0xdec1964fdb842e 0x320c5554fdd8442 0x320e1ea84149557)) (q (w 0x11a7efc6310bb5 0x153443d4fe18106 0xef43c24fe391f2 0x153443843b38766) (w 0x1c6c4744fe59146 0x7c73e4fe78e32 0x3fa61eb8c649cfb 0x3da62e586471ed1))) (q (q (w 0x17aa7f5c3d70df1 0x28a45e845eb8486 0x3fb618d8b1f0ef2 0x3c2a7f7c68b0ba9) (w 0x18242ea4ff18caa 0x3fd6318823a9fe7 0x3fca7fbc2ef0ce9 0xa846214ff38b96)) (q (w 0x89e15182269887 0xd5a7fcc11f0011 0x300c4454ffb826e 0x1e227fec87710e2) (w 0x5b40584fff876e 0x5b61cb83d08163 0x3532800c4190836 0x400417b83031592)))) (q (q (q (w 0x400e0818162a003 0x1042802c6170505 0x2722803c3cf1392 0xcf419b89f1063a) (w 0x272420c49f18736 0x385c115828aa013 0x403677189c8a017 0xf344e4500f9fa2)) (q (w 0x304a1e6c41b082a 0xf341c78bed1392 0x36ce1f58db29827 0xfac14b501194b2) (w 0x2441b381c6a027 0x18c44dc4091824a 0x38be3068e2e86cf 0x40561b9837b0f11))) (q (q (w 0x307a80bc1ed1069 0x7f441a501987d6 0x82441b501b83ea 0x328a80dd01b10e2) (w 0x2ad2808c7012022 0x8bc717501d845e 0x40063889000a03f 0x279a685ca071a15)) (q (w 0x40861f38a071596 0x6dc1ca82f90141 0x408e03881a1034e 0xa5a4f6c12b13d9) (w 0xa5a812c2fb060e 0x68c03a902782ea 0xa5a814c395034e 0x2172815c3e507be))))) (q (q (q (q (w 0x12142cc4f4f9e9e 0x112a816cc1f15d6 0x1a12817c58d0b2a 0xe4c52c90250c9e) (w 0x18ac36a86d708ae 0x40bc80850318d6a 0x2a9a818c7012062 0x5cc4e5503383e6)) (q (w 0x272e52c86d882e7 0x40d607280f50011 0xc6c4ee503790a6 0x40e6295888a93bb) (w 0x30c0698a031115 0x40f618d8e70a077 0x3cfc7d3846d0885 0x51406b85a91882))) (q (q (w 0x5d4803503f8ace 0x22820c1a3200f 0xc3c03f50438166 0x41040cf841108ca) (w 0x22820d007079e 0x35c41ab50458262 0x27ec52c824f07ca 0x9547fd50479042)) (q (w 0xe6c5c389e89ff7 0x1740928160a093 0x5ce08f8172a097 0x3b3420d8303079d) (w 0x3b3630b82888607 0x413606480d70e7d 0x413e7fd90451409 0x3d1a828c3e51409)))) (q (q (q (w 0x1712829ce9716ce 0x3fba82ac7190936 0x3fbe4b086170c4a 0xab282bc05d0011) (w 0xbdc1ce42ad97da 0x17e21e6c3cd16e2 0x17da772c6131dca 0x34c435505996ce)) (q (w 0x2b34339505b910e 0x22040698864a0bb 0x135481f84d2a0bf 0xfc281fca81135e) (w 0x418618d87791fb2 0x3c6275cceb91591 0x4ac07f4f198e3e 0x2c72831c0b30006))) (q (q (w 0x3ae2832c33714b2 0x1bfc4cd4eb98636 0x2a044178b3c9337 0xc1c7b38288a0cf) (w 0xb6c5b38481052e 0xd5c3098957135a 0x41a61aa83210d26 0x1ab214cc29913b1)) (q (w 0x8ac573506b8c26 0x250c4f39040a0db 0x192c2fb49e78732 0x41be251844aa083) (w 0x30b614b8aa11859 0x34d23a2c7451b41 0x41c608d856903be 0x1a12839c58520a9)))))) (q (q (q (q (q (w 0x1b4c17d90758ca2 0x16c633507794b2 0x189430b85d698cf 0x2df61d38b7ca0f3) (w 0x2ba283dc631052d 0xb2c52c8e8b174e 0x2962574c2870516 0x23fa745c33d2032)) (q (w 0x18c82b50198d36 0x41fe56385d6a0fb 0x2b2c19e50818bb2 0x1cdc7b0508381d6) (w 0x421e34f8900a10b 0xe4c1cd8e8b1021 0x1ee44074e8b867a 0x2ba61178ae8a113))) (q (q (w 0x423673c908ba0fa 0x423e84390190c32 0x21ec4ea83a7170d 0x18d24eac0c301a6) (w 0x175c15b845f1e32 0x18645d4833d0bb2 0x945634b87845e 0x237a563c5d90bae)) (q (w 0x1c5484348df8d3e 0x1ac435685071e33 0x406426784b70c32 0xc744e2508fa11e) (w 0x319a4e2c337067a 0x10ac4cf4c67860a 0x34d24cfc565091e 0x187c7ba509183b2)))) (q (q (q (w 0x424e34f89249eeb 0x425629d854b0895 0x2302848c5692121 0xe8445f508fa11e) (w 0x17ec494509790ea 0x426e17283fca133 0x1bf284ec1e312a1 0x109c52a509f8cb2)) (q (w 0x2d7e35a8b5ea143 0x422a1e6c2130799 0x41e2845ce790c2e 0x1db437e50a38b96) (w 0x95c77250a5838e 0x3a5c02185cb1dcb 0x42a6351908ea14f 0x39c41ab86ed12ad))) (q (q (w 0x15a46f446ed84ae 0x42ae5b080089ce3 0x3d6a376c6130dd9 0x12542d550ad8ad2) (w 0x1cdc1d950af83de 0x42ce1f28358a163 0x237485ac97f1141 0x42e60eb814ca16f)) (q (w 0x382285dc12106a9 0x10a47034e098b0e 0x42f624a86729c0f 0x26cc0f982f307f9) (w 0x1e624d9c49503e6 0x15242254799861e 0x10ec2fe50bf8a72 0x3ffe1d88ffea183))))) (q (q (q (q (w 0x430e32a83eb15d5 0xe7c1c783cf2011 0x352a804c1ff0606 0xbdc4fa50c58782) (w 0x43262ba8f5aa18f 0x1a4c1909041052d 0x24da865d02b06b2 0x22842ae856718ea)) (q (w 0x417481950cd8ad2 0x38fa819c49505e6 0x43c85c50cf8f42 0x43461ca86d8a173) (w 0x2b363358acd0b51 0x159c08d8a4918ad 0x434e66081b29493 0x37d286ac2cd13e9))) (q (q (w 0x12241f750d78a0e 0x2d1a1f7c657090a 0xb5c16d82dd1482 0x3d4c37c50d98cbe) (w 0xe841058d4ca1b7 0x3536481887b1bae 0x144437a867719cd 0x33ac4c785570892)) (q (w 0x19de30586b51372 0x1ad437b8485183d 0x43763058a0a9baf 0xcf419b868f1ac9) (w 0x1ab4460839b1acb 0x18e45248894a1bf 0x23f447d83cf11a2 0x35f43058b391b2a)))) (q (q (q (w 0x240c1cd84150836 0x437c460898b02be 0x217c3528d3f0d5a 0xc74598415f8d46) (w 0x292659c82970d72 0x23040c5839b0ced 0x34fc28186df1a9a 0x57c36f8f4f1416)) (q (w 0x57e35186c3096e 0x155c224851119cd 0x33ac36c8d6501d6 0x238a2abc60b0d6a) (w 0xfbc86c415f82be 0x2cc66a78cde8cef 0x2ab20afcaf102bd 0x7bc7624aad83de))) (q (q (w 0x4541218a9a95e3 0x10a411e8b469a9b 0x10641c783089a9f 0x3b161ea8203171e) (w 0x2d6a86cc5071a7d 0x16dc35750df8e2e 0x30c4608eab2092 0xbf452445b78e2e)) (q (w 0x29261cd82191fa2 0x90c5ef8c93029d 0x3c2446888fb022a 0x1ab46be8a490286) (w 0x436486f85b71182 0x1c5c0a184cf096e 0x2cca2dbc8ad0d46 0x8d42e78fd91f6a)))))))) (q (q (q (q (q (q (q (w 0xc6c63c8c7f0566 0x50c25b88c10736 0x16dc86c87170d5a 0x42a426784b70d46) (w 0x259a0afc15f0286 0x16de0878575039a 0x238a524c2d706ad 0xd9c605415f82be)) (q (w 0xd9e60f83eb14b2 0x3104026848f1901 0x54469a85a918d2 0x1fa43f0876701ae) (w 0x1f862b384d51296 0x34fa599c2d70cb9 0x17fc54f4c0b8a06 0xf3a0afc8e302be))) (q (q (w 0x310636b84130c5a 0x175c1cf839b1d1d 0x1a8c4654c938baa 0x320e0ff8c829d1f) (w 0x57e34d815f11fd 0x3aae2ea8ff50bb1 0x1a027e8c0410bf1 0x2fb420b4ff58c6e)) (q (w 0x4366662830aa093 0x235a870cc011159 0x195469d50e392fe 0x40b269dcf5317da) (w 0x3d4c4c78c1f0a22 0x40b632a85f68a23 0xa0a851c22f2145 0x8bc83689c9157e)))) (q (q (q (w 0x2cf2771c5cb1dc6 0x49c5e750e59062 0x1b403550e783fe 0x41642fc406b832a) (w 0x6562b3897c80db 0x65282ccfd706a1 0x18bc4dc4195822a 0x3b1e7638346a1d3)) (q (w 0x431c20b50eb8c72 0x1e463c8832ca18f 0x40b614b8abf2059 0xa5a876c62d052d) (w 0xb2c34050ef87c6 0xa5a879d04121e3 0x193c74e4b919722 0x19fa87ac3950752))) (q (q (w 0xb5c87850f78ca2 0x43e68178c74a1e3 0x18542e58f171ad5 0x43ee0f188809e2f) (w 0x150635b85410db5 0x404a703c23d1c0d 0x3c4c412501387c6 0x2e6c34585d50bae)) (q (w 0x209630a86250e26 0x434a6b3c6091acd 0x18742f850d38d16 0x197457545f18dba) (w 0x43fe81587aca1fb 0x41ea880c12702cd 0x40ac5c8507b8d72 0x1b525c8c6db0c62))))) (q (q (q (q (w 0x352a2aac62f0aaa 0x361a6a5cf7114a2 0x1e2c7d546778cee 0x440e22887fc9f57) (w 0x932882c04d02a1 0xa84139827b0c06 0x1cf41df87731f66 0x44c0a383fd07fe)) (q (w 0x35c3f087b70efa 0x7c481f8ce30192 0x159c0af82ef0d86 0x9360018b308193) (w 0x2a2139c7971fb9 0x41ec36e477d8422 0x43f23cbc3950db2 0xd7c1d5503f9bae))) (q (q (w 0x43f68818e46a0f7 0x3aaa881c25d2165 0xabc2ed5107884e 0x442e1048160a213) (w 0x2d6a886c2e52029 0x19545b4510f8e2a 0xef473d83b2a223 0x18ec7c743b38772)) (q (w 0x145e28b81888c77 0x430273dc4370bf1 0x3e3e049808f05ba 0x207a61fc021187d) (w 0x13d428c481f8636 0x2f3618d8bcc8a33 0x1a227c3c4f11f0d 0x10046ca46898e32)))) (q (q (q (w 0x36563008bc68803 0x3dca7bbc6051eed 0x2b2c6164f7389e6 0x2c606580b0985b) (w 0x242065c70121e9 0x7fc1814091800e 0xfbe32983ee8607 0x3e3a771c60d1dc5)) (q (w 0x1a3c5424f8f85aa 0x401e0fc9006950b 0x277a237c46f1f3d 0x154c6b050c1874e) (w 0x35861d380f9067a 0x319a87ac7151681 0x11240484c6783ee 0x37e06f81728123))) (q (q (w 0x16da0b9c1f913cd 0x43c84849e781a6 0xe561ca8b90a123 0x240a5c8c1f72045) (w 0x3a92811c60b1416 0xd4a7f8cc1f1fe2 0x8d407f902b0166 0xc6c55a82b3066e)) (q (w 0x2b740818bbc81ff 0x281a889c37114b2 0x2eec6c08bd91bb2 0x240c6ecc31b0dfe) (w 0x1d7288ad02315b6 0x18dc794511794c2 0x4546a68ec70aba 0xd9c4084d4d8486)))))) (q (q (q (q (q (w 0x17fc6a688fa9023 0x22b4468885f1416 0x353681191151206 0x21ea1f1c3e3198d) (w 0x27ce28f852b13e6 0xd9c3db855d19d9 0x41c40f5889507fe 0xdc41d382ef10f6)) (q (w 0x27cc6b4855711fa 0x282c4c588ad11a2 0x12dc6a68d2f1cd6 0x240c37f86b502be) (w 0xd9a2abcadb222a 0x2dc0044ced8b0e 0xa5c15986b914fe 0x35e45a38a5d18ee))) (q (q (w 0x361c7658bb916ce 0xc6c36f860b0b96 0x1c5447c42b39cee 0xace159860b0d5a) (w 0x29764c68d1711f1 0xace56d82b30aad 0x40ac44e8e65113d 0x296455a8d7d046a)) (q (w 0x40c5de8941075e 0x159c0f890ad12ce 0x1fa43f74d4d82be 0x3f3c47e887b1f5a) (w 0x35346be88fb10be 0x25023f7c15f0ace 0x2a246cd8d712056 0x35e60f191129a9b)))) (q (q (q (w 0xbbc6a6888101fe 0x35f40a189211136 0x2ad42e786dc9a9b 0x21ea732c3a70a9a) (w 0xbbc73280ff1af2 0x1c54356889511fa 0x50c8648d7d1a9a 0x29743f7815f096e)) (q (w 0x155c56d82b30fde 0xace168829681ff 0x15742e284591e69 0x1b7465c897d1082) (w 0x3f8c1d38f0f03f6 0x432444a83bb10f6 0x45477688f90e2a 0x253c4ac47ef82be))) (q (q (w 0x4543f781e314bb 0x1fbe0af88d10776 0x18e430185670dd1 0x17c02c80088dd3) (w 0x1ba44c686ae9973 0xeec5ad88fb0486 0x57c6be88fd0fde 0x2b6c2ab80ff11a2)) (q (w 0xfd42678676931b 0x7f477681030dbe 0x159c1dd89b31082 0x25fc44a871511f2) (w 0x1ba26a6c15f11fa 0x23e46a688fb0486 0x35f447e898d0e2a 0x23441dd87ef10be))))) (q (q (q (q (w 0x155c56d815f01fe 0x1ae487640ff915a 0xa5a2abc6d90dba 0xe5434586b920da) (w 0x3fe85480fe8dd3 0x43123f7c22f20f1 0x1a3c1ac498d8aea 0x35e634586da9a9b)) (q (w 0x3b1a732c2a70cd9 0x3ca612186390c06 0x3f8e08a83bb14b9 0x1f0a400c8010c85) (w 0x3fc47f42418482 0x43e462e89b881ff 0x4411247c38d6a 0x9e413a83b10702))) (q (q (w 0x1dfc1fe83ff1a0a 0x16943f987b90f42 0x9d2112c24303d6 0x78c0a64c5d8c06) (w 0x22143f088729a0b 0x280c361903b01a6 0x14ac69a47e18186 0x1f8443788530ace)) (q (w 0x214a3f0c0c31406 0x1f8481dc1eb03e2 0x3bb23f0c10320be 0x35c43b888b01b6) (w 0x90c52140d781a6 0x22a406488da81b7 0x1f841f840c991c2 0x30c35787131406)))) (q (q (q (w 0x20923f0c15f07ea 0xc9c06b83a7096e 0x3bb448140d782be 0x57c06b80c9022a) (w 0x12dc28387e110be 0x3fc56d88f9099e 0x4ac5e680088193 0x2b6c1fa83f10242)) (q (w 0x32407f80c302be 0x19dc6a588fa81af 0x23f44d9884103fa 0x40c1dd83f5112a) (w 0x23441dd897d12fe 0x22b40af8567099e 0x35c47c89031afa 0x2042064c8ff0192))) (q (q (w 0xbbc11240d78dfe 0x27cc47e887b11f6 0x234443d80cd02be 0xe9c5ec80d70aba) (w 0x35a46b2860b0726 0x3fc06186ad0bfe 0x2b6c0af83f50d6a 0x23fc45680c90dfe)) (q (w 0x16541f5909e819b 0x1bfc5ad8dd8844b 0x182c3298a908cef 0xc7462747e18b96) (w 0x15743bd80d704ea 0x180c1a48a9b0f3a 0xebc3f0891f0486 0x3c3c2aa844b1bae))))))) (q (q (q (q (q (q (w 0x219482f8115074e 0xfd437f86b50186 0x35a449082ef11ae 0x262c73540d782be) (w 0x3fc56d867701ae 0x32406689231166 0x3364ea885e8193 0xd2206bcadf10bd)) (q (w 0x23f4121895b14a2 0x32406680fe82bf 0x3260648d2115b6 0x2efa066c3bb1a95) (w 0x32447f40ff8c82 0x190616686fa8193 0xf041fe89bd09a9 0x19de08781d70aea))) (q (q (w 0xfc2408c80b0f39 0x1c4c35948259452 0x32685480c88d67 0x26ce17582e50f15) (w 0x247a4deca591389 0x24b24e2c8b30c0a 0x1b9a4eac8bb0c0a 0x159c5328ab91c0e)) (q (w 0x27ce40989751296 0x322521c455084d 0xeec4f940c98d36 0x2946349835293e7) (w 0x2a462e58e911acd 0x18dc1ac83af0dcd 0x40c2fc85fb0d26 0x25d453284d50852)))) (q (q (q (w 0xa5a54dc5671296 0x1b6256fca5918a2 0xc848164c4f8d16 0x352e16d905298a3) (w 0x359647e860111f5 0x23fc47a8e8d11f1 0x3ecc07f87889bb3 0x381e084896681ff)) (q (w 0xdce1b9837b01fd 0x318e3df8c6309a5 0x21ea1b9d10d06e5 0x3c3e36c8e918aa6) (w 0x414e47c87151bb1 0x1b847d982731061 0x159c7038bbf0e7a 0x14402682ef03e2))) (q (q (w 0x3f747998faa84e7 0x1d9c4ff89750fe6 0xed41df875f0eba 0x159c1398bbf02a6) (w 0x3a4c25e850684e7 0x9ca25ec6b30c4a 0x3c3a139c2ef03e2 0x29c2359c37106fa)) (q (w 0x31d4196902f043e 0x43c3d8889513fe 0x1bfc3598add07fe 0x23d413989030d6a) (w 0x12f447e82ef11a2 0x167c0f88d870c6e 0x182c2e580c9099e 0x12f47468f1684e7))))) (q (q (q (q (w 0x182c38986251d26 0x3241399052897b 0x230445688ff0c16 0x41742d4427390be) (w 0x29c60738b028d67 0x238a581c3d71bad 0x9cc3058e93953e 0x37162a98dc484e7)) (q (w 0x23fa69dcd3b131d 0x8c266427384e6 0x27d2787c42515e6 0x112a78bc41705fa) (w 0x159c5424fab88ee 0x31ee63d8152950b 0x22f282ec69d1181 0x1f3c4b748bd8d3a))) (q (q (w 0x417413947cf8d6a 0x25be34e88be84e7 0x233282fc69d1185 0x97414b509f8d3a) (w 0x431634e8858a15b 0x249a864c6311b2d 0xff2876c7190e02 0x44367d983f9221a)) (q (w 0x444e03880f7034d 0x5dc0db8f370145 0x445604581c6836f 0x22c0e384790151) (w 0x18bc21085daa233 0x1c742a28f16a237 0x105486a841aa23b 0x24343098a6aa1ab)))) (q (q (q (w 0x41a2535c0c9099e 0x433288fc2570dda 0x10c4d650cda0d6 0x447a4d6c6131dca) (w 0x1ea2772c4cf214e 0x1f7c49b428f851e 0x10a431b87c309a6 0x3d6c74b8f471142)) (q (w 0x1ea6866906b11de 0x432c1ac8c510e59 0x40c08788a12056 0x41b4214896504ae) (w 0x7c42e5860d1d2e 0x9cc3d48ee511de 0x43e474482848f87 0x41e488d84811ece))) (q (q (w 0x172c3068e971e8e 0x41ac4778f5b1142 0x87c12b84cf219a 0xb3414b47df865a) (w 0x1b3c2e58f6a92cb 0xdc4196821f0fbe 0x1f0e1398a6b0f86 0xa5c1d581f71675)) (q (w 0xd641908f55056e 0xfe404f83af109a 0x12343d4837107fe 0x228402481030a3e) (w 0x54c0a685a50b52 0x41ac47781f12172 0x265a1d5c257219a 0x40c0a681f11536)))))) (q (q (q (q (q (w 0x95c2678613223e 0x26bc3d883ab11fe 0x1e3c3ca89ff0eca 0xeae13986c30f86) (w 0x184c50590a720d1 0x95c26783ab1246 0xeae46888c104e6 0x1e3e47f871520d5)) (q (w 0x2e423d4ceb71c45 0x184c77547c381ee 0x9cc3c783aa8fbf 0x1e3e38b906a8757) (w 0xeae13983ab11fe 0x2bca535c2eb1f65 0xeaa59dc5cb0462 0x1843e143aba0ba))) (q (q (w 0x18609b81310012 0x1f0e2a2854d10f9 0x6da5c8cd4b1e8d 0x1e220dbc07103f6) (w 0xffa628c3750702 0x143a535c3f914d6 0xe1c3c4450f8ae2 0x161c7f8437986f2)) (q (w 0x40521c3c6b50e06 0x15c68868a6b051a 0x318c2b84d4b8e7a 0x16c7f045718ace) (w 0x3ade1d590c49c47 0x21ac30989890d61 0x32413983ab1d6e 0xeae0738b0684e7)))) (q (q (q (w 0x2c1e47787df11c9 0x24da75bc115143d 0x225a772c8a1070e 0x3b947758911070e) (w 0x42e468287c30c1a 0x1f7c77243878192 0x1c545af47c38a8a 0x1f0c4868911112e)) (q (w 0x1f7474f87c7075e 0x45458383870eba 0x36646f143878192 0xa6c1ff47c3924e) (w 0x414a14dc37b065a 0x417406488ff0c26 0x1f7e13981151b5e 0x1dc412580311b41))) (q (q (w 0x7c414d80318f0a 0x27fc13585df1246 0x1d943db894b0ebe 0xd1c74f83b70762) (w 0x1d743ee8e3f070e 0x9cc82e81150fbe 0x45401883468497 0xa6c74f83b70762)) (q (w 0xe1c12587c303e2 0x1edc74f8e3f075e 0x1d944ff87dd1296 0x177c3ef875f0eba) (w 0x9cc135905d022a 0x92e2b38eb68063 0x23fa018c03111c5 0x71214dc71d20d6))))) (q (q (q (q (w 0x11ec23c82df204e 0x1dc38d8387894e 0xf3c05080a9218e 0x2412c8c670106) (w 0x154c88983ab061e 0x221c42688a10742 0x72c0f281ef03b2 0x4540a7814d0092)) (q (w 0xa6c49180c9121a 0x1d7c125875c8ebf 0x297214dc29b1246 0x248c6eb81e5075e) (w 0x34ec443854515f6 0xa6c4cb8937154a 0xc41fa878f121a 0x32482e81150d86))) (q (q (w 0x408a018c8c104e6 0x36bc3ae87dd1c7e 0x23fc887811511f2 0xa6e471905d04e6) (w 0x34ec3afcdd715f5 0x1f0e82e88fe8ee3 0x37623efc4fd1be9 0x1c5c064905d0c16)) (q (w 0x29763e1859f0536 0x2d6443d838d1129 0x5340f281d90e2e 0xe3608a814f829e) (w 0x1d74583c94b1d65 0xe3608a838d16bf 0x23d438b87711205 0x1d743ee8e9f075e)))) (q (q (q (w 0x22b447c838d029e 0x9cc01880c9022a 0xc652e829b0f86 0x217a0a7c7150fbd) (w 0x154c86840318062 0x17dc240844a84e7 0x132c55f84210bf2 0x172c34686b90d6e)) (q (w 0x33044e1429b8c1a 0x25d4541868b0d1e 0x19ec4ab438d9296 0x1084225467b9eaa) (w 0x1f7e34e88fe8ee3 0x3540a5804d1a95 0x1a74486414b818e 0x297612e87969387))) (q (q (w 0x131a541c1f10fe1 0x5146a54cc18a16 0x352e06380d50226 0x3aca6ccc1132209) (w 0x447c3564dd9822a 0x133c8538e3f8c26 0x9ea772c8d10f86 0x53c47c43298652)) (q (w 0x3243059052829f 0xe527aac7c30d4a 0x97443d88950aa6 0x3443058a9b21a6) (w 0x2c1c087856712ea 0x23f40a588ac9537 0x1d743d781f102a2 0x43fa0a5ca9b11c6)))))))))) (q (q (q (q (q (q (q (w 0x212c0fb90290522 0x238a7adc885113e 0x147c7938f5b1a96 0x43c0a285a50b52) (w 0x1ebc3f4814b0206 0x159c06880c31536 0x3b943e1803111a2 0x1f0c26784bd1eaa)) (q (w 0x43e3e190df1dca 0x43c0a2c0c911e9 0x52e0a787c2821f 0x454776878f11c5) (w 0x298412084da829f 0x361a120c1151296 0x3d641e783f305b6 0x2ab4420820f1e2e))) (q (q (w 0x112c23582410eba 0x1ae435b84cb1e26 0xe846e286d90d1a 0x1c5c456887b0aa6) (w 0x52c776814f11c6 0x1f0c36f80c30bbe 0xc406380d501a2 0xc60878115067e)) (q (w 0x3243e1910f120d 0x133c86b414b8062 0x3bb447287170b3e 0x43c08a87c30296) (w 0x3fa018c0c90062 0x29ac177838106ea 0x43e1ec8f1681ff 0xffc1fc83b51949)))) (q (q (q (w 0xc601888c08297 0x1d3a0a7c2c9164d 0x2bba120c8a90056 0x1dfc19443f3822a) (w 0xc448143298f72 0x2304018c7df21ba 0x136e317844a897b 0x29ae010801d0145)) (q (w 0x217a54dc1f72051 0xbbc72944bd897a 0xbbc179883895df 0x352e04180a2964f) (w 0x4352042c0850141 0x46c4be4e538e3a 0x34b2772c3c912fb 0x15142e48ef512c6))) (q (q (w 0xcb24b1c71909fe 0xcaa3bbc27b0eee 0x12f43e18f558c16 0x3d662d781c68f87) (w 0xe327adc9c31185 0x21ec2a986d914ba 0xb4c5f6438d8ace 0x33f252ec4190836)) (q (w 0x12b42624cfd8c2a 0x3d4c6eb4f6b8a7a 0x3fc688b814c9fc3 0x185c57d864d0d01) (w 0x1662811ce690c4a 0x1bec29e86d31cba 0x259a2ccc64f1cd2 0x4540f2902781a2))))) (q (q (q (q (w 0x6fc2438596a0d3 0x182454841c38386 0x184450b44878c4a 0xf441858598942f) (w 0x28fc0e3459997da 0x28fe0449119037e 0x167c1cf838f0b31 0x166635a8b9b099e)) (q (w 0x36ca83cc64b052d 0xe3c22582970b1a 0x37341ee8dd1073e 0x1d7c4ce50a799ea) (w 0x429e1ee90a71192 0x176a862c2290669 0x431e11a8cff99fe 0x31041e7868f2189))) (q (q (w 0x27961cd831113ca 0x2e823e3c7dd0f8d 0x34fa620c1ff01e6 0xf4477850cb8a02) (w 0x12b434b4ef1873e 0x18b41558684a19b 0x2bc0d650d188f2 0xa4414983ec815f)) (q (w 0xfb67788dcc835b 0x1dc23c8c79102a5 0x37364b08fef0d6e 0x361a778c60b1bcd) (w 0x85c4b14fef8caa 0x41542428684a1a7 0x3e5c26550558936 0xc2c83a4f978bb6)))) (q (q (q (w 0x293a83ac38f17da 0x43463268e9d21a2 0x427a86bc5791b79 0x36ca86ec5451cd2) (w 0x39a448150f98b2a 0x155a886c545220b 0x394414b455797da 0x1a2c35c906d204a)) (q (w 0x25846e686170c4a 0x1a744644e518a8a 0x44662bc844aa21f 0x2123a2c2430e89) (w 0x3bd2042c00900b2 0x41ea88fc4ff042e 0x11ec71b895f1322 0x13fc77a85bf041a))) (q (q (w 0x2e40c3507b8b06 0x17f20c3c1c7038a 0x10de32b825f086e 0x27a4117868f0669) (w 0x2cc07e51218736 0x44963468e6ea247 0x383e27e85451c1d 0x2fde35b8bf71ed5)) (q (w 0x365c36c85cd2249 0x38ec73745cd8a8a 0x38ee2a2877109b6 0x39be27e85cd1dd5) (w 0x3dae47e860311f5 0x85c5c45125915a 0x44a678d8adea24f 0x3aae7558445084d)))))) (q (q (q (q (q (w 0x1662895c5830b8d 0x43e48774599a14e 0x163480850ef9ba2 0xa441808016a023) (w 0x220c0f28866a25b 0x39640e98852a25f 0x31447a64e598b4a 0x44c629785aa9e9b)) (q (w 0xedc171c2e307f9 0x33c7d34f4d9e9a 0x16663318598a267 0x21c289ac32711c6) (w 0x44de72c885503ca 0xf8a899d13315e1 0xf8e35a8dd121f2 0xf8c2258afb2021))) (q (q (w 0x22ec453888d19ea 0x11d44008430a023 0xd0c53285e3058e 0x3acc1dd811d0dce) (w 0xe04684411d8ace 0x472163c49913b2 0x10c63ee894b12ea 0x204c353826f14a5)) (q (w 0x159c1dd8f830862 0x1d6c64582c684df 0x1ee44d785a91e7e 0x25d4643881d1036) (w 0xefc17144758ace 0x22ec34e859885c7 0xe6c6ac48019156 0x43647fa4a5393ae)))) (q (q (q (w 0x229c2ff839b1342 0x1fac40a869d0d4e 0x3562684c6250b4a 0x74c42b888d1882) (w 0x294c28f8d0903ca 0x371443988010ace 0x2332400c6251156 0x294e34e88bf0b32)) (q (w 0x294e52991351205 0x275c684c39b1181 0x5a6e2c69d11c6 0x112a87cc0a7056a) (w 0x43643425075a0ea 0x189483a86e10c6e 0xa5a89cc54f0a7a 0x3314345868f218e))) (q (q (w 0x22c8968a591736 0x7a40e9883f1126 0x44e445f88790896 0x168c0e5848d0d3a) (w 0x154c29e854f0b4a 0x25d44d78dc50a3e 0x189435388131036 0x324a529ca530ace)) (q (w 0x18944b089d70d16 0xe6c54888c69927 0x19243404a918c4a 0x2a4486c8f070896) (w 0x324c29e854f0d3a 0x294c2ff860511c6 0x132a400c6251002 0x1a12199cc090666))))) (q (q (q (q (w 0x206c17089af1df6 0x44a2529c6a71936 0x21c4429897b177a 0x294c0f881eb10ee) (w 0x2cb437089bb0c6e 0x159c353881312ea 0x44a432490f294a7 0x1dc452985ff1e0e)) (q (w 0x41746af8333084a 0x1a3435b8371220a 0x18944b089d70d16 0x22a43e387e894a7) (w 0x404457d90d11ce2 0x3972548c51f1176 0x326c3f882e1075e 0x121c32688c70c0a))) (q (q (w 0xdc431288cd0896 0x231e3288a58890f 0xb844d78aa90d09 0x23363538c9b1036) (w 0x11dc71b85fb13a9 0x19fc52c82cd0596 0x231c46685ff0d02 0x147c31284870896)) (q (w 0x2a441b8854f0a7a 0x21c2243ca530d3a 0x222c43a8afb07c6 0xf8e2a981df03d6) (w 0xf8c24389b91205 0xf8e34e8a530c4a 0x1a9c2ff8ff50dc1 0x1fac1708975102a)))) (q (q (q (w 0x159c2d289b10fd2 0x127c18090f8890f 0x21c44278a590126 0x7ac0f9887515f6) (w 0xdc424381cb03be 0x153c2a9851f0d86 0x10a42fa8f06890f 0x205435385ff152e)) (q (w 0x16944d087eb0c6e 0x44b414b45fb8ace 0x33fc24f808b046a 0x21d457d8871109e) (w 0x72c0ef81eb03e6 0x3314345868f0bf6 0x1a741f184871736 0x294c28f85530a9e))) (q (q (w 0x23e431286c31002 0x121e6b8835887c7 0x25622fdc2151e2d 0x454468467f83ca) (w 0x21a455388329003 0x2bc408a883c918f 0x20f62b388c7029a 0x233642981e91065)) (q (w 0x23340f281ef109d 0x2686164866c92b3 0x1e1a4eac7fd13b2 0x3fe79f80ff0eb6) (w 0x318c3d187731885 0x238a2b8c02f0ae2 0x1e8e82e87738736 0x1a74529ce95212d))))))) (q (q (q (w 0x3d4c3af898e9523 0x2a5e45588bb131f 0x1442554cfe115f5 0xf8c26788ed214e) (w 0x1442604c69d0f46 0x16942ae8c53099e 0x147c353881b135e 0x302430386b50db2)) (q (w 0x224a288c7a3152e 0x16942ae856906ce 0x22fc353881b135e 0x1ad436c851f0a22) (w 0x2a5c60486070d3a 0x1e8c4c745118f46 0x224c8178366931f 0x263c45f887903a6))) (q (q (w 0x18bc2a9869d0a22 0x1e8c35a89b90db2 0x3c9c42545119206 0x2a5e1f188fc931f) (w 0x20f22fdc5fb1081 0xc244fa821b1716 0x33040618fd50826 0x17ec47d84bd1abe)) (q (w 0x1ae459e86e5075e 0x147c36c868d0d1e 0x25d44d785a5154e 0x2074409881b0ece) (w 0x22b454b86070d4e 0x159c1f186a5099e 0x2fdc7a30a22 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389360799403214108672004),(9,10920940892388331790341),(10,130868728892618215167950853),(11,515044718053547161499015979150),(20,959372835650085017),(21,11437373169105750794247),(24,76473081297118850762317849),(42,885524789128048197636),(48,5131994387723210348585350176366737),(53,47189460025184831154822283122685673489),(54,76775645027646455489609894),(61,4462669916623847844076646281920645),(66,435807790236709231395010084996),(72,67103020661321796974485639),(75,113260906021007),(87,28412155085388391460806675),(88,15975119075657098903571),(90,837758051981418645),(95,116010960257179),(96,968373436022988947),(100,16979255381),(101,9408979020801432281245),(102,38387564200847577683779625),(107,85772108210197),(108,38386530966984125631946777),(109,314467903397302783790098489373),(110,10330559509787811454981),(111,67103500276667713489936531),(127,479170744320658576623907704186891667767325),(135,5192923322692747399739599733645457),(140,1540282755446136851),(142,7748727313278246299640854676512823),(162,16980279383),(165,122113314269277611589181472),(167,111229919670200759126196271),(175,72540235113777322879426582),(182,1148524020670898357),(183,8302021240249378193558),(184,314470926191642825358326612016),(185,7121258456903845126292),(193,8043649699386536173714),(195,549711270910478344857154977934),(200,824256598411124871),(202,4685909891718998056985),(203,544759509646406076895413289100),(214,864796144030818462),(217,9187550532977523703905),(219,557121078272726585324201902213),(224,68010268423848631332905102),(225,5152286702359477369278495146066070),(228,4503234731298638596562915014361230),(240,10330307299411780313096),(274,1148555357825917087),(275,1315111018065862660),(288,51511276651187503491356198320379863044),(293,15237582615368918556697),(294,591805464999363113123472277637),(311,2576165635006771215276648446631968),(313,9445872513898264248477),(327,38083487868852574695555102),(332,6382978816356022435886),(333,626473528496969908161036492948),(335,13577312605488242360365),(342,5192923328738372644510174840881296),(345,131404123218092),(352,1720444882952527919),(353,1148557009039663292),(355,435580040676359656247212400921630971502617),(369,11806488200064071442464),(372,2271852729299684337512623165022254),(385,9445602263832808644761),(388,106115355779217),(389,132504104681649),(394,77380144655278989489987729),(404,8782540869556344792471200375939080),(405,136904768659609),(409,5192923327529446914987331302170805),(416,19647332212727234408218646),(435,9445881522747390468255),(437,124258908332187),(438,53199193175658590463164552),(441,1000293939306747561356342763552),(444,1819487788119474205),(451,2676394351554655409758035507679701945306816654),(454,562189010581277081353686930728143679053852),(458,76473782453554685089669277),(462,106115557081245),(469,66498779238544706425299091),(473,30830006760653594594369542),(482,1720444882952609823),(486,9445746381770603176093),(487,106115691282591),(488,140200686117036),(497,633901773564544892997450276951),(502,1153061709319905473),(503,591805161882311353947127013526),(504,9371810781190369230996),(505,819741999438700567),(509,2576145825245690521095919175467039),(512,869299743725363377),(534,123625283092460842499850244),(535,1468220762757849127),(536,124826276852661674932969527),(539,1040455772629491847),(545,224306412503116),(567,188022327484495),(568,33551012273072582468943916),(570,562209112598835053354228664290724756561945),(575,972895731106570390),(579,7010587004609114660996),(588,4132476041012858945552),(604,11843246591219194896409),(606,1139537711398584407),(621,139104127500494),(624,864776896871931929),(647,15495837029652341907482),(648,42540427869408550903957455588328923200),(651,1004404982089474194),(652,999917329071923353),(672,1139540462795194525),(682,1153060609606656157),(683,9445872508950931841198),(688,1783495277937418316),(694,12986944721041146249247),(696,42525993933687382144424059856048473111961776781516883508611711712857614873126615495442455),(697,1540281106178498585),(716,5192928284428313553112348198887476),(717,9371954918370355814558),(731,4685864824934183936020),(742,77380587557299986947023036),(744,8597155632980245651604),(757,108202919607636518030991401),(758,131407277514886),(760,42540427859497473290610255070610833456),(765,348491185106194856562555375273214483103776),(797,34156250045217882449068076),(800,9445881514501053227183),(816,5152328797761643523430703074508974),(818,14093884491596496093265),(827,4685864843627156725785),(829,5192923329041268353362563037552806),(830,77682782190773638266167432),(831,84628386433217747979804692),(836,9335137996365679403184),(857,279807698175895012607363776544),(863,1017933926738911410),(884,626467785693331714423955644573),(886,77682892871240829436764310),(920,1540287703248461831),(921,4685909874125201203225),(922,216055242866692),(923,218254266122244),(924,1153027620096827559),(925,213858904293420),(926,222652312633348),(927,224851335888900),(928,959366236768223379),(929,756695457309204614),(930,31435871731111196889522201),(931,18740379517029239962648584),(932,216057927548972),(933,11843318661460032880688),(934,15200680120022714261529),(935,1475820599486753849348),(937,2292152472784079615701248995540996),(939,213861052039244),(940,7969808679346279424133),(941,12987079838376621506589),(943,9445881522747323621566),(944,3449113),(946,3514649),(947,3547417),(948,3547421),(949,8523395679382683246727),(950,131957436235919),(951,161079661477892),(952,119861063303365),(953,139100905971776),(955,257509664014224383754369138696),(956,99517749108884),(957,3481897),(958,68009751991577410062631048),(959,3547433),(960,216060075294796),(961,191870819483724),(962,217707194990636),(963,222657145061452),(964,222105241501740),(965,224854020571180),(967,1139547610426122409),(968,18135842811238431282331656),(971,1153060607593136285),(972,58337607596429223751049361),(973,1337586683192983560),(975,1121528813937500375),(976,3547447),(977,139100905480256),(978,3350845),(980,4685864843627962032153),(981,3350847),(982,1040435979809554582),(988,3547457),(989,3252551),(990,3219781),(991,3318087),(992,1148557006153900192),(993,1139537713613406295),(994,1134992872366907445),(995,1860034479222349855),(996,217709342736460),(997,210560637919254),(998,140202833862860),(999,1153061709319733421),(1000,1148557009375576286),(1003,972894631594926228),(1004,136904768676053),(1005,3449175),(1006,3383607),(1007,2031669),(1008,140204444541135),(1009,99517144924307),(1010,307037240588872628475169177628),(1011,1148518522240204950),(1015,1139543212043968681),(1016,4464580475937247166496),(1018,3383655),(1019,3137895),(1020,3481959),(1022,4575283472122610548780),(1024,100061396803607),(1025,117108257235078),(1029,3481969),(1030,77379554463065167451390111),(1032,3023159),(1034,3449209),(1035,1148550409084117152),(1039,959367338091946117),(1040,824258248953725061),(1041,3121473),(1042,76773873919511504941645956),(1043,3137905),(1044,8191327264456335212694),(1063,8154420226473410658320),(1106,1144031963700273247),(1118,100067638714422),(1123,871582328814543361366133309464),(1126,5756068777312087449624),(1135,138550679609398),(1173,9298194926832661831741),(1180,1157494381789184064),(1181,2892073),(1182,1265564827913945120),(1183,99517413433477),(1184,104465887043734),(1185,846776247090651269),(1186,1720444882952577055),(1187,869294245831483545),(1188,9408812373322977894598),(1189,3383639),(1190,1265545583842869270),(1191,154485544902678),(1192,2287643980713353723924),(1193,1400689309610598431),(1194,131401304367238),(1195,1071984270166614182),(1196,547233878420101337822865924129),(1197,1720444884228038718),(1198,7859263343236157448361),(1199,1153061708313116883),(1200,1153060609606951132),(1201,9335137992516583030937),(1202,105015844151468),(1203,3468379716618840883220),(1204,38387195238940657437827097),(1205,77380587570808037050065044),(1206,77380144799411771899838671),(1207,105565196853312),(1208,9408812373322977501337),(1209,99516071190662),(1210,3383679),(1211,56826191963905616159858828),(1212,716156463526068356),(1213,87421443301508),(1214,4685896380920115945503),(1215,69824827285535),(1216,1148557009912430812),(1217,7969862721992052097160),(1218,136903761535060),(1219,119307280253012),(1220,119305065365528),(1221,119307280253024),(1222,115457101755155196991250463),(1223,1080943082923106385),(1224,8302025742199402438809),(1225,9150310206077084893214),(1226,257511175503540295367743766536),(1227,1157494381789249600),(1228,8117432152838212812864),(1229,1148557009912299708),(1230,1148557007965921461),(1231,34155954870289456265691158),(1232,111225344855152481020543023),(1233,38387564200849228897583136),(1234,1148557009912398040),(1235,111225640025578959729721392),(1236,1148518521434792086),(1237,1148518522240098454),(1238,75264155684703895750516887),(1239,3514721),(1240,29319919527907518755242016),(1241,1842034374364053553),(1242,9187491976835109216406),(1243,12987070831177568067609),(1244,1153061709319864508),(1245,1720444882952658999),(1246,1139510223205376148),(1247,1148557008301686972),(1248,2629943),(1249,136353669611573),(1250,8486511172590022500448),(1251,689132662241525788),(1252,106115355779241),(1253,9445872513898734067886),(1254,500954135271504611083693451522241779335200),(1255,6198795141428650868776),(1256,117108257234996),(1257,84122639433780),(1258,500916249433725888358636523865080875843628),(1259,1153060609002799292),(1260,3320765255823988736044),(1261,17181638776),(1262,824258248953741447),(1263,103366241001619),(1264,117110606307475),(1265,959366236432547972),(1266,77380587593311189430771871),(1267,4685864854621132136473),(1268,9445872513898734166197),(1269,990910129817165977),(1270,855784545856987271),(1271,869295344739147911),(1272,9408978994412616229012),(1273,933476915841682148304714473527),(1275,1139528917520195737),(1276,121510330744989),(1277,103366375415956),(1278,105015844151461),(1279,3416373),(1280,119307280253014),(1281,1139511323186667668),(1282,855784546259771542),(1283,140200551833772),(1284,38387564200831634563891248),(1285,140204713124072),(1286,21542936680),(1287,9335137974922719338656),(1288,8302007728899599098006),(1289,1139534415481462938),(1290,77380587521269540660576461),(1291,77380587593335931797897385),(1292,139103053660317),(1293,1148557008301629628),(1294,38387564200831634563792928),(1295,227055460081686),(1296,194070111248406),(1297,7969862734086948462728),(1298,968358042658717828),(1299,118207768879236),(1300,100615582834820),(1301,9445872482559699689625),(1302,4685765761687045324832),(1303,117110136283270),(1304,106389051217826614903808017),(1305,972894631594459269),(1306,8855482114753982767310),(1307,138548666081304),(1308,38387859353261304466300969),(1309,869298093920936096),(1310,824258248282652820),(1311,345764107516461582118808967110381446242440),(1312,5152286701149998147341654684778638),(1313,116562259910788),(1314,711652310518341665),(1315,7674552683927042113669),(1316,1076464776828543126),(1317,11806208974137992675345),(1318,11806488217657465503775),(1319,1153061709319880926),(1320,124807321936022),(1321,1139514613868953628),(1322,9298240004618700030148),(1323,76171182140357687318487176),(1324,139100905971886),(1325,3449129),(1326,9445872482559699771552),(1327,188029844250711),(1328,227052842434582),(1329,100617461989524),(1330,1540300898059345990),(1331,138548666343448),(1332,138552693424152),(1333,7674732831760427630725),(1334,1139531116677685405),(1335,99516876472454),(1336,1139529467276009619),(1337,139104932995241),(1338,1130533811484336284),(1339,62871706505693199774892168),(1340,106115020243117),(1341,117661971955765),(1342,194072325898302),(1343,1126024165750956215),(1344,3514711),(1345,36573843402994766265679897),(1346,115461676862963292083855447),(1347,855784546192687254),(1348,1139511323186667653),(1349,7010586990314388881432),(1350,1139534965237235890),(1351,116558433525784),(1352,1139514617694257180),(1353,29319919527907518889558048),(1354,9445818464106941382829),(1355,633901772937306030153258631255),(1356,1153058409375523029),(1357,76472675441731484377055377),(1358,9408965508355497320607),(1359,139104932921537),(1360,140204578291884),(1361,1441249191900184608),(1362,1148557007496159389),(1364,9445881522747323621569),(1365,42540427871886547525338012640223690902),(1366,10330613552982870114321),(1367,945824577541333385854440710188),(1368,1261090910939324436),(1369,66498890031610683836121220),(1370,103366375415972),(1371,10330424401798990340103),(1372,207262103035942),(1373,1445673074249875464),(1374,927853684095951003),(1375,1040433780048076967),(1376,7121298999746523037841),(1377,103366240927878),(1378,103366375415981),(1379,1044959372592316565),(1380,106115557138606),(1381,103915996954781),(1382,279807698323500492044639010848),(1383,279807093712985204193264795680),(1384,1157565308677881968),(1385,1157562001888608368),(1386,9408830389920510238877),(1387,100066161860671),(1388,2629913),(1389,1474645),(1390,19647258394216945212899348),(1391,9445872497403442348204),(1392,79172421296209),(1393,1139548159443697837),(1394,11437274089914821238809),(1395,1139538264241578148),(1396,1139538261221646472),(1397,1153061709319880894),(1398,117659824472149),(1399,299615645498825792032900194333),(1400,10330613552982870097937),(1401,1044959372659425413),(1402,117656267792479),(1403,1139532216055480524),(1404,8560307180826013089926),(1405,139103053717710),(1406,106389641590200916993515552),(1407,67103352950438941372235908),(1408,136903762026582),(1409,9445881522746383933623),(1410,10330415389651463372805),(1411,1860056471602651158),(1412,86867257270295),(1413,2064437),(1414,990910679572709509),(1415,9371909852130196578344),(1416,1126024165952250003),(1417,959367336615452819),(1418,7859137221553789517971),(1419,4868332964280174423327107244474504),(1420,136904768675993),(1421,66499000599473590939918484),(1422,76169411045732989051043988),(1423,99517748904069),(1424,720660062952030231),(1425,1044959372122824868),(1426,139654889193557),(1427,756683909819277361),(1428,972895731307806868),(1429,11806479192864883712025),(1430,1720444882482896927),(1431,9445602264933125587089),(1432,591805464999363113123472277638),(1433,1080995317645164711),(1434,9445881489759759761553),(1435,140754200305879),(1436,1153060604975915181),(1437,1044962121438535813),(1438,1720444884228038750),(1439,9445818439364976574623),(1440,140754200305877),(1441,136905372795105),(1442,136905372786913),(1443,136904701427878),(1444,963857191877664901),(1445,66497856833787026402869393),(1446,633897844481704544924962390160),(1447,136904298913985),(1448,8302007728900404797638),(1449,1013430327178879174),(1450,972895730301067411),(1451,118209782145156),(1452,79167588868105),(1453,17181909223),(1454,136904701649089),(1455,1265581320789745686),(1456,109413689344135),(1457,42540407589477549259031706479166587036),(1458,846777347407536262),(1459,1144046262788087982),(1460,1071984270166646959),(1461,8486452634044358377606),(1462,972869339471618183),(1463,7969808689242353901701),(1464,9445602261084499345565),(1465,314470925970277389024216006687),(1466,77380144799408473029337248),(1467,69520245214845787398537369),(1468,972865490711134341),(1469,16711999704),(1470,1139510222534189209),(1471,136904701649049),(1472,9445602264932722991264),(1473,1153027619626934417),(1474,1153027620096696465),(1475,9298280533164035481748),(1476,1139543209829392544),(1477,1040432131183337631),(1478,544992735825420310),(1479,9445602263833748177041),(1480,9372026980361433440425),(1481,1148524020133937318),(1482,1013431976379195542),(1483,103366240837765),(1484,126451958226985),(1485,1153060609606951100),(1486,8855473099851636269140),(1487,1044962122310688903),(1488,9445872482560035258516),(1489,7969952809929397239961),(1490,5213094309532466471032427897823368),(1491,124807187701924),(1492,124806717800596),(1493,968391031027835033),(1494,9445881521095975510191),(1495,77380587521266241387331744),(1496,1067447680156934276),(1497,1040432131183132807),(1498,869299744128032949),(1499,9298023808193663434908),(1500,131403921899695),(1501,9445881522744773197999),(1502,100617462079638),(1503,38387453479834795660148768),(1504,9335183005420965167254),(1505,963870386419851397),(1506,2576145825245948775514051426197536),(1507,111225861386506744800010288),(1508,1148555358832672879),(1509,1080943079768596521),(1510,100617461899397),(1511,9445602261084432236694),(1512,1148518522441531542),(1513,572004985794191382),(1514,8855301943827497287845),(1515,1148524020133961878),(1516,9445881522745175892149),(1517,136904298922177),(1518,6494006103054195196039),(1519,131951059410985),(1520,9445746381770133438623),(1521,17181909233),(1522,954848893111279751),(1523,104465887043719),(1524,9335065929974743187604),(1525,1148555909729329329),(1526,139101174472878),(1527,9445872506201682968733),(1528,130857454854342),(1529,7969952822021810364549),(1530,7969817686545936883860),(1531,77380587557297238369304789),(1532,1697892797807722528),(1533,9297978754048064987190),(1534,9445881516150320775340),(1535,138548934615101),(1536,131949516365865),(1537,1148518522441425049),(1538,9445818439364506919072),(1539,138004548583588),(1541,1139547610023469209),(1542,7896021713497137275014),(1543,1720444882482872351),(1544,11437373174605322436639),(1545,9445872482560169549984),(1546,1139534413736370321),(1547,453139858071396603970599354503),(1548,7047444454062500708488),(1549,103366241173637),(1550,1139547609352544449),(1551,1153061709319749822),(1552,1787959290313760772),(1553,1720444883154198590),(1554,1837530776884428881),(1555,1130522268155822230),(1556,10330320812410021150725),(1557,12986944727639021322271),(1558,9408654724793481027741),(1559,11806425149670160670752),(1560,7932901679850289528979),(1561,968373436358566035),(1562,4685909895569302077472),(1563,4685909893919564873760),(1564,1396149973036507155),(1565,968380035039117471),(1566,968380035039142047),(1567,108313439338637),(1568,77380587467210399864316057),(1570,869299739899117598),(1571,12986944727088862855199),(1572,119996218156261733401092121),(1573,1148540514956067020),(1574,9445881522746920779964),(1575,1153060608063275196),(1576,1819489987679600669),(1578,13208337187766832390185),(1579,14093884489946423025695),(1580,8117540287063797440669),(1581,9335025395928627847325),(1582,89464680079540369936924708),(1583,1823973793681547270),(1584,1720444884227965007),(1585,122416357268346466149736454),(1586,1148557008100139198),(1587,6383334645262242160775),(1588,12987016787981436035104),(1589,1824027674583752780),(1590,1396185707164459033),(1591,227057674731582),(1592,7969961827575153287318),(1593,118208171532420),(1594,9445881522747390484639),(1595,1139542110049312935),(1596,1139516820879220884),(1597,4464580457792821952520),(1598,77380661380308928101482672),(1599,1139516820879220900),(1600,2515249074903823188992562502352900),(1601,9445602263833748168857),(1602,77380587498746592842129556),(1603,1720444882952659003),(1604,990910129817288852),(1605,14094897809208430420000),(1606,108312969494662),(1607,11806479192865621934111),(1608,8523251546600273993878),(1610,257506036793989633953746812936),(1611,8523220018652223955007),(1612,8117535783463230546077),(1613,4464580475937112850464),(1614,7932955736241568268447),(1615,623989487689483388551901184148),(1616,9408979020803646857375),(1617,1148557009375428796),(1618,1819489987478298665),(1619,1139527815861141661),(1620,8892375605650314944687),(1621,1148548762098712766),(1622,8191327264458147291268),(1623,9408979020803646873781),(1624,1724914395572043808),(1625,999917329072046230),(1626,7748194933777994114737284432904236),(1627,19647332235236435579551764),(1628,84122438606985),(1629,1860056469454905366),(1630,1148550411030372524),(1631,959372835784401053),(1632,614085967448978315448291623060),(1633,7261652348774667755357265938145318),(1634,1153060609002537147),(1635,77380587633869974691815598),(1636,1121517267924459668),(1637,122609975935006),(1638,1148557009912430780),(1639,257506036793998641153001570312),(1640,138000857333908),(1641,8523368657784918950023),(1642,869294244891959444),(1643,1153027619625877520),(1644,77379074744117759553290256),(1645,72845455265533976401526924),(1646,2398355985748178763798),(1647,70126220951332925597876358),(1648,1855518784765689888),(1649,38386973832963681350451225),(1650,255035295425001063863829135382),(1651,77380661420845722727334094),(1652,77380661434356521609445582),(1653,1148557009912176828),(1654,9445881522747591794847),(1655,8523395679932774531204),(1656,38387564200849228897681440),(1657,66498484090639526938181777),(1658,9445881522748665798861),(1659,9445881521099398045855),(1660,959366238379032733),(1661,4685968444011913281567),(1662,140204444623064),(1664,7895918079571503816727),(1665,1396151622303997977),(1666,10330469431197724491796),(1667,7674638256168252850309),(1668,139101174472756),(1669,9408663734191960457385),(1670,1148538315999994054),(1671,131407076188294),(1672,981902380739747991),(1673,140754200223897),(1674,3088737),(1675,139104932864216),(1676,140204444491992),(1677,9335065917328211574932),(1678,9335178533710866424028),(1679,1139548160853287132),(1680,139104932864153),(1681,9335065929974743072916),(1682,294039193212828857576277033660397229572228),(1683,15680241429891131244592),(1684,126457663250569),(1685,69521536635570077949935753),(1686,1085491219885859022),(1687,140204444491929),(1688,140204444418241),(1689,7969817696441138839687),(1690,3579091739247999451158),(1691,8191327264458147291289),(1692,131404995559591),(1693,1148557008704340161),(1694,7969961813278951940243),(1695,139104932790465),(1696,126458804101254),(1697,69521204589670402033369222),(1698,1035946675980648595),(1699,689131017068421254),(1700,972864940955279495),(1701,62870046294216368882516103),(1702,1130507972356915350),(1703,136904700387367),(1704,7969961801733610020999),(1705,1540282755446136863),(1706,972865490711117959),(1707,77681453790995008613195909),(1708,98967321780264),(1709,103366241132692),(1710,1085495068713197741),(1711,1153060607123431581),(1712,139102516584605),(1713,140204444623079),(1714,131956831363177),(1715,132506990731428),(1716,17114800369),(1717,136905037242564),(1718,52896666541324006669254792),(1719,824246153117843588),(1720,100615985488004),(1721,117110136520837),(1722,117110270763141),(1723,972895731307823254),(1724,1139540463332327612),(1725,1724939137402593318),(1726,16980582641),(1727,62870636553997930703454343),(1728,8486358058452854882472),(1729,91819355553924),(1730,8154032891064920555552),(1731,136905171460193),(1732,8265136760400524206236),(1733,9445881505702342967468),(1734,99517748977797),(1735,7121298999747663880337),(1736,9408965514402811355326),(1737,1013430876867567764),(1738,111225861422538290866479152),(1739,9445872506202488479932),(1740,10330568516987066195975),(1741,100617462063261),(1742,7969961830873688367239),(1743,4612122917624860639254),(1744,1540278906014588953),(1745,1139543211641413813),(1746,77378373745324965554774164),(1747,137454457340082),(1748,990910679573217413),(1749,887312492832915590),(1750,10330415389651731947542),(1751,10330613566177009647636),(1752,11806208971389683367967),(1753,9445881516150320652447),(1754,3579082729297818148893),(1755,77077913344508114605703313),(1756,1148557009174118590),(1757,711654512695975969),(1758,9445881521099398504670),(1759,1148536116774953113),(1760,9445881516150522241214),(1761,8043649714781443809426),(1763,7969862721992052097172),(1764,9445872513898734166173),(1765,1148557007965921437),(1766,77380587593326034985533609),(1767,9445881514501254660255),(1768,9445881516149314142367),(1769,9335178530960543547549),(1770,1697904892972556313),(1771,1153061709319626942),(1772,12618144956902162227225),(1773,1121518367436087446),(1774,1153060607593390268),(1775,9335174015816043831444),(1776,6235715653377287422097),(1777,1148557009912316094),(1778,9408879927867479834831),(1779,140204444549313),(1780,12986944728738600329247),(1781,12986944728738600050713),(1782,11806353092076256960529),(1783,1148554809748234456),(1784,140754200305817),(1785,136904298733721),(1786,140754200355032),(1787,8302007727800557535380),(1788,999917878962176135),(1789,8191327264457945718919),(1790,8191327264457945768071),(1791,139104932864215),(1792,11806353092075787255839),(1793,1121518367436087431),(1794,1139543212446990500),(1795,3468379716618840866835),(1796,77380661308244735986753693),(1797,17181909161),(1798,1153058409711075525),(1799,9445872513349314060436),(1800,14093884482798926438455),(1801,12987016787982039588881),(1802,8191322758109539254407),(1803,7121289985950399848601),(1804,77380587521264590978752660),(1805,633901773896568241688337932434),(1806,9445872513898734166189),(1807,1130525566757953671),(1808,11806208975238779346969),(1809,59848063818106017361830023),(1810,77380144848956864553558185),(1811,990910679572709523),(1812,77379812613877415105822880),(1813,77380144857966262831538351),(1814,1540300897387995167),(1815,127006747730084),(1816,9335178524913699397813),(1817,11806488200064943972400),(1818,9408852908469007302810),(1820,8191327264458146988164),(1821,77380587521267341637361870),(1822,9445872495206566863053),(1823,9187518997881305768086),(1824,1135039063399170237),(1825,999919528296767623),(1826,136904701575337),(1827,111225344864159681416273961),(1828,1720444884026400823),(1829,77682819084261787967070377),(1830,38387453493361538668937248),(1831,170434436251703),(1832,9445872508951267549353),(1833,9335065932172424085664),(1834,11806353092076257116189),(1835,9445881521098123239623),(1836,871556941372119783321576857631),(1837,69521425955105635693084806),(1839,8117436686676624883865),(1840,999919528296767638),(1841,100616455241875),(1842,111225344864159680141066285),(1843,1139543211977179324),(1844,140204713058524),(1845,140204713124056),(1846,140754200207513),(1847,9445872513349314060476),(1848,12986944727638753157151),(1849,959366238378950809),(1850,9335011874132817518745),(1851,139104932995303),(1852,99517144965267),(1853,8560329705973861367943),(1854,98967322140813),(1855,5172583969358076896419974768468118),(1856,100617462005910),(1857,100617462030484),(1858,8560307183028324827285),(1859,8301958157414907936913),(1860,1144046262788145329),(1861,633902378470167533840254664852),(1862,1153058409375604949),(1863,136351522422869),(1864,139103053717532),(1865,139104932921408),(1866,1139514621720789020),(1867,127006882062505),(1868,959367338091905181),(1869,711647912471830561),(1870,9445881522748464226476),(1871,1396163717401862169),(1872,1860034479021023257),(1873,999917878961823879),(1874,9445872513898734149806),(1875,10330415389101976133654),(1876,792726454291046533),(1877,626467785914823265840344137860),(1878,614085967227608350223638904980),(1879,8302034750497363517593),(1880,1017926228882333860),(1881,1540300898059345942),(1882,11474383756343523115049),(1883,1860038328989442073),(1884,869298644213735593),(1885,572010483352567839),(1886,968374537145360519),(1887,1139516820879220905),(1888,572004985794191385),(1889,4464580457792821968916),(1890,9445872482560169468049),(1891,4058752127205888016406),(1892,116010624778388),(1893,1139538264241643693),(1894,1085464278562291848),(1895,61151627840759837748313717404443615249),(1896,4685981958661636341798),(1897,136904701567129),(1898,1153061705090981983),(1899,16711876777),(1900,136903627448473),(1901,140204444491991),(1902,77682855991273379860316352),(1903,140204444549345),(1904,136905372795073),(1905,1139537712271237289),(1906,572008835561480223),(1907,140204444229801),(1908,1148557009979580604),(1909,1139547610493493461),(1910,4685909891719199383574),(1911,4685909891719199383577),(1912,140204444541121),(1913,62870599741582824055185553),(1914,9445746396616225054880),(1915,11806488200064943783967),(1916,1121515609998917656),(1918,1148557009173881015),(1919,7969754636150751002757),(1920,1139534415213011092),(1921,9334921796642577686697),(1922,1837521980522930254),(1923,126455112474729),(1924,83572547723273),(1925,1148557009174143198),(1926,1396172513025007638),(1927,8560307184677793996933),(1928,9445872508951737106596),(1929,1153060606586691772),(1930,117110136447123),(1931,633901772789642017670159401105),(1932,141303956119637),(1933,9445872508950931742893),(1934,1540282755445891091),(1935,954862087519248519),(1936,1396163716931960851),(1937,13503584176538181550119),(1938,8301994206003069091976),(1939,131947905556497),(1940,4685981958108659130390),(1941,1139534415213011140),(1942,7464233777429770646554098381996108),(1943,999917878961578119),(1944,11437553330685045162015),(1945,1720444884026613847),(1946,1013429776953213073),(1947,123709689569425),(1948,1148557008301383839),(1949,1153060609606779053),(1950,10330469432297236119560),(1951,1585320401457225760),(1952,1139547611097530584),(1953,8781695141205171814550),(1954,1071983720075174054),(1955,130857387352233),(1956,14093884489946423287870),(1957,3320765255821304053764),(1958,122113313990048935858929693),(1959,5608377720134768689176),(1960,116558434082840),(1961,140204712665279),(1962,136904701550745),(1963,77379554481079565961142425),(1964,636369190276781484079974629518),(1965,136353670398036),(1966,864795044384989340),(1967,8560329705974398238855),(1968,1783478785128718412),(1969,9408965508355497320620),(1970,7969948315126936633497),(1971,117661570228361),(1972,140203907670182),(1973,131956831232041),(1974,3763541157889266212870),(1975,972865490711109768),(1976,1396172513494884393),(1977,9187514498681872752846),(1978,37783101318059662709833774),(1979,89464975227449398050234376),(1980,1860034478551121945),(1981,89464347790445215167488017),(1982,8707908162161353261224),(1983,549711271242537766876087525511),(1984,176480139853886),(1985,4685896368825487982624),(1986,9187491977934352736390),(1987,1139534415213011077),(1988,309512213530320782689804173358),(1989,11806353092076257017881),(1990,126457663250599),(1991,8523413693229088104591),(1992,959370086871089305),(1993,38387453493357689371549721),(1994,126457663250575),(1995,4787208281858330549579496553808040),(1996,19647184611749197334495236),(1997,119996218021148796307800068),(1998,1720444884026400827),(1999,1540282755446349903),(2000,14942047361034562379782),(2001,11806425149670295044137),(2002,123323420671532149682978848),(2003,1842020078028251140),(2004,1639378441399312428),(2005,119860794851527),(2006,1860056472676524126),(2007,4686017992406525075550),(2008,1441256888481579040),(2009,1819524072808636460),(2010,1139540463197888669),(2011,4464580475937247166512),(2012,1860056471401144375),(2013,116561924366473),(2014,807226369962101599172454383657),(2015,14094852773211955454031),(2016,626461740068109465145184551058),(2017,89464347790445215033270289),(2018,633901772863424455172675780638),(2019,9408979012007419617437),(2020,945879886450987568304639893526),(2021,1139534409239019550),(2022,1148517421049888798),(2023,1139511323186667673),(2024,8560329705973257265287),(2025,8560329705973257527431),(2026,115461861375460918388842590),(2027,106115691372716),(2028,869295345343234198),(2029,9335065917328211706009),(2030,11363487112520941248532),(2031,1139534963693428900),(2032,1153061709319626945),(2033,38386604798997516255436820),(2034,8302030215556687446044),(2035,1157564208629153856),(2036,1148557008100139191),(2037,9445881521098123124919),(2038,1148518522441375892),(2039,1148554809680715873),(2040,2029313002487754702868),(2041,132506990731460),(2043,111225344855152482161532969),(2044,716156463525970052),(2045,855784545857036423),(2046,54709649410832983379918876),(2047,1819489987813892140),(2048,9408852893623049855136),(2049,972865490711117847),(2050,1085464278562291876),(2051,58337607546889627782848667),(2052,9445872482559229943961),(2053,574462515835981351579485937800),(2054,106115020234921),(2055,9335065917328211648672),(2057,140200551743647),(2058,1819489987679658030),(2059,5756032705080064180249),(2060,2031701),(2061,725163654659670032),(2062,103366375415977),(2063,127006747828393),(2064,77076068480927015890034836),(2065,77380661434357070224031913),(2066,132503634845865),(2067,28412966733120985450618902),(2068,626464157218668824716580651153),(2069,105015642783903),(2070,77077581330138582339649705),(2071,140202699489439),(2072,77078356138422375544070303),(2073,34156213156237184156049425),(2074,99516339626118),(2075,6678405983748827086872),(2076,9371648620262064889941),(2077,702645111263600673),(2078,1040432131384615062),(2079,77380661434356521609183406),(2080,8892375605650314879142),(2081,83023128215684),(2082,824246153117745284),(2083,9334876759545986932884),(2084,77380587377136757714043040),(2085,6235720160275651002503),(2086,1842018978516606982),(2087,7010587002960048545924),(2088,824254950418931862),(2089,9335174025155651043412),(2090,5192923329041194539364670300881056),(2091,761192459464155268),(2092,869295345343234214),(2093,9150287705672744869909),(2094,1474681),(2095,116560313131092),(2096,1144014922813980820),(2097,7822243731756700311687),(2098,58035486812987758201766036),(2099,1544804498760589406),(2100,29319919505384022590332953),(2101,140754200354985),(2102,1139538264241578153),(2103,1013429776953229457),(2104,3579082729298489434143),(2105,76473450434699699634307231),(2106,5192923329041194507832875638333629),(2107,5192923329040641060474117315535017),(2108,1085498917339480236),(2109,42540468436705755566625186876199633049),(2110,92919001399433),(2111,8560307180278472016004),(2112,1044959372592316548),(2113,815247201072816281),(2114,29319956398883712532529156),(2115,2064469),(2116,3023169),(2117,1139543209023971481),(2118,1139538261221646489),(2119,92914571714612),(2120,436899747228540953),(2121,138553498271829),(2122,123709890871453),(2124,74962182511230070920511590),(2125,11806425149670294937632),(2126,19647332212716788175257620),(2127,139650057355385),(2128,76171182117836391183908996),(2129,1139543212379513001),(2130,5172633491494854327299237135769750),(2132,11342110805),(2133,896316943107244164),(2134,1040433780786299047),(2135,12987016787981905371153),(2136,19647369056666438735020036),(2137,6752310067929776644246),(2138,9150296699128104280119),(2139,9150404802562061434967),(2140,10330568530181138620436),(2141,824256599484997779),(2142,111225344864159682556985361),(2143,139103322218702),(2144,139100368904339),(2145,9445881522747994398879),(2146,846776247694762153),(2148,9445872500154369015981),(2149,1139547609218162841),(2150,1126024166355148978),(2151,1950128462002315286),(2153,9335137992516583301273),(2154,9445872497404247769248),(2155,77380661420846272550281435),(2156,9445872508949119860913),(2157,9445881522749269852353),(2158,76473450434695849531392121),(2159,139104932913345),(2160,131952670613609),(2161,8264961069979492081695),(2162,1945624865596563550),(2163,9445602261084432228505),(2164,1153061709319610556),(2165,38387564205356124442247190),(2166,1157564208629399648),(2167,9445881516149313994911),(2168,9445818463007429484711),(2170,139104932864213),(2171,77380144848956864553672879),(2172,515044718533180521813973803150),(2173,8264843959344669401113),(2174,500916249433740749382464885348342731997225),(2175,1040432130780553366),(2176,7969817686545936883848),(2177,8523220018653901873302),(2179,626467785914823264191076696196),(2180,1062973770028261549),(2181,5792966772361092276360),(2182,1139543211977121918),(2183,131953475919984),(2184,1148545463831945391),(2185,66498779238544706290983045),(2186,67103020796430335752716433),(2187,154485075001366),(2188,1148541615004565708),(2189,1139534964834541732),(2190,626465669814938016584607989905),(2191,77379554481078466382405785),(2192,9445872497404247711913),(2193,6641530511650326749316),(2194,131956831748201),(2195,9335137992515241042073),(2196,9445872508950931742894),(2197,77380661308242536427020448),(2199,8486204919017993150497),(2200,12986944721041012031517),(2201,8296198803635194060135481552855057),(2202,5192928284428313553105751129120832),(2203,7139799416691517381466093169336353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613815,get4 s2613815 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613815 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e3c64185531b75 0x232241ec1cb21aa 0x3b9434e889f1882 0x20f62b3883d11b6) (w 0x43e2a9810f0f2d 0x7bc44f88851096 0x20f443481d903ca 0x273c5d047978396)) (q (w 0x25d47ea483d914e 0x20f430386a71026 0x72c2b380c90d3a 0x21cc0878838907b) (w 0x7640f281ef111a 0x2122087c1cb10ae 0x219c1d781ef1e2e 0x229e0e58b3d0dca))) (q (q (w 0x229c2a98fad225d 0x273e2b38975097a 0x3ec00484370895 0x1adc56f8cc101d2) (w 0x229c318862f0d1a 0x133c36e86d9189e 0x273c4ba85670d4a 0x43c30386a71026)) (q (w 0x1e8c1f18797107a 0x44da453c5fb0a22 0x229c28f8959170a 0x206c4d789cf1abe) (w 0x43c30386a71026 0xf8c3618797107a 0x17ec3d185110ace 0x322c3c3410f91c6)))) (q (q (q (w 0x25d44d78f3f0eb6 0xb9c7d988131036 0x159c64d87f10d4e 0x22146af910e8a23) (w 0x181c64d45fb83d6 0x43c456879785de 0x35623d1ca9706e2 0x15241ec8731abe)) (q (w 0x1cc413a8f210022 0x430c44182431eee 0x214c43882971ffa 0x357c1d283931116) (w 0x7cc0f581df20ba 0x252c3bf87a103e2 0xbbc353881d1026 0x3eb444140558c0e))) (q (q (w 0x296418d81272206 0x41746af887110ee 0x15471985671026 0x181c353881d0f72) (w 0x77c0f5883d05de 0x43c54b83710f46 0x12f459e886690ef 0x159c43b88531abe)) (q (w 0x1a9c409897500aa 0x7c40f5883d0c0e 0x1560878a970f46 0x227c2ae8367221d) (w 0x206c4d78e710b4a 0x22140f5851f0d4e 0x24cc35a86d90aa6 0x40c5424367a1c2))))) (q (q (q (q (w 0x1b644dd88db1d66 0xd9c2b385a50a3e 0x25d44a583e300aa 0x1a9c40d89af1026) (w 0xf8c08785fb021e 0x19021b3c3e321c2 0x9022fdc31705a2 0x19fc0a880cf018a)) (q (w 0x5c0fe8857022a 0x31d424688a90bf6 0x7ac2ca808b0b56 0x20e47388873111a) (w 0x18bc28f855315f6 0x26e436c8ecf0c62 0x1e841fa88bb0d6a 0x206c4d7881d0ece))) (q (q (w 0x90635388191016 0x147c3368ed50b49 0x1ad44dc86d90c3a 0xff417783af1206) (w 0x202c177881d0f72 0x1a9c40d89af1032 0x1b6435a89028c83 0x3fdc24680168cff)) (q (w 0x165430e86310bf6 0x222c438808b1372 0x154c2a78afb109e 0x7cc33f83f50d86) (w 0x19040e581df03d6 0x1a9c40c880b0482 0xd9c02a810f07c6 0x134a120c3e321c2)))) (q (q (q (w 0x3fc6ca84d50ae2 0x16a41dd848f0cca 0x1b0c3cb82e31f06 0x20743bf87b905de) (w 0x2064405881b135e 0x204c4ba8c871296 0x3fe2b386070d4e 0x26ec468838d11f5)) (q (w 0x204c4ba85f10c72 0x159c30386a705de 0x7ac74880ff03d6 0xd9c12088ad01fe) (w 0x15647c810f00aa 0xffc1fc82eb1ffd 0xefc1608f8a81ff 0x1c0445d8b0f08ea))) (q (q (w 0x20743dc84cf0cc6 0x43e0f5881312ea 0xdc4628814f0db5 0x53e0f58c9b1f16) (w 0x33c0a9800d031d 0x2732006c7690ece 0x53c1b887870922 0x1ba067c1eb1936)) (q (w 0x1be1ae8193001a 0x14d20c7c4912261 0x44cc24c41938f06 0x16a464584431d66) (w 0x159c0f2875b1e7e 0xd9e38289028483 0x1447d3438d8ace 0x124429785a287c7)))))) (q (q (q (q (q (w 0x14d60288c2888eb 0x322a2b8c0511609 0x26bc409859592ea 0x1d6c65a45f19036) (w 0x1ee44ba89af05c6 0x204c40d85f10702 0x159c3538511103a 0x1d84120451183d6)) (q (w 0x1ebc3d9894b12ea 0x3e0c1da83bf058e 0x1d6c2d4849905da 0x201a120c1f10ace) (w 0x1b8426a86431f4e 0x252c4ba82e30a6a 0x1fcc3f487b90ece 0x18140f885670482))) (q (q (w 0x1f6c53242418a22 0x16a4645846d105a 0x25d47df42c78ace 0x159c16387e91296) (w 0xe0417383fe858f 0x1a9c3028aaf0933 0x1fac3dc8975102a 0x7ac79f87f30fd2)) (q (w 0x33a220c4410ace 0x20743dc851f0a4a 0x2064405881b135e 0x1c6c47140cf8d4e) (w 0x19062cf80550bf7 0x134c26a802f1ed9 0x1c144818faf0c87 0x149447e848f11c6)))) (q (q (q (w 0x204c4a585a50b52 0x1996353881b135e 0x199433fc38d11c5 0x21ec6b0905c8ccb) (w 0x15432086650dc3 0x19fc79f46418b3e 0x1a9c40d89af0c82 0x4382320c59f00aa)) (q (w 0x167c02a86410bf6 0x238c38d88fc8c83 0x190a332c59f00aa 0x25d44a5852518c2) (w 0x206c4d784751026 0x5ac0e1467f8d4e 0x1434611850f075e 0x133c2d1848f0c86))) (q (q (w 0x19fc26a81030b3e 0x20540e588951f5a 0x25d438281d31296 0x206c4d784751026) (w 0x15433283670d4e 0x1541c686410b3e 0x5ae47186e10b3e 0x167c02a871b21c1)) (q (w 0x181c2fd88ec8387 0x1540b581c31156 0x14942d2416b8b3e 0x1ff44d041c38abe) (w 0xe041ba878b06cf 0x1e5c612848f07fa 0x202c40e87b905de 0x26bc79f85a91032))))) (q (q (q (q (w 0x240a1c6c6a71036 0x23f428884758e02 0x70c3618f3f071a 0x143e353881b135e) (w 0x1e1c4608f4d1f99 0x1c0447e818f15de 0x159c2b285691206 0x167c02a88ad0a1e)) (q (w 0x26bc0e1881d0f72 0x14460b586a71036 0xd9e1c0836718a1 0x167c02a870111f9) (w 0x23447e7905c8b47 0x204c481887b0862 0x5ac2d185110d4e 0x17ee2b389028b47))) (q (q (w 0x1cf42f1822304e9 0x3f3c460901518c6 0xbc0d4811715ae 0x22c0e441178592) (w 0x22541d58175205e 0x40c336844b022e 0x1354269861d0c5e 0x14341d78dd30346)) (q (w 0x3b410483fd06e2 0x210417787970fca 0x147c24788ad10f6 0x1b0c2d285a91e7e) (w 0x20743bf87b90192 0x3b3c28888131296 0xfd4331872d0d6a 0x168c2cf80550d4a)))) (q (q (q (w 0x2064405881b135e 0x71a045c16b0d4e 0x224889811792f2 0x37c54d837107d6) (w 0x22543cb855301da 0x406c456887b1082 0x3b3c045855d0ad2 0x168c331872d0d6a)) (q (w 0xfd42cf80550d4a 0x202c40d89af02d6 0x22e28886a71032 0x23f4287810f10ad) (w 0x22c2cf80550d4e 0x159c23a410f82d6 0x154087817591fa 0xb4640410f8b3e))) (q (q (w 0x3e9c682815109b2 0x2764541835d001a 0x53c17282eb18a2 0x1b0c42b8c250f0e) (w 0x202c40e87670f72 0x252c0c781c31032 0x123c2d2851f1026 0x1a9c40d89af0b52)) (q (w 0x26bc0e186c3071a 0x22a2006c6a71036 0xb9454e8c5101fe 0x16ac79680cf0c6e) (w 0x202c40e87b90d86 0x63c3c386b51032 0xb6353881b135e 0x31444ec806f1505))))))) (q (q (q (q (q (q (w 0x20743b482e505d6 0x63c3ab87550f0e 0x1be353881b135e 0x1bc64d83671f15) (w 0x22343c3802d0b42 0x20743dc86c310ae 0x26bc35a8ecf031e 0x1a9c40c880b1036)) (q (w 0xdd44ea402d8aba 0xbbc3cb83fd0702 0x342b28569005a 0x198c0c7872d0d6a) (w 0x1a9436181c3021e 0x5ac1fa859f00aa 0x206c4d7881d0f72 0x22c35388191016))) (q (q (w 0x316c3468dd2801b 0x1a74460802d874e 0x1a94267850b10f6 0xffa037c6250b3e) (w 0x374c03b83711796 0x112c3b8862f08d2 0x45446d8395044a 0x14342b984d5113e)) (q (w 0x21a435a8f9f0fca 0x22b4037872d110a 0x15435280c90d86 0x20743dc83f50b3e) (w 0x252c79f800d0116 0x5ac2d2851f1026 0x206c4d785a9091a 0x4c00a406f8d4e)))) (q (q (q (w 0x107c15282a100a2 0x1e9c3de87490e6a 0x15cc08481150796 0xbc33682c910be) (w 0x1b6c26a84d30c3a 0xff43f2837106b6 0x1ad445682ef0f2e 0x198c247872d0dbe)) (q (w 0x16a479f851f00de 0x1a9406486c30b4a 0x5ac1fa859f00aa 0x252c40e877f0f72) (w 0x202c40d89af1026 0x3404586a71032 0x19b41218f22801b 0x1eac40283cb04ea))) (q (q (w 0x1e1c14682a1054e 0x12441ad89d5184a 0xff41b886b5139a 0x198c17787970e5a) (w 0x157c2b488ad02ea 0x1b0c00685670aca 0xfd42cf80550d4a 0x20743bf87b902d6)) (q (w 0x2064405881b135e 0x2c8426a400d8d4e 0x40ac65c8a3e8027 0xa441808127162a) (w 0x154c0768a9b11a2 0x21ec44a88410862 0x1a9c40984cf1206 0x7cc0f581df0396))))) (q (q (q (q (w 0x154380816b001a 0x417200ac8fd0b3e 0x1874017c6db074e 0x1a9c40c880b1fee) (w 0xeac817811680df 0x291c01786cf0c5e 0x2241f5806f091a 0x72c44a88411536)) (q (w 0x1cb435a81f303be 0x1a942cf83f50cc6 0x1540f5887b01da 0x3445680150b3e) (w 0x340f58e9102d6 0x7c442f401582d6 0x360b5800d002a 0x230446884251049))) (q (q (w 0x1a7413785d513a6 0xfd478389030b96 0x198c0b580c90bfe 0x18942cf80550e02) (w 0x21ea00ac00d115a 0xbe0b5801503d6 0xe9c24f85410895 0xc043258f7d0d06)) (q (w 0x22544208a9b0522 0x108400a81df03e6 0x3b478385cb0baa 0x5ac312802f0aa6) (w 0x34870800d0bfe 0x11041638240802b 0x40ec42f887b1206 0x198c00a816b115a)))) (q (q (q (w 0xbe2cf80550e02 0x3c1c285802d0979 0x189401786a5099e 0x438400a800d0b3e) (w 0x192c2ab400d801a 0x1694246851f0d0e 0x240a00ac71b0b52 0xb634e871b0b32)) (q (w 0x16a42d285251849 0x1be804888e805f 0x2fb2045c6391e65 0x2a420d841905b2) (w 0x33e1878065042a 0x43e0768ef32051 0xba208bcfcd1181 0xf045268c230582))) (q (q (w 0x3b46f0414f878a 0x2344093884110f6 0x2104087887a82d7 0x31441db909a821f) (w 0x123c0bac78701fe 0x3cfc2d481c311fa 0x21ec032910a8387 0x135408181c99082)) (q (w 0x22540938de0844b 0x238a120c8d11082 0x1c6c712426f83d6 0x1c6c34e806e851b) (w 0x2fb2037c00d2116 0xa86805828904a6 0xb443c85531331 0x198c36181df1dca)))))) (q (q (q (q (q (w 0x96405c8140805b 0x189414688e2854b 0xa482e42c78c2e 0xba600688e30593) (w 0x198c734811d1205 0x147c17481c305d7 0x20743d087b90b4a 0x26bc40989751296)) (q (w 0x31ba0e1c6a71036 0x9ba180c411075e 0x70e00681c30592 0x9be00682eb058d) (w 0x8240878d531129 0x21ec1378f271082 0x16a42d2848d0a3e 0xc4c811426f801a))) (q (q (w 0x240c23a8e69109e 0x1bc47181f3023a 0x343618663005a 0x206c4d781c304de) (w 0x1e84409894b12ea 0x22016c6a7103a 0x68c1d5900700f2 0x3b41d0904b034e)) (q (w 0x388a037c89510f6 0x37c004812504a2 0x28423c847700e2 0x2a6c04482f9162e) (w 0x3b4087884100ca 0x1bc47181f310f6 0xb46a98e91112a 0x167c0e1826f0396)))) (q (q (q (w 0x252c40e87a1001a 0x206c4d7881312ea 0x8ac7eb402d8d4e 0x2412a89ed0502) (w 0xc3c00980f101c6 0x3c9c4208065042a 0x4e24682c711c6 0x241be8fb113d9)) (q (w 0x1e607880e313a6 0x32403c8e8320b9 0x2344009881d0f72 0x206c4d785a9005a) (w 0x3435388131296 0x240c2f8814e80f3 0x20743dc86631cd2 0x3cfc2d4881312ea))) (q (q (w 0x206c4d785a50a3e 0x3b4793822481bf 0x4144374410f90f6 0x185c06f8895024e) (w 0x4c03c887b021e 0x16a42d2851f11a2 0x26bc409894b001a 0x4e01686a71036)) (q (w 0x225412089ef1005 0x74c0f488d111c6 0x21040388a2880f3 0xe840e481a711a2) (w 0x1bc0ee887b01da 0x72c47180791d22 0x7cc0b5889480df 0x4c03781df03d6))))) (q (q (q (q (w 0xa82009c00d005a 0xb63068065061e 0x3fa037ce8311a1 0x37e3c3807998a2) (w 0x224a07fcd150d4d 0x2302087c8911fd2 0x37a08ec8951942 0x26f443d82bd031e)) (q (w 0x23f446089d31ac2 0x63c0ba40df8192 0x3408e80de829f 0x15a42af85650aba) (w 0x26bc40e87b90026 0x1a7417486a71036 0x23046b0887a81bf 0x1a7406f81eb023b))) (q (q (w 0x4c2b3890305d2 0x15a434e811681bf 0x159c48180df0026 0x2a9443840138026) (w 0x37e42a889303ca 0x64a08bc1151b59 0x1cfa0b5c66b08a6 0x3202063c0d5018e)) (q (w 0x3cfc26c846d0a4a 0x44c20bac5a90b4a 0x15c0ba8f610926 0x31439b87350ea2) (w 0x2a9443a4057801e 0xac02b88e313e2 0x1b0c0a681510186 0x20d20bac11504d6)))) (q (q (q (w 0x1c145528417061e 0x257426641c387ba 0x142c07c855318b6 0x70c43c88bf0393) (w 0x7640f78a5301be 0x26bc0ba81cb03ca 0x206c3d087671296 0x3d3c353881d1026)) (q (w 0x1a9426786c30d3a 0x1b7c009800d0b3e 0x70e009885e82eb 0x214c0e4c3a70391) (w 0x63404f8c9a83bb 0x16a42d280010e9e 0x26bc409894b0232 0x27e00786a71036))) (q (q (w 0x3413586c300ad 0x206c4d788131296 0x1a9c40e876702a2 0x21c43808d5e8233) (w 0x21d2112c88f113e 0x2bec818424184e6 0x1c046d98dd10482 0x72444242418d6a)) (q (w 0xebc11282411192 0x133c08c80011872 0x3c3e3859f0d4a 0x1e84015809f0aba) (w 0x1d9c6d781511026 0x70c08a86a7103a 0x9ac0ba80130d3a 0x15a08cc0c9001a)))))))) (q (q (q (q (q (q (q (w 0x206c4d788131296 0x26bc0b585aa8393 0x1d4c40c880b1036 0x461c83af1792) (w 0x157c08c8ecf0392 0x3c04f855d0aca 0x4546d781510056 0x9ac06486c30386)) (q (w 0x1d9c3d086b5001a 0x202c40d89af103a 0x1a740ba86a71032 0x7ac0ee8858813f) (w 0x5d434e809f03e2 0x342cf86a5099e 0x1c6c4f2409f8026 0x5ae18783008233))) (q (q (w 0xe6c08c88c70406 0x21544d7869d10b2 0x1a9c77288131036 0x21bc2b3885d001a) (w 0x427a0bac013013e 0x23cc02b888b02e6 0xac26a8567114a 0x26bc0a681510186)) (q (w 0x206c3d087671296 0x454353881d1026 0x9ac26786c302ea 0x2332015c09f001a) (w 0x21641cd8d6102d6 0x3435388130d3a 0x159c42e802b0396 0x15e009809f10de)))) (q (q (q (w 0x15c3538eb71025 0x1c6c22d838682d7 0x8f478b80a90142 0xebc02d8c670106) (w 0x444c74f8009068e 0xe842a983ab061e 0x2294479888b10a2 0x20743d0816b0ace)) (q (w 0x4540f281ef0d4e 0x133c01581cb00ae 0xae04f800d0b3e 0x178c433860d13e5) (w 0xeec55c86e709a6 0x27c006886f0ace 0x1a9c40989751296 0x240a015c0130056))) (q (q (w 0x204c4a5802b1bb2 0x2962015c09f0d4e 0x15e18d83a51a16 0x21e204fcffb13c5) (w 0xac468416b8f82 0x93c117900482e7 0x40741c98a59204a 0x41720bac00d20ba)) (q (w 0x5cc471800d1d7e 0xebc5028a588393 0x77680e83711506 0x7245c6810302e6) (w 0x72682e81c3001a 0x8963828c45183d 0x207c82383e9013d 0x43e0878225119e))))) (q (q (q (q (w 0x207c82389ef13c5 0x43c45288e111e6 0x2ac43f3410f8aba 0x27ec55a80c30452) (w 0x1d9c0b9831b00ae 0x3482e86a7103a 0x40ac7fd40578386 0x207c6b881dc844b)) (q (w 0x43c02b88a511c2 0x133c0e485670ad2 0x41740e1802b001a 0x43e503835080af) (w 0x72c0b58aa512dd 0x70c02b81e503e2 0x2e2444241c982e6 0x1e6442541dd8396))) (q (q (w 0x7741d08a0f113e 0x3447181dd8396 0x7bc0ec81e503e2 0x9060b981c300ae) (w 0x9be4288c451581 0x1a7444787991075 0x3ebc47942739522 0x340e4824104e6)) (q (w 0x7640f281f10396 0x5cc0e1805703de 0x77449c8fc48393 0x18485241dd8d86) (w 0x3fa41f48553107e 0x72c35a80df02d6 0x23cc1d0826e80c3 0x77433180611116)))) (q (q (q (w 0x1860e5855d0ace 0x212444e83a10f31 0x1840e4912f11d6 0xac009800d097a) (w 0x7640f281f10396 0x5cc0e1805703de 0x21c44f78a2e8027 0x3a546b089fb09c2)) (q (w 0x7940ec81730026 0x340e1805703e2 0xae38091348027 0x1fbc42e839b174d) (w 0x217a02bd08b045e 0x2252030c00d2116 0x240c08c85671dca 0x234406fc00d11c6))) (q (q (w 0x11e4527416b8056 0x2e6c57d90770c9a 0x3438086b51cd2 0x5ac4b4890282e7) (w 0x234482e817300c2 0x417402b800c8387 0xfcc510801480af 0x236408c83110ace)) (q (w 0x15c06f88cf11c2 0x4c2ff800d0056 0x219a00ac1c320ba 0x417400690a32116) (w 0x3bb4496402b8386 0x34851811502e6 0x15c85188d880af 0x340e180150056)))))) (q (q (q (q (q (w 0x3b8c4714015a0ba 0x4c006802b9aca 0x4a02bc01520ba 0x415c57440df9aca) (w 0x4662ff885f1cf2 0xe4c18e895d0d2d 0x240c0b9c6b5205a 0x2cec76581191dde)) (q (w 0x3406f901f0b96 0x15c46880130bfe 0x417200ad05d002a 0x18482e405782d6) (w 0x15e00a805703e2 0xb444a406181be 0xb60e981e91082 0x58480582a50511))) (q (q (w 0x18bc03f8065061e 0xa6c0d381a31ba6 0x21ec2a980ed0742 0x12f483688e3005a) (w 0x18401585cb1676 0x4c2ff800d099e 0xae02b80150396 0x17fc59d811920b9)) (q (w 0x5401581f11aca 0x56006801300ae 0xb606f802b82ea 0x12f44f68a071721) (w 0x41b421d8043207a 0x3d1c74b85cb0902 0x17fc00a802b005a 0x36267800d0026)))) (q (q (q (w 0x235c7f38a3921d9 0x247c02a88b3138a 0x41cc3b84013801a 0x25bc1cf82071f2e) (w 0x204c4a58e2d112a 0x1adc3458d970d4e 0x189468e868d1e0e 0x4c38c90dd0a8a)) (q (w 0x1c646cb8773117a 0x171200ac0130c4a 0xb842ae90551a5a 0x1ee44ba8e331376) (w 0x1fc440e88130396 0x365c1b883bb0d4e 0x189468e86b70e32 0x3c1c86e88bd0a8a))) (q (q (w 0x4152015c0150026 0x38cc3f882e10396 0x20743dc87190776 0xccc3b888d10d4e) (w 0x3c1c00a802b221a 0x34741b8868d0d6e 0x4c2a287191b2e 0x3447c40138c4a)) (q (w 0x1dc424d9074802b 0x1c641cf8f970842 0x1a343458e670c4a 0x238c2a28d1f0d6e) (w 0x1dcc733402b802a 0xae00a85450056 0x8141ff82ed1081 0x1dc444a90730396))))) (q (q (q (q (w 0x347c35b8e6706e2 0x44247cb402d8a8a 0x2cb4456802d00ab 0x347c86e868b0d1a) (w 0x1ee44ba86251cce 0x1514353881d1026 0x15e0158f07002a 0x353432882cb0d09)) (q (w 0x22346b891292056 0x1dc424d802d1e36 0x1adc1998b2d084a 0x399c68f910d0d1a) (w 0x204c3dc89750c4a 0xac02b86a7103a 0x1c642a280131e0e 0x1c744714013802a))) (q (q (w 0xebc10c911c8057 0x18e46ca86e317be 0x267447e88ad1206 0x25d41cd8d970c3a) (w 0x1a9c40c880b1026 0x438400a905d0a8a 0xac47188fb0026 0xfec44a402b802a)) (q (w 0x3bd448181cb0402 0xdc41d2877120f6 0x264470c8d23095a 0xfd42a280f309fe) (w 0x18746ca8902805b 0xffc1b88d97137e 0x207440c87b91016 0xb442f86a703c6)))) (q (q (q (w 0x22b447e887b05de 0x4c870905d1abe 0xb601580150a8a 0x125c1ff809d04f5) (w 0x1ff43e982a70546 0x391c228846f0f02 0x25d44058f331b2a 0x20643dc877f1296)) (q (w 0xbbc353881d1026 0x22b447e89030c72 0x34361802d0e06 0xac00a801321c2) (w 0x12b456a400d91f6 0xae09b83588027 0x4541dd8fc91ba9 0x204c4ba881d0f42))) (q (q (w 0x207c8278ade805b 0x225481588d1112a 0x317c03c405791a2 0x45439881e31a0a) (w 0x8a4112800880c3 0xdc44fd8ab501d2 0x358444281e30fe2 0x236c464889f103e)) (q (w 0x27638c8e5080ff 0x274c1178ec91321 0x151434e80c91182 0x448206fc00d002a) (w 0x37c42f41198e3a 0x238c08c88c081bf 0x3400a85450d3a 0x240c7e3887a82d7))))))) (q (q (q (q (q (q (w 0x91c030c0611182 0x252c3b387b91d8e 0x151404e88fd1026 0x54353881d022a) (w 0x5d431e806082eb 0x252c40e87670f72 0x27447e86a71026 0x2302030c0150a8a)) (q (w 0x42e47e5406f80de 0x54030806f0186 0x186353881d0ece 0xebc40f809f1d05) (w 0x1fc46d889f1192 0x230407c887a80ff 0x3eb204fc0c31a0a 0x1bc04f85e509a2))) (q (q (w 0x3b04016807f0c72 0x1d9c3fa869d00c2 0x274353881d1026 0x37c0b5800d002a) (w 0x3400a809d1aca 0xbc47e1400d91f6 0x1861dd8ea0805b 0x21ec47e81e3185d)) (q (w 0xae130802a80ff 0x27636d85d30675 0x176a04fc7c30019 0x10dc56f40df884a) (w 0x18bc31880090896 0x1b7435b80e901f6 0x1c741cd8e31190a 0x342e5809f11c6)))) (q (q (q (w 0x29620b5c0150a8a 0x1dc404e8009086e 0x1a5425784ad084a 0x3cc4c88d230d1a) (w 0x5d62a285cb09fe 0x182431290f12081 0x37a0e1c7190b96 0x283403f40df8472)) (q (w 0xdc452c81c321c2 0xeec5fc407f915a 0x23f448186a705de 0x1fc73389bf21c2) (w 0x15146b0887b03c6 0x70e0ba885f115a 0x121a03fc3a700fd 0x8e413a902b047a))) (q (q (w 0x72618d821f046a 0x241fe8103192d 0x3a407d81e31a0a 0x329c19e887b0186) (w 0x1ee43b3877f0392 0xbbc760881d112a 0x438447e89030d4e 0xc6c03f8e67137e)) (q (w 0x22b442f81c311a2 0x340b5809f02ea 0x39ea03fc0150a8a 0x12b4004877104b2) (w 0x172c5f48d23095e 0x13fc079860d1676 0x255c168828482d7 0x2455f8297173e))))) (q (q (q (q (w 0x21ea0bac31f063a 0xdc41d387af1c42 0x1bc04e83bb00c2 0x217c59d81750536) (w 0x46419388e302d6 0x8bc0b989030a8a 0x407c306906d002a 0x342e5807f013e)) (q (w 0x4541708adc80df 0xdc436780570506 0x3e443d81e30186 0x40747f188d080af) (w 0x21ec12c81e300ae 0x30c07480f90012 0x5cc4818ec100de 0x175c0b5885f11c6))) (q (q (w 0x27c117901f0232 0x1fc3068b3b20da 0x342e580150a8a 0x7ac0f98834801b) (w 0x15e39f802e802b 0x1ab2037c4810cb9 0x37ba03fc6130dda 0x3e341ab409d89ee)) (q (w 0x2ad42e78ccc813f 0x139a08cc6ad17b2 0x39aa0b5c4ab09e2 0x1574373417389f6) (w 0x5d61ab8829075e 0x2fc20e1c6151e81 0x1dc426241c98c92 0x10f20f4c4ab03bb)))) (q (q (q (w 0x89627484eb0b22 0x17dc2fa804504c5 0x98e1698b808483 0x2e41b081990301) (w 0x284c73086d9035e 0x66629c85c30d6e 0x111c2248d1f0951 0x8142df86b70a72)) (q (w 0x23da0d7c5390b86 0x239a102c0c90332 0x2d2137c8e5001a 0x2fa4462851d0726) (w 0x14e435b800d095a 0x6bc35b86d911ea 0x8140cc85390b86 0xd8405a41998d3a))) (q (q (w 0x1adc2568be90a3a 0x345c48640b58a72 0x1adc0cc86d9016a 0x8140d785390b86) (w 0x66634e88c4816b 0xeec1fc80610f5d 0x7b40eb883680c3 0x1160228358835f)) (q (w 0xa5a102c6b71c35 0x3874139cfd71922 0x5fc05e84ef087a 0x84c10280070172) (w 0x284c29c8449040e 0x1c742bb84b10d6e 0x2f4139843c840b 0x2f6224800702fe)))))) (q (q (q (q (q (w 0x2f40c083611555 0x1adc2728f3b1fae 0x14e438e8a13016a 0x4d470d40bd8aee) (w 0x284c35b80bd09de 0x1c742bb85390962 0x2241849048817b 0x255433d835882ff)) (q (w 0x10f40bf84a9012e 0x4ec0e384ef007e 0x111c224817d07aa 0x372405e40978962) (w 0x171450986b7012e 0x8142bb85390e3a 0x230c06488c4812f 0x5f6006869d017b))) (q (q (w 0x1a7448c90f514f5 0x25c29c89e9118a 0x23fa0bfc71d0d6e 0x5f40bf814521ea) (w 0x25c29c89e902fe 0x105204bc71d0d6e 0x31fc1cd82351fae 0x5fe27e88fe82fb)) (q (w 0x23d487a800d11fd 0x81639c83508303 0x3f5c20990d90632 0xc6c1cd871d046a) (w 0x2432139cc1518fe 0x1c74482905f166e 0x38ea144c18104e6 0x13c47c38cad0afa)))) (q (q (q (w 0xa8648c829b8956 0x25c14d90f50332 0x60413982890e3a 0xa6c75f81988513) (w 0x60404b871d0542 0x37720ccd0f50512 0x3d6a14dc44b217e 0x4d47ec42a19bfe)) (q (w 0xa8418d8f031f82 0xa240cc8905079a 0x40640c0c71d0302 0x120434241999bfe) (w 0xa8638e8e0a8513 0xa84151c69b1231 0x6660cc81810192 0x6040648aed04e6))) (q (q (w 0x2cdc1398e8e8543 0xa840cc81810e3a 0x172c85685fc8333 0x60434d819884e7) (w 0x2f3c097859c8303 0x12a45d78bed21ce 0x1c742e18ef50b92 0x449c10b87c1012e)) (q (w 0x270a04bc181182a 0x1a8c05e81811a42 0xf4c20a839b017a 0x305404b84f9055a) (w 0x85c38e91271826 0x13fc04b40bd8302 0xa8a04bc181017a 0x2f60c08d210192))))) (q (q (q (q (w 0x60410b871d02f9 0x51405e890482fb 0x349205ec0970a8a 0x13e4097816316f2) (w 0x304c60a817d017a 0x85c04b85450a9a 0x17f204bc71d0302 0x139a05ec4e70d22)) (q (w 0x23720bec5d90d22 0x1a6c46541818d36 0x230c68989c28333 0x66435182a18e3a) (w 0x66638e8d130542 0x15140cc42a3896e 0x258c71e84a88333 0x3bd42bb906f0542))) (q (q (w 0xa8c0cc8f570b86 0x66627c82170e3a 0x1640438435008d 0xa6c004812d16da) (w 0x14e4077831909f2 0x105486a8d1b059a 0xe6c69e8b3921b2 0x13e410b81991fb6)) (q (w 0x3aa404040478e3a 0x33c52e8c190946 0x28ac0b4839f17da 0xc3c032841b0832) (w 0x112a032c2170e3a 0x3c7c0ab843d02de 0x13e48698ecd142e 0xb6c5158263201e)))) (q (q (q (w 0x11c38e82f70832 0x14e422540cf842e 0x19406784a91eae 0x33e38e804709f2) (w 0xb6c131868b1e89 0x85c38e82f70832 0x3dbc2598d2b0daa 0x38f422c81010246)) (q (w 0x403c06785491eae 0x1c7417b8a2b09f2 0x2892067c217008e 0x13e406781631aaa) (w 0x3aa477f40cf842e 0x1c7417b8263019e 0x33e02384f9042e 0x2eba05ac5770169))) (q (q (w 0x85c38e84f917da 0x1c7405a80cf0896 0x2c439e40cf89f2 0x203c3b4806b06f2) (w 0x92436b861d0cde 0x2f44948639048e 0x24bc2768103047a 0x18e4337406b839e)) (q (w 0x38bc36b89290c3a 0x2c4408834a8163 0x24dc443892f00d6 0x1a7446e884d1142) (w 0x17fc1d784ed0206 0x1a6c461406b82fa 0x344c04b806b1196 0x147c2358065201e))))))))) (q (q (q (q (q (q (q (q (w 0x3bd42a28f650a9a 0x4a423d8f0b091a 0x106c170841509da 0x11dc5ba8445008e) (w 0x33c2be82170b8e 0x30c1b4871d09f2 0x2c77f80231392 0x2fb4004841b082a)) (q (w 0x13b4091812d008e 0x85c38e85c708ee 0x2e27c80cf0afa 0x8c17b82630501) (w 0x2400580631dfe 0x11dc276812d0246 0x11c067857d0b8e 0x2e38e84f9042e))) (q (q (w 0x1b9a011cc270da9 0x4a023c56b0c7e 0x139421f40138a7e 0x194c21985f480cb) (w 0x544007814c80d7 0x2c61dd8cdc801f 0x1d8461c800f0e7d 0x3e3d787b30fba)) (q (w 0x1b7436d86b50e59 0x210408f8d46817b 0x5a40b18d55112a 0xa4c14a8318819f) (w 0x8e45d48af28203 0x5be291844282af 0xd0a0bec0f91b25 0x1a542734199857e)))) (q (q (q (w 0x235406488d2839f 0x92634d826e848f 0xa6e3c587ff0c45 0xdc41c289c7066d) (w 0x3e041fc42a1864e 0xa961be8eba8547 0x3d0a156c60b0bb1 0xa4412e87ad05b6)) (q (w 0xafe1778a08857b 0x1aba163c0b3027d 0x7452b42c98e42 0x111422a866085d3) (w 0x324006890685d7 0x3ae48628fd685db 0xa0217cc9410636 0x163c6254301a01a))) (q (q (w 0xc4e37f903e861f 0x3c2a199c6251acd 0xe143f8435d8afe 0x14646a084ea86c3) (w 0xd9e27a84ab025e 0x3ba21bcc62f0bb5 0x11dc21e43878d6a 0xe563908be2871b)) (q (w 0xe6e37d8db90e5d 0x33ea1d5c3c30dc5 0x10bc2f243c38c72 0xbbc64a43cb8bce) (w 0x15fc5ca43cd83e2 0xfee3918b4087f3 0x339a20fc4570b85 0x151c0be442f8d76))))) (q (q (q (q (w 0x10c627b84e682fb 0x10d627c81291421 0x197a21bc6ff1531 0x10fe2fc85f505ae) (w 0x4392220c6b91b1d 0x1f2c37244598f42 0x10544fe841a88b7 0x10c62bf843088d3)) (q (w 0x1bec20c8beb0829 0x11be27e8d1888db 0x24223acbb904e5 0x37e2048c5850402) (w 0x15dc6fc44798afa 0x1a5c28d844a890f 0x176a249c5cb0866 0x12bc1b5449f94ea))) (q (q (w 0x1a7c49a436b8e82 0x433226cc0c909a3 0x1364486450b8d76 0xa441ed83ac8a1b) (w 0x95414043db86be 0x144634c886c8a1f 0x4ac4ee451d801a 0x15063848e088a73)) (q (w 0x15263628823185d 0xcf22b9c38503c6 0x7cc52545998ba2 0x1334706896a8b3b) (w 0x168e3cd827a899b 0x7222e2c52d0b55 0x189c2ea41c98866 0xe722f1c6150b9f)))) (q (q (q (w 0xbbc62e42fd85fa 0x17c62c58e60873b 0x171c29b85431f55 0x1214273463f8b86) (w 0x121427646418bea 0x3f4466f46438902 0x19462198b508c97 0x198605980b9033d)) (q (w 0x3db2332c5150311 0x3d8424b466f88e6 0x191433686730c3e 0x1efc3dd88050faa) (w 0x90c13684731f7a 0x3c7479082c509ae 0x13408a80011d3e 0x15dc730426d80a2))) (q (q (w 0x126c38f85be858b 0xab62e582ac88e7 0x131a24bc58b0ee1 0x2bfa2c5c4af01d2) (w 0x1c3463e461f8b02 0xb8c63587888c8b 0x39343348bbe8cf7 0x19fe2108df68cd3)) (q (w 0x10ba348c3bb1411 0x152c03d442f8892 0xb7404c407b888e 0xb765a686f68133) (w 0x1b1661790890cd9 0xd1a370c97512b5 0x3d0a22cc24308b2 0x1b9627282bd16ce)))))) (q (q (q (q (q (w 0x33ba374c1330011 0xc07e46ed98e6 0x5c6177817081fb 0x37d2398c3c11439) (w 0x14cc2b9473589ee 0x15ce0eb87308a67 0x1a3470f85ed0861 0x1ce609d8b948863)) (q (w 0x175c2ec845f05d1 0x125449e42e98462 0x3dea39fc1ef155a 0x10a42f5474985e2) (w 0x125e2c884968e9f 0x2e3a3a8cd7b0dc5 0x1f2217ecb7105fa 0x2fb486c47539892))) (q (q (w 0x189c7f9475585fe 0x390c21e47578ee2 0x289c23f475b9a1a 0x1dce09d84ee8ed3) (w 0x16aa04cc4890131 0x257c4a440ff81fe 0x139a2d5c47b08ee 0x28c23c0c4f30956)) (q (w 0xf043734783892a 0x1c6c3aa47898ade 0x1e6638290da8eab 0x13ba3cdc7051fc1) (w 0x166a1a6c695069a 0x1c6c2ab459b888a 0x19342c787d08aaf 0x72630481c88f47)))) (q (q (q (w 0x2023d3c0591a95 0x4d41aa42b5856a 0x3c45f947ab8646 0x1ef62558a328f77) (w 0x1f0670190431bb5 0x1f0e2b78a7d1bd1 0x30c22a1c5430895 0x15bc6f5417b82f6)) (q (w 0x3f600380fc8f8f 0x20723e5c3bb1505 0x32223e8c6a7219e 0xef47c447d3884a) (w 0x7c46478f8b07fe 0x1fae3808cf48fab 0x1be475282db149d 0x1ff638087ef8d6a))) (q (q (w 0x3b42402c3bb1bd9 0x82404048078776 0x197a040c0a50152 0xeec1fe480f85b6) (w 0x21ec075885e9023 0xd400448159182 0x260a411c0b30032 0xaac4b248258252)) (q (w 0x34a427542ab86be 0x34443f482988fe 0x42c858483990c6 0x42c39b483b820a) (w 0x8d48404105820a 0xb6c1ac410b8b96 0x27ea41ec25d16d2 0x2ec4a0483f86be))))) (q (q (q (q (w 0x250205bc0b7107e 0xd8c1b489fb0166 0xc6c2e580b70d2e 0x22dc299892e816f) (w 0x243444388ef10d6 0xcec074810a8a67 0xa5c11a85d7056e 0x1418d85cb04ba)) (q (w 0x2cc1aa410b816e 0xcea41fc10b0636 0xade11a85d7056e 0x1a64425c69f1219) (w 0x21465dc8296909f 0x42c2fb883f056e 0x2de18d85cb016e 0x42e11c8ac7163d))) (q (q (w 0x225c41fc69b1141 0x8d456382b690b3 0x17e2436c31b0b96 0xc6c2e5826116c2) (w 0x172c08580b70012 0x173c225410b8636 0xda434b84ad0ee2 0x17cc21d804306b2)) (q (w 0x32a46ae82970636 0x173e324810b0b96 0x98457c826114dd 0x2dc2e785f910eb) (w 0x2be22e7c10b0b96 0x17da43bc0090472 0x42c05b85cb10ea 0xadc25d85d890eb)))) (q (q (q (w 0x1bcc5038697046a 0x10c41e835916ce 0x172c43b82610bf2 0x21d408580b70636) (w 0x21da085c8750b9e 0x3f4a15bc5cb016e 0x192431a44bb8872 0xcec2eb844b0726)) (q (w 0x240128c8d0846 0x29bc2ec45cf8b96 0x21b414b86bf0b9e 0xc6c2fc85f504ba) (w 0x42c25d82b7016e 0x1b2c31a45cf8b96 0xa5c34b825d2082 0xcec22586bf0962))) (q (q (w 0x17642eb8ac70846 0xc6c43680090472 0x172c25d82b7016e 0x2de08585cf0866) (w 0x1b02085c6991261 0xda4319862f140e 0x12c454642b7888e 0x112c21183788b9f)) (q (w 0x128c3be43798472 0x1df63d580088de7 0xc6c2e585cf06f2 0x10cc21c80b70bde) (w 0x1eac6c690aa86f3 0x1a64478483d8636 0x2dc2f7883c90db 0x1a6c2998934907b))))))) (q (q (q (q (q (q (w 0xc6c1a845338c3a 0x14ca43ac0b70bde 0x2dc304860d0c16 0x176a299c379107a) (w 0x14cc3be82390846 0x10e405b85ef0b96 0x18cc03e82ba8a67 0x1eac8558ac9046a)) (q (w 0xc6c1e98fd70802 0x2dc2f788750a66 0x9472085da80fb 0x42ac11c8b1f1836) (w 0x182418d85cb0f56 0x238a200c0b70bde 0x30ba299c8ad185e 0x1f4200483d9576))) (q (q (w 0x2f343be407d86f2 0x100634c890e86f3 0x10e41bc807d11e9 0x4fa03ec0b70bde) (w 0xd445b0835507aa 0x42ec85543798636 0x32da3bec31b179a 0x218c47380d303c6)) (q (w 0x1b0450180c910fe 0xcdc7eb8a0706e2 0xda41d7831b0ef2 0x306c012849e81a7) (w 0xde4004823901ea 0x344434b80d30166 0xd5421d81030892 0xc6c2e5835116c2)))) (q (q (q (w 0x1f405b85ef0efa 0x1f630588fe804b 0x34e0bb857b0381 0x4112012c02511e9) (w 0x8d481583590086 0x42a0bbc31b0472 0x182c4978025001a 0xd420e0c0b70c12)) (q (w 0xc6c1bc89e1176a 0x18240e0891686d3 0x303c45d41c1816e 0x25d41fb82ef111a) (w 0x1a9c40e88130f72 0xebc50383e511fe 0x17fc18d83510522 0x2dc2f7860d0c16))) (q (q (w 0x23fa1bcc3710382 0x78c1b043f79f6e 0x22dc45c885710e6 0x21d41d783f705de) (w 0xdc41bc8acb14b2 0x1df4306860b0bfe 0xd860e080b70bde 0xde600686991171)) (q (w 0x183430582ef116e 0x7060e08025016e 0x1a9c409894b14bd 0x21521fbc0b70bfe) (w 0x87c0bb827b0292 0x6ac5ff80f90676 0xff47db84d709a6 0xde41fb8359075e))))) (q (q (q (q (w 0x204c3dc877f1296 0xc6c00686a7103a 0x1df4214860d0bfe 0xd8401280b70bde) (w 0x1f405b41ab8382 0x6ae47b81ab0383 0x6ac477826f10d9 0x17bc3be860b06d2)) (q (w 0x6ae01284b7016e 0x37c28984630895 0x5dc0c2426f8fa6 0xadc26585db0aa2) (w 0xd64249851b0842 0x2409a874106d6 0x12ac517869704de 0x940d584390866))) (q (q (w 0x2dc18d85cb0bde 0x1b042c98184804b 0x1084265854f0aa2 0x2f20bbc51b0956) (w 0xea43188c790aa6 0x164413986c1030a 0x5dc22584850b1e 0x2d54277851b09e2)) (q (w 0x182409a874106d6 0x1a5c01280b70c16 0x5de2e5831b0956 0xcec36484631c81) (w 0x6ae3e9823901be 0xd6424286f1101d 0x4f413084ef0bfa 0x6ae07d81aa84df)))) (q (q (q (w 0x6ac00480e902ed 0x172c255869704de 0x9405b86090636 0x8d41d2833a82ef) (w 0x9be28e88628357 0x1de41c584751591 0x9ce012831b13f6 0xd8c15bc475052d)) (q (w 0x9418d89e10ef2 0xd862e58b1101d2 0xade012831b056d 0x226400686991145) (w 0x23f40eb853286c7 0xda6353881d0f72 0x21a442981d1185d 0x20743dc836910ae))) (q (q (w 0xcec1b883910d4e 0xe0c4804369843e 0x23dc026800d0766 0x30bc1fe827b04ea) (w 0x22c21b5c1d705de 0x1dfc47e836b06f2 0x9bc353881d0f72 0x17fc18d85df06d2)) (q (w 0x5dc05b86090c1a 0x924436426f856e 0x1f40bb836304de 0x8d4758407d816e) (w 0xac095807c82ef 0x17f432f8a0706b2 0x2dc304831b04c2 0xadc14a8445004a)))))) (q (q (q (q (q (w 0x9cc2e5842102ee 0xac58f80088057 0x197a015c3610636 0x98418d8295021e) (w 0x2413085fd10a2 0x182418d802b01f6 0x11141b08025016e 0xae2e5842102ee)) (q (w 0x1f67eb8ac91589 0x43e225850b101d 0x204c4ba86e31205 0x43c32981c10d4e) (w 0x18242ff831b075e 0x9842fe86370056 0x9605b80250b96 0xd42015c1d710e1))) (q (q (w 0x96130831b004a 0xd840128d750011 0x1de43f383f0804b 0x1a6448040b78636) (w 0x21840648862821f 0x92606488f682ef 0x324458426191ea 0x1a6c47a426f915e)) (q (w 0x9601281c104e7 0x226a0e0c2351fbd 0x246a15bc84703b6 0x1a7c49843618d42) (w 0x2434064891886c7 0xdae351890c86d3 0xde623384611ad5 0xece5b382950d81)))) (q (q (q (w 0x40418c82cf030d 0x78606881e0830f 0xb3e22284470b2d 0xc6629a8d990e6d) (w 0x36da067c989019d 0x10f427543f78422 0x153438187ee88c3 0x804281910088cf)) (q (w 0x124e34d84d888eb 0x344a24fc7051605 0x10c03244cb8e2e 0x134e2c0873880cb) (w 0x412a0bdc32502f5 0x1c54707432583fe 0x136638a8e6e89af 0x121a0abc0fb02ad))) (q (q (w 0x163c2d544878962 0x1f61e9807c8a17 0x462289c53d17ed 0x1403d41198dfe) (w 0x1476219864080f7 0xbaa299c6a520a5 0x15a472c42eb88be 0x16ae22787e48b2f)) (q (w 0x33a0ccc3c70331 0x7ac0a740cf8286 0x17dc1658240829f 0x1aec86b43c78d06) (w 0xb2c2fb45ef8e1a 0x41fa2fec68b1542 0x19062e5901f045e 0x2344341c0251181))))) (q (q (q (q (w 0x1b8e1488bb68d93 0x1bc60f881151a69 0x1ce62a683a7034d 0xcf23a0c0ef1dfd) (w 0x13f42a0477d81de 0x90c5b945418a8e 0x423c76c88f68fcb 0x3cc5c3485191ea)) (q (w 0x2146460871510a2 0x35540b4801b0011 0x2054106833d10af 0xdc41c28bff13be) (w 0x238c46085030286 0x83638a89010e46 0x250444a8bcd12f5 0x1a441d783c111a2))) (q (q (w 0x8345bd88fb1412 0x23f442888ad05de 0x140c391871f11c6 0x8364608d2f1206) (w 0x276a40ac0c9210d 0x8363528503041a 0x365a428c57f1bf1 0x32c472448738e32)) (q (w 0x389a43ac1e30776 0x290c1e340e781ce 0x359c2e58239045e 0x1e7a1e3c6091fe6) (w 0x19bc26a479f8c2a 0x2032337c1151b42 0x187a20fc581083e 0x8045bc81670072)))) (q (q (q (w 0x806094843509f2 0x242221ac4a519b5 0x396a2c0c0c9001a 0x187e34684451c3e) (w 0x1a0423d8afb1b99 0x17fc312828d0e36 0xa366b28f070622 0x201a2e3c50b0b8d)) (q (w 0x201e30186818486 0x1652406c603178d 0x21de3ae87670fe6 0xb6c21d80431481) (w 0xb6e5b384811f1e 0x337c22280032141 0x337a446c5cb087e 0x1c8459f488f8876))) (q (q (w 0x4542b38458914f 0x22a62838d3088b3 0x22ae35d858d0df1 0x2dba458c2cf038d) (w 0x2642459c7bb0d2a 0x3b2245bc4ad0a6e 0x3ce07987bb0036 0x1cf462f81071d85)) (q (w 0x1d9c29a87b91e9a 0x1eee0f186a7103a 0x13c17a8047029d 0x1cf462f878d18f6) (w 0x308c0cc8c510e76 0x1e844ba89af1022 0xe0408881070f72 0x2074409881b06ea)))))))) (q (q (q (q (q (q (w 0x7c435387cb0fa2 0x1f4408887bb0776 0x13e2a98c98808f 0x41e0a683e302a5) (w 0x157c2218c250b89 0x179a088cfa50aca 0x1d420a7c63d047e 0xddc66e41998486)) (q (w 0x26bc0078110847f 0x3e2c1a087b7048a 0x3e0f8811505ca 0x1f0a122cbb91b01) (w 0x11940cf42e58782 0x20c43dc880485eb 0x1edc4d785948683 0x2e7c66f43758f5e))) (q (q (w 0xd0470843819ece 0xf8e1dd8e548683 0x1fe03f84e51d2d 0x119614b8aa114fd) (w 0x139627785f30df9 0x2ec22cac3b70e75 0xdc13442b98572 0x120e2418f9484d3)) (q (w 0x24122e2cba51591 0x38419b45e78d36 0x1a7c48245f3863e 0x16a414e84708c7b) (w 0xb0461183c51e7e 0x25d44d78ef70f12 0x2074409881b0f72 0xb061e081df1f06)))) (q (q (q (w 0x23021e2cf5318c9 0x2b244604471902e 0x1d4635088c08e77 0x356a0ccc3bb0331) (w 0xf661ec83cf1592 0x11e624384790895 0x18262e586091ab9 0x1e265d38e850679)) (q (w 0x28523c6c52b121d 0x14fc58d47bb8e32 0x5740ad88b28a7f 0x1f2e18d8e728f87) (w 0x103419b81551281 0x556357831b080e 0x10ba3e8c81511ed 0x1a8c47a48118b12))) (q (q (w 0x22ce6108560902f 0x424a45cc6a3120d 0x23d245dc9070192 0x22f627e84f70fa2) (w 0x225a45fc95318d9 0x159c69a48c392fe 0x231e1ca88fc918b 0x1e6635a857f0f31)) (q (w 0x232610985470b85 0x4212465cd550011 0x36ac59448cd818a 0x23862c88772919f) (w 0x21f2479c69b1221 0xd41ab492d8d36 0x1a6c4844939806e 0x254e04b810e927b))))) (q (q (q (q (w 0x1a744608e75021d 0x23024aac69b11ea 0x21ec34e8957997e 0x30d4294853111ea) (w 0x22542b781d9075e 0x25661eb890307aa 0x1b724adccc71181 0x1c6c316839f1b0a)) (q (w 0x7642b789591202 0xf541eb88951206 0xc521cfc3af1fae 0x21ec44a88410742) (w 0x1c6c0f281d903de 0x23d4012828c83df 0x1a74353869b1182 0x23dc61e905c851b))) (q (q (w 0x1f1c2d288950ace 0x7bc146881b135e 0x7be47c885f073e 0x1c6c0f783ed1205) (w 0x147c6d1905c83df 0x23f44aa810f03de 0x8cc3be41ef92a6 0x14a4298887c8467)) (q (w 0xc5634d8906851b 0x24521cfc6991249 0xbb448943d58b02 0x175c11c8f7c85db) (w 0x111452a8635084e 0x17d4148825f0876 0x97e2e582410bee 0x52a1f6c60b0c81)))) (q (q (q (w 0x1d420a5c2e3202a 0x38fa21dc901004a 0x137c1a94581935a 0x44442328a070d2a) (w 0x1392232c60b0b96 0x6c428389a90962 0x163405586bb03fa 0x28d4225865f07d2)) (q (w 0x6cc2cf84890132 0x6c6001860b0b96 0x292272c47b094d 0x172c0d984e50362) (w 0x1b920d8c59f0c16 0x3b5c74b858100fe 0x1fe30585cb04ae 0x19c22c0cd390dc9))) (q (q (w 0xff43da880b15c2 0x43fc3d68a45075e 0x369c0d884df164e 0x187436383170363) (w 0x7401085d715ce 0xfd40d98637191a 0x2dec28384bb16b6 0x9488380050b3e)) (q (w 0x172c305843b00fe 0x6c5ea81b0800b 0x187431886c71cfa 0xd340028d6b055a) (w 0x9742228485220e 0x141c2c085f9087e 0x18dc2cf8b7b16b6 0xfd430585cb0366)))))) (q (q (q (q (w 0x16012807f0876 0x2b9c31882af1999 0x23dc00289a508ca 0x10ec25e860b0b96) (w 0x9456d4005804a 0x1646880051216 0x2b9c32f82371d55 0x226409390ff057a)) (q (w 0x245c48e82ef19f6 0x282c03f826f0192 0x1435884fb11ea 0x172c0d98637004a) (w 0x16468843b0c16 0x1b345888f0f0011 0x197c1488f7d0d8e 0x2a6425d84ab0a3a))) (q (q (w 0x182c012807f09e6 0x12f447b40218b96 0x8203fc0250876 0x14195807f086e) (w 0x10ec30585cb0366 0x234421d8d7d11a2 0x1c5c585400591c6 0x234401288c116b6)) (q (w 0x13dc05a4005800a 0x13dc47c40218e2a 0x6c60028b7b00ff 0x23420d9c4811f09) (w 0x13f453d425d8876 0x32448942af9226 0xaf6281832b11ea 0x97415e84bd055d)))) (q (q (q (w 0x230430581b116f6 0x164688005004a 0x224c47389e710f1 0xc62012c85d11ca) (w 0x128c2e441b19e3a 0xabe1c1878a84bb 0xaf643e80c910fd 0x67a083c1070221)) (q (w 0x2b2c0d343198cca 0x10ee81a887c886f 0x2472232c60f1dc1 0x7433e44bb902a) (w 0x1ab4320901f1c96 0xcea26fc60b0b96 0x135228ec31f01d2 0x13f45bd455f8abe))) (q (w 0x16366ab88c08b03 0x131625584f30989 0x23042fcc0f919a9 0x108472087888c1f) (w 0x18b62e585d7055a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25389360799403214108672004),(2,16711999542),(5,1139534415212847257),(6,139102516093015),(7,2535581004224998450827180892348441),(9,1148538315798208669),(10,702640713217089569),(11,515044718053547161499015979150),(16,1139547610023682263),(17,633901773380059439514267467926),(18,529902416966843711820785508416),(20,959372835650085017),(21,5829873724570430832665),(22,89464680084040120937947153),(23,123323420617480157859676189),(24,76473081297118850762317849),(34,7342659925882862485639),(35,314473343821889584590173216793),(39,9335020892328060952733),(42,4787208281858330549579497157853352),(43,7139687984254185742843306739548164),(48,38386604799000266578067481),(50,126458401448087),(53,9408884439714182652111),(54,76775645027646455489609894),(55,1080995317645107374),(60,1000352269977413357326263648285),(61,68009641239055924328562821),(62,106115691372725),(63,136903762042976),(64,4219246330294658315468693994274948),(66,435807790236709231395010084996),(69,14093884491596093415511),(72,8301967165713808564359),(75,139103321989303),(76,131402243891334),(78,1148554809748234455),(79,8486430124843791212694),(87,28412155085388391460806675),(88,4685765761687045275670),(90,9445872500154771898583),(91,864791745917010068),(94,626472622134718654160500687036),(95,116010960257179),(96,968373436022988947),(99,1842001386330562566),(100,16979255381),(101,9408979020801432281245),(102,38387564200847577683779625),(103,48362678154870443296931856),(105,68010157743385838343037070),(107,85772108210197),(108,38386530966984125631946777),(109,314467903397302783790098489373),(110,10330559509787811454981),(111,1062973771169046661),(115,990910679572783251),(121,7969952806079227306117),(126,810733705035423879),(127,4464580493531446640672),(128,1080966726785761424),(130,1787946096174227460),(131,58491711198744486430295583891032055828),(133,138554572218480),(135,2064505),(136,123323420671532149682921504),(139,84628017354219986402648089),(140,1148557009911996597),(142,139102515527708),(162,16980279383),(165,122113314269277611119419424),(167,13208377720715449065513),(170,75263602133745854196228249),(171,127557644492933),(175,72540235113777322879426582),(181,1013431976379195590),(182,1148524020670898357),(183,15053106167432971141196),(184,2576145827361938025335411807076393),(185,1148557009912258713),(186,945851479941213921694813511790),(187,1139528367697231896),(189,968376734893375635),(190,1013428127954018461),(191,123709622493304),(192,136351656353846),(193,8043649699386536173714),(195,326707962743019720652619255306788776673424),(199,12987016787980898795549),(200,824256598411124871),(201,37480131907821365579317276),(202,4685909891718998056985),(203,544759509646406076895413289100),(204,38387453524891682856165417),(213,1139510223473844372),(214,864796144030818462),(215,711647910324084761),(216,8052963448264860111160699103977497),(217,9187555032727920631942),(219,557121078272726585324201902213),(224,1139534963693494445),(225,139104932995288),(228,132506655056079),(231,999917878962077875),(238,8117549295912521187534),(240,10330415388002196004872),(244,8117549295912655429838),(247,106115153993840),(256,1013428127484076185),(258,77378373754336014643904687),(262,136904298405940),(274,69521204589670399349014662),(275,1315111018065862660),(281,846776247359053957),(287,37781330218942360132517910),(288,71939646596776408078729384),(290,8818579599613347905704),(291,1139528367697477686),(292,16980295765),(293,15237582615368918556697),(294,591805464999363113123472277637),(302,77379554481080115515359377),(303,5111761503278724526136471925997736),(304,16980295892),(305,1153027619224346784),(308,1035927981531652233),(310,1240298252897607266446453319755598093772856215666644411521523089801225),(311,1139528367697362984),(313,1736825),(324,77380144848943670346965168),(326,954848891298914397),(327,38083487868852574695555102),(332,6382978816356022435886),(333,4575283464424686731308),(335,13577312605488242360365),(336,54710461067571678857928765),(337,4685896368825488080928),(338,4685909879623765975069),(341,12819341489),(342,136904701411492),(343,15089999637986056552494),(345,131404123218092),(346,918838238302544004),(347,8264852992934283845665),(348,130302598029444),(350,1139528367697264668),(351,38387564200831634563891241),(352,13909417042062300684319),(353,1148557009039663292),(354,1013430327178879126),(355,7895918115861831000198),(356,136905372664001),(359,1144037465621446861),(365,42207857236281117949029383035178713247),(366,5192928283521582204839591849230480),(369,11806488200064071442464),(370,572010485164548127),(372,9298240004618699743365),(373,628946386297930151885222052014),(374,1139533865389334624),(378,66800715545543184231907476),(380,869295345544536214),(382,9445602261083425579153),(384,7121258456904314945672),(385,9445602263832808644761),(388,106115355779217),(389,132504104681649),(391,140202699579596),(393,77078356174462170967818414),(394,123159530381408),(396,4482878044082744748514611005898892),(402,7121204408210355814535),(404,8782540869556344792471200375939080),(405,136904768659609),(409,139104396042404),(416,38386973832963681350393873),(422,8191322751510859112615),(430,1148557009174143191),(432,138552827101237),(433,138554572144725),(435,8486470664936548933766),(436,1139547059529613432),(437,136353669906485),(438,53199193175658590463164552),(441,1000293939306747561356342763552),(442,1445725305884500000),(444,136904701485197),(448,574474002033391397286920388745),(451,140204713058492),(454,126457864577158),(458,16712081601),(461,631424382291869182459486142654),(462,89464680079549715785760804),(463,138553498476640),(469,1720444884026351671),(473,76776087835077566113988807),(481,38387564200849226951163935),(482,140204712902849),(483,72846562344937013403631797),(485,108210888628098510292172878),(486,2292169806059659504054935750869000),(487,106115691282591),(488,140200686117036),(490,1139537163924217958),(492,869299743590965396),(493,9408974489714014150812),(497,96718751479049958212427805),(502,9187518996781659922564),(503,591805161882311353947127013526),(504,9371810781190369230996),(505,819741999438700567),(507,77077913344508114605678737),(508,1148541614467752086),(509,136904298897601),(512,138552693170260),(527,77379554463065167250063519),(534,123625283092460842499850244),(535,9445881515601102094555),(536,5172635970095348083144870864814295),(538,72846082454832482526281868),(539,66497598583873594096517260),(541,7822234720708013490204),(543,76775645027646455489872070),(544,76473819225449491799990417),(545,224306412503116),(556,314470925933356879279032705049),(557,572008833883758614),(560,69521204589670402503131270),(562,136905372786881),(563,1148557008301703325),(564,9445602263833949544608),(566,77380661425339424266764448),(567,140204444491989),(568,1148550409083945012),(569,75264524615086170844102863),(570,9187491959239500570760),(572,8302007728900404772999),(575,972895731106570390),(577,15436669071),(579,1013430327178879111),(585,16643711061),(587,1004420928699408543),(588,11806208965891655467037),(591,1148557007093506231),(604,11843246591219194896409),(605,139652339056725),(606,1139537711398584407),(610,1121517267924459716),(613,1139547609352380569),(614,77380587629354832205881492),(616,138555109081173),(617,1013428127954034847),(619,1139547610023633044),(620,1139547610023633084),(621,139104127500494),(623,9187518998433007837353),(624,864776896871931929),(626,1080995317242536140),(645,9445881502405955821775),(646,136353669906519),(647,6752301057431852613767),(648,138548666638360),(649,9445872504552818409685),(651,1004404982089474194),(652,999917329071923353),(654,959370086870974611),(665,1139547610492436564),(666,10330361346456203501573),(668,824258248953766023),(671,66196547783641049131622548),(672,9408960997608440193181),(673,1013431426824708302),(676,309519165960660268824102510624),(682,1153060609606656157),(683,1139543211641413806),(687,1540284404982276118),(688,1783495277937418316),(694,12986944721041146249247),(696,10330415394599735599109),(697,38387564200831633624129561),(704,136904701649109),(709,990910679572979859),(710,77681453790995006733983796),(714,14351859657960319279148),(715,106391228194838840603238431),(716,70427898945374173921714324),(717,1144037465621373086),(718,11806353092076122742801),(721,257506036793989633953746829320),(725,37480131907821365780660252),(731,4685864824934183936020),(738,5213094309532466498054025662046344),(739,633902377437149884406499500192),(742,77380587557299986947023036),(743,1139534965237276850),(744,8597155632980245651604),(753,1121528813534683332),(755,117661972242518),(757,108202919607636518030991401),(758,131407277514886),(759,1148550411634614491),(760,986407080079646870),(761,103366240968851),(764,959372835650044061),(765,139644487065687),(766,77078282337941882249027756),(772,132506654777517),(775,959372834509135924),(783,9261301474976778084557),(790,5111783786803894572790384032129188),(797,34156250045217882449068076),(798,117661972275286),(799,77379554490087315307290784),(800,8560329698275535167620),(801,1076479072627450006),(802,77077913376038260135559344),(805,70126220951332925597876375),(808,8523409190731657134287),(816,6936696433976968110220),(820,2576145827361974932342054689685536),(823,846781817800406069295389548550),(827,4685864843627156725785),(829,53171695937605381092073609553877737504),(831,1013428677710028948),(832,38387564205356125113475113),(833,15503646772),(836,9335137996365679403184),(840,38387564200831634429632560),(857,279807698175895012607363776544),(863,1017933926738911410),(866,2292184664666115886695800855928864),(868,15502590004),(880,1860056472676524094),(881,1135012671898640540),(884,968361341193601156),(886,8523395679932774604932),(888,29319919527919613718749209),(889,68009641311112967805321352),(920,38387564200831633624137759),(921,4685909874125201203225),(922,1153058409308496087),(923,218254266122244),(924,76472859940697968619978892),(925,106115557081140),(926,222652312633348),(927,34155733495824480477560849),(928,7969808684294551576709),(929,756695457309204614),(930,31435871731111196889522201),(931,18740379517029239962648584),(932,89464680084040121072164881),(933,11843318661460032880688),(934,15200680120022714261529),(935,108206203155103788065808425),(937,5679297543922090788337194671267865),(938,139104395731121),(939,8892371094902989766861),(940,7969808679346279424133),(941,77077507502626044578029774),(943,9445881522747323621566),(944,3449113),(946,3514649),(947,3547417),(948,7969961829225024659588),(949,8523395679382683246727),(950,131957436235919),(951,161079661477892),(952,119861063303365),(953,8191322758108935544991),(955,257509664014224383754369138696),(956,99517749108884),(957,3481897),(959,3547433),(960,1121518367436087494),(961,106389641527148872808505361),(962,217707194990636),(963,222657145061452),(964,8560266648430977654948),(965,224854020571180),(966,9298113844446847803421),(967,1139547610426122409),(968,18135842811238431282331656),(971,4464621008333759127584),(972,1148557008301646017),(973,140204712779969),(975,136905372737751),(976,3547447),(977,1148557009375387855),(978,3350845),(979,62870046294220767264604295),(980,4685864843627962032153),(981,118209782268051),(988,3547457),(989,76473450434700799750308045),(990,972895731307413637),(991,3318087),(992,9187478466036428349572),(993,7859128211055597133957),(994,1134992872366907445),(996,217709342736460),(997,959367338091905177),(998,140202833862860),(999,1153061709319733421),(1000,1753173),(1001,990910129816895621),(1002,53171655372784662705294763112205115417),(1003,972894631594926228),(1004,136904768676053),(1005,3449175),(1006,3383607),(1007,2031669),(1008,140204444541135),(1009,99517144924307),(1010,314470925970277389024216031263),(1011,1148518522240204950),(1013,1148557009375371469),(1015,1153061709319749852),(1016,4464580475937247166496),(1018,3383655),(1019,3137895),(1020,3481959),(1022,1148557009375445212),(1024,100061396803607),(1025,117108257235078),(1026,96718751479049957876768785),(1027,4685981958109330333737),(1029,3481969),(1030,111225861386506744732450857),(1031,1144046262788145343),(1032,9445881515601102069975),(1034,712789),(1035,1736757),(1039,959367338091946117),(1040,824258248953725061),(1041,10134659209),(1042,7969961819875954598024),(1043,3137905),(1044,8486475169637499846793),(1052,7895909108658213396501),(1053,19647369056666439204921348),(1054,279794096136858633875023380488),(1055,136350045741086),(1061,136353669947512),(1063,16644735101),(1064,9408852906269715611783),(1067,7969736621752241520786),(1068,136353670217758),(1078,138551350992960),(1081,9335137998564702724284),(1082,38387453349227657217417241),(1083,1265581320789680160),(1094,5152356033651433625917178143752360),(1095,574474002033391397286920388742),(1106,1144031963700273247),(1107,9187564022333042851999),(1108,77078208487905295748047000),(1109,1153061707037786271),(1112,5152286701150219508270539199398030),(1113,314466089934835922396606816260),(1115,1013430326977274009),(1116,123159530176565),(1117,123159530176599),(1118,16711950553),(1119,572010482681241625),(1121,7822131125818801946679),(1122,4685909894469454659606),(1123,16711688304),(1124,77379554490087315307241629),(1125,7969714099905478410372),(1126,1967628966458616865710637108477956),(1127,65289927318511757412171910),(1135,138550679609398),(1136,7933045821429597528223),(1145,139652204839033),(1173,9298194926832661831741),(1174,116558702518300),(1180,104465886683271),(1181,2892073),(1182,126458065264742),(1183,99517413433477),(1184,104465887043734),(1185,846776247090651269),(1186,1720444882952577055),(1187,869294245831483545),(1188,9408812373322977894598),(1189,3383639),(1190,1265545583842869270),(1191,154485544902678),(1192,2287643980713353723924),(1195,959372835784204340),(1197,77380587633869974691758132),(1199,1153061708313116883),(1200,1153060609606951132),(1203,3468379716618840883220),(1204,38387195238940657437827097),(1206,77380144799411771899838671),(1208,9408812373322977501337),(1209,99516071190662),(1210,3383679),(1211,56826191963905616159858828),(1213,87421443301508),(1214,4685896380920115945503),(1215,69824827285535),(1216,1148557009912430812),(1218,136903761535060),(1219,119307280253012),(1220,119305065365528),(1221,119307280253024),(1222,115457101755155196991250463),(1223,1080943082923106385),(1225,9150310206077084893214),(1226,257511175503540295367743766536),(1227,1157494381789249600),(1229,1148557009912299708),(1230,1148557007965921461),(1231,34155954870289456265691158),(1233,38387564200849228897583136),(1235,111225640025578959729721392),(1237,1148518522240098454),(1239,3514721),(1240,29319919527907518755242016),(1241,1842034374364053553),(1242,9187491976835109216406),(1243,12987070831177568067609),(1244,1153061709319864508),(1248,2629943),(1251,689132662241525788),(1252,106115355779241),(1253,9445872513898734067886),(1256,117108257234996),(1257,84122639433780),(1259,1153060609002799292),(1260,3320765255823988736044),(1264,117110606307475),(1268,9445872513898734166197),(1269,990910129817165977),(1275,1139528917520195737),(1276,121510330744989),(1277,103366375415956),(1278,105015844151461),(1279,3416373),(1280,119307280253014),(1283,140200551833772),(1284,38387564200831634563891248),(1285,140204713124072),(1292,139103053660317),(1293,1148557008301629628),(1294,38387564200831634563792928),(1295,227055460081686),(1297,7969862734086948462728),(1299,118207768879236),(1300,100615582834820),(1302,4685765761687045324832),(1303,117110136283270),(1307,138548666081304),(1308,38387859353261304466300969),(1309,869298093920936096),(1310,824258248282652820),(1314,711652310518341665),(1316,1076464776828543126),(1319,1153061709319880926),(1320,124807321936022),(1324,139100905971886),(1325,3449129),(1328,227052842434582),(1329,100617461989524),(1331,138548666343448),(1332,138552693424152),(1333,7674732831760427630725),(1334,1139531116677685405),(1336,1139529467276009619),(1337,139104932995241),(1339,62871706505693199774892168),(1340,106115020243117),(1344,3514711),(1345,36573843402994766265679897),(1347,855784546192687254),(1348,1139511323186667653),(1349,7010586990314388881432),(1351,116558433525784),(1353,29319919527907518889558048),(1354,9445818464106941382829),(1359,139104932921537),(1360,140204578291884),(1361,1441249191900184608),(1362,1148557007496159389),(1364,9445881522747323621569),(1369,66498890031610683836121220),(1370,103366375415972),(1371,10330424401798990340103),(1374,927853684095951003),(1377,103366240927878),(1379,1044959372592316565),(1381,103915996954781),(1382,279807698323500492044639010848),(1383,279807093712985204193264795680),(1384,1157565308677881968),(1385,1157562001888608368),(1387,100066161860671),(1388,2629913),(1389,1474645),(1390,19647258394216945212899348),(1392,79172421296209),(1393,1139548159443697837),(1394,11437274089914821238809),(1395,1139538264241578148),(1396,1139538261221646472),(1397,1153061709319880894),(1400,10330613552982870097937),(1401,1044959372659425413),(1402,117656267792479),(1403,1139532216055480524),(1405,139103053717710),(1406,106389641590200916993515552),(1408,136903762026582),(1411,1860056471602651158),(1412,86867257270295),(1413,2064437),(1414,990910679572709509),(1417,959367336615452819),(1420,136904768675993),(1422,76169411045732989051043988),(1423,99517748904069),(1425,1044959372122824868),(1426,139654889193557),(1428,972895731307806868),(1429,11806479192864883712025),(1431,9445602264933125587089),(1432,591805464999363113123472277638),(1433,1080995317645164711),(1434,9445881489759759761553),(1435,140754200305879),(1438,1720444884228038750),(1440,140754200305877),(1441,136905372795105),(1442,136905372786913),(1443,136904701427878),(1444,963857191877664901),(1445,66497856833787026402869393),(1447,136904298913985),(1449,1013430327178879174),(1451,118209782145156),(1452,79167588868105),(1453,17181909223),(1454,136904701649089),(1455,1265581320789745686),(1457,42540407589477549259031706479166587036),(1458,846777347407536262),(1459,1144046262788087982),(1461,8486452634044358377606),(1462,972869339471618183),(1463,7969808689242353901701),(1467,69520245214845787398537369),(1468,972865490711134341),(1469,16711999704),(1470,1139510222534189209),(1471,136904701649049),(1473,1153027619626934417),(1477,1040432131183337631),(1481,1148524020133937318),(1482,1013431976379195542),(1483,103366240837765),(1484,126451958226985),(1485,1153060609606951100),(1486,8855473099851636269140),(1489,7969952809929397239961),(1491,124807187701924),(1492,124806717800596),(1493,968391031027835033),(1494,9445881521095975510191),(1497,1040432131183132807),(1500,131403921899695),(1501,9445881522744773197999),(1502,100617462079638),(1503,38387453479834795660148768),(1504,9335183005420965167254),(1505,963870386419851397),(1506,2576145825245948775514051426197536),(1509,1080943079768596521),(1510,100617461899397),(1512,1148518522441531542),(1513,572004985794191382),(1514,8855301943827497287845),(1515,1148524020133961878),(1517,136904298922177),(1518,6494006103054195196039),(1520,9445746381770133438623),(1522,954848893111279751),(1523,104465887043719),(1524,9335065929974743187604),(1526,139101174472878),(1527,9445872506201682968733),(1530,7969817686545936883860),(1533,9297978754048064987190),(1534,9445881516150320775340),(1535,138548934615101),(1536,131949516365865),(1537,1148518522441425049),(1538,9445818439364506919072),(1539,138004548583588),(1541,1139547610023469209),(1542,7896021713497137275014),(1544,11437373174605322436639),(1547,453139858071396603970599354503),(1549,103366241173637),(1550,1139547609352544449),(1551,1153061709319749822),(1554,1837530776884428881),(1557,12986944727639021322271),(1558,9408654724793481027741),(1559,11806425149670160670752),(1561,968373436358566035),(1562,4685909895569302077472),(1563,4685909893919564873760),(1564,1396149973036507155),(1565,968380035039117471),(1566,968380035039142047),(1567,108313439338637),(1571,12986944727088862855199),(1574,9445881522746920779964),(1578,13208337187766832390185),(1579,14093884489946423025695),(1580,8117540287063797440669),(1581,9335025395928627847325),(1583,1823973793681547270),(1588,12987016787981436035104),(1590,1396185707164459033),(1592,7969961827575153287318),(1594,9445881522747390484639),(1595,1139542110049312935),(1596,1139516820879220884),(1597,4464580457792821952520),(1599,1139516820879220900),(1604,990910129817288852),(1607,11806479192865621934111),(1612,8117535783463230546077),(1614,7932955736241568268447),(1615,623989487689483388551901184148),(1617,1148557009375428796),(1618,1819489987478298665),(1621,1148548762098712766),(1623,9408979020803646873781),(1625,999917329072046230),(1629,1860056469454905366),(1630,1148550411030372524),(1633,7261652348774667755357265938145318),(1634,1153060609002537147),(1636,1121517267924459668),(1637,122609975935006),(1639,257506036793998641153001570312),(1640,138000857333908),(1641,8523368657784918950023),(1643,1153027619625877520),(1644,77379074744117759553290256),(1646,2398355985748178763798),(1647,70126220951332925597876358),(1648,1855518784765689888),(1649,38386973832963681350451225),(1650,255035295425001063863829135382),(1651,77380661420845722727334094),(1652,77380661434356521609445582),(1653,1148557009912176828),(1654,9445881522747591794847),(1655,8523395679932774531204),(1656,38387564200849228897681440),(1657,66498484090639526938181777),(1659,9445881521099398045855),(1660,959366238379032733),(1661,4685968444011913281567),(1662,140204444623064),(1664,7895918079571503816727),(1665,1396151622303997977),(1667,7674638256168252850309),(1668,139101174472756),(1671,131407076188294),(1673,140754200223897),(1676,140204444491992),(1677,9335065917328211574932),(1679,1139548160853287132),(1680,139104932864153),(1683,15680241429891131244592),(1686,1085491219885859022),(1687,140204444491929),(1688,140204444418241),(1689,7969817696441138839687),(1690,3579091739247999451158),(1691,8191327264458147291289),(1693,1148557008704340161),(1694,7969961813278951940243),(1695,139104932790465),(1697,69521204589670402033369222),(1698,1035946675980648595),(1700,972864940955279495),(1701,62870046294216368882516103),(1703,136904700387367),(1704,7969961801733610020999),(1706,972865490711117959),(1710,1085495068713197741),(1711,1153060607123431581),(1712,139102516584605),(1713,140204444623079),(1714,131956831363177),(1716,17114800369),(1717,136905037242564),(1718,52896666541324006669254792),(1719,824246153117843588),(1720,100615985488004),(1721,117110136520837),(1723,972895731307823254),(1724,1139540463332327612),(1726,16980582641),(1727,62870636553997930703454343),(1728,8486358058452854882472),(1729,91819355553924),(1731,136905171460193),(1732,8265136760400524206236),(1733,9445881505702342967468),(1734,99517748977797),(1736,9408965514402811355326),(1739,9445872506202488479932),(1740,10330568516987066195975),(1741,100617462063261),(1742,7969961830873688367239),(1743,4612122917624860639254),(1744,1540278906014588953),(1746,77378373745324965554774164),(1747,137454457340082),(1748,990910679573217413),(1749,887312492832915590),(1751,10330613566177009647636),(1752,11806208971389683367967),(1754,3579082729297818148893),(1757,711654512695975969),(1758,9445881521099398504670),(1759,1148536116774953113),(1760,9445881516150522241214),(1761,8043649714781443809426),(1763,7969862721992052097172),(1765,1148557007965921437),(1766,77380587593326034985533609),(1767,9445881514501254660255),(1768,9445881516149314142367),(1769,9335178530960543547549),(1771,1153061709319626942),(1775,9335174015816043831444),(1777,1148557009912316094),(1778,9408879927867479834831),(1779,140204444549313),(1784,140754200305817),(1785,136904298733721),(1788,999917878962176135),(1789,8191327264457945718919),(1790,8191327264457945768071),(1791,139104932864215),(1792,11806353092075787255839),(1793,1121518367436087431),(1794,1139543212446990500),(1795,3468379716618840866835),(1797,17181909161),(1800,14093884482798926438455),(1801,12987016787982039588881),(1802,8191322758109539254407),(1803,7121289985950399848601),(1807,1130525566757953671),(1808,11806208975238779346969),(1812,77379812613877415105822880),(1813,77380144857966262831538351),(1818,9408852908469007302810),(1820,8191327264458146988164),(1821,77380587521267341637361870),(1822,9445872495206566863053),(1824,1135039063399170237),(1825,999919528296767623),(1826,136904701575337),(1827,111225344864159681416273961),(1828,1720444884026400823),(1831,170434436251703),(1833,9335065932172424085664),(1834,11806353092076257116189),(1835,9445881521098123239623),(1837,69521425955105635693084806),(1839,8117436686676624883865),(1841,100616455241875),(1842,111225344864159680141066285),(1843,1139543211977179324),(1845,140204713124056),(1846,140754200207513),(1851,139104932995303),(1852,99517144965267),(1855,5172583969358076896419974768468118),(1856,100617462005910),(1859,8301958157414907936913),(1860,1144046262788145329),(1861,633902378470167533840254664852),(1862,1153058409375604949),(1865,139104932921408),(1868,959367338091905181),(1869,711647912471830561),(1870,9445881522748464226476),(1873,999917878961823879),(1875,10330415389101976133654),(1878,614085967227608350223638904980),(1879,8302034750497363517593),(1882,11474383756343523115049),(1884,869298644213735593),(1886,968374537145360519),(1888,572004985794191385),(1889,4464580457792821968916),(1890,9445872482560169468049),(1892,116010624778388),(1893,1139538264241643693),(1895,61151627840759837748313717404443615249),(1897,136904701567129),(1899,16711876777),(1900,136903627448473),(1901,140204444491991),(1902,77682855991273379860316352),(1903,140204444549345),(1907,140204444229801),(1909,1139547610493493461),(1911,4685909891719199383577),(1912,140204444541121),(1914,9445746396616225054880),(1916,1121515609998917656),(1918,1148557009173881015),(1920,1139534415213011092),(1922,1837521980522930254),(1923,126455112474729),(1924,83572547723273),(1925,1148557009174143198),(1926,1396172513025007638),(1928,9445872508951737106596),(1929,1153060606586691772),(1930,117110136447123),(1931,633901772789642017670159401105),(1932,141303956119637),(1936,1396163716931960851),(1938,8301994206003069091976),(1940,4685981958108659130390),(1941,1139534415213011140),(1942,7464233777429770646554098381996108),(1943,999917878961578119),(1944,11437553330685045162015),(1945,1720444884026613847),(1946,1013429776953213073),(1947,123709689569425),(1948,1148557008301383839),(1950,10330469432297236119560),(1951,1585320401457225760),(1956,14093884489946423287870),(1957,3320765255821304053764),(1960,116558434082840),(1961,140204712665279),(1962,136904701550745),(1964,636369190276781484079974629518),(1966,864795044384989340),(1967,8560329705974398238855),(1969,9408965508355497320620),(1972,140203907670182),(1973,131956831232041),(1976,1396172513494884393),(1977,9187514498681872752846),(1978,37783101318059662709833774),(1980,1860034478551121945),(1983,549711271242537766876087525511),(1987,1139534415213011077),(1989,11806353092076257017881),(1990,126457663250599),(1992,959370086871089305),(1993,38387453493357689371549721),(1996,19647184611749197334495236),(1997,119996218021148796307800068),(1998,1720444884026400827),(2000,14942047361034562379782),(2001,11806425149670295044137),(2004,1639378441399312428),(2005,119860794851527),(2006,1860056472676524126),(2009,1819524072808636460),(2010,1139540463197888669),(2012,1860056471401144375),(2013,116561924366473),(2027,106115691372716),(2030,11363487112520941248532),(2032,1153061709319626945),(2034,8302030215556687446044),(2037,9445881521098123124919),(2038,1148518522441375892),(2039,1148554809680715873),(2040,2029313002487754702868),(2041,132506990731460),(2044,716156463525970052),(2046,54709649410832983379918876),(2048,9408852893623049855136),(2049,972865490711117847),(2055,9335065917328211648672),(2057,140200551743647),(2059,5756032705080064180249),(2060,2031701),(2061,725163654659670032),(2062,103366375415977),(2063,127006747828393),(2064,77076068480927015890034836),(2067,28412966733120985450618902),(2069,105015642783903),(2071,140202699489439),(2073,34156213156237184156049425),(2074,99516339626118),(2075,6678405983748827086872),(2076,9371648620262064889941),(2077,702645111263600673),(2079,77380661434356521609183406),(2080,8892375605650314879142),(2082,824246153117745284),(2086,1842018978516606982),(2091,761192459464155268),(2092,869295345343234214),(2093,9150287705672744869909),(2096,1144014922813980820),(2097,7822243731756700311687),(2098,58035486812987758201766036),(2099,1544804498760589406),(2100,29319919505384022590332953),(2101,140754200354985),(2104,3579082729298489434143),(2108,1085498917339480236),(2110,92919001399433),(2113,815247201072816281),(2115,2064469),(2118,1139538261221646489),(2120,436899747228540953),(2121,138553498271829),(2122,123709890871453),(2124,74962182511230070920511590),(2126,19647332212716788175257620),(2128,76171182117836391183908996),(2130,5172633491494854327299237135769750),(2132,11342110805),(2133,896316943107244164),(2135,12987016787981905371153),(2137,6752310067929776644246),(2138,9150296699128104280119),(2139,9150404802562061434967),(2142,111225344864159682556985361),(2143,139103322218702),(2144,139100368904339),(2145,9445881522747994398879),(2148,9445872500154369015981),(2149,1139547609218162841),(2154,9445872497404247769248),(2159,139104932913345),(2161,8264961069979492081695),(2164,1153061709319610556),(2165,38387564205356124442247190),(2167,9445881516149313994911),(2170,139104932864213),(2171,77380144848956864553672879),(2172,515044718533180521813973803150),(2173,8264843959344669401113),(2174,500916249433740749382464885348342731997225),(2176,7969817686545936883848),(2179,626467785914823264191076696196),(2186,67103020796430335752716433),(2187,154485075001366),(2188,1148541615004565708),(2189,1139534964834541732),(2191,77379554481078466382405785),(2193,6641530511650326749316),(2194,131956831748201),(2197,77380661308242536427020448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613815 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4443c583b7001d 0xec411f400f83e2 0x8fe7fc81628223 0x184c2e582e907d9) (w 0xfb6117878885d3 0x175c33c86cf1c81 0x407c11783ed0842 0x41ac30985cb1b0e)) (q (w 0x218472284fd10ca 0x230425e8a3687db 0x184c3ec886307da 0x23d4309832b10c2) (w 0x2b6a25ec69f07db 0x12f44808613211a 0x5dc53344bd87da 0x12f61f684b7097a))) (q (q (w 0x12f41f684b709bd 0x197e4ba8e48897b 0x12f446086a307d9 0x173c1b28de287db) (w 0x4b400443658b12 0x21942c08a68897b 0x5dc38a87348b9f 0x160643285cf0b02)) (q (w 0x14042e7c8bb1225 0x19962c08b7b09f6 0x33ba338cd510011 0x2dfc33244bd897a) (w 0x233c46045818b02 0x12f40918cee8ccb 0x19e640a88e6897b 0x2dec28088e509f6)))) (q (q (q (w 0x2401981be8cfb 0x2de44128d3d1b86 0x31c2363c1ff0252 0x2e5c46546cd8252) (w 0x288c07583991a7a 0x74c61a46e58416 0x240239ac56f0792 0x2cba3a8c67d21be)) (q (w 0x3dfa0b6cb3502da 0xb3c44a880f052a 0x25fc2408b67088e 0xc481888d2142) (w 0x361c5ad8b310e16 0x1419f85cb0c16 0x1b0c769859f07da 0x28042c088c70cc6))) (q (q (w 0x1d4433e86a50a02 0x217a167c85f16f6 0x7f43d3467d9eaa 0x1a7c33e88f48ea3) (w 0xab659182ac8cfb 0x8fa3bec3371181 0x8fe0fe8d490eb2 0x34f407587591195)) (q (w 0x3b4c42f478b89f6 0x182c50589008f4f 0xcbc36d47ad8cfa 0x1adc29e84ad1b4e) (w 0x280437688f68a7b 0xc0e58bbf0ace 0x182c3258cdf07de 0xbbc67d88950b96))))) (q (q (q (q (w 0xfb41fa833f0d4a 0x1eb448180050776 0x18dc42f8581059e 0x1b32242c481090a) (w 0x121445646cd89f6 0xac4573448587da 0xb845e580a50102 0x159c36689168563)) (q (w 0x227c1f781cb177e 0xdc00182b119f6 0x182c5a3864b19be 0x121449888b50b96) (w 0x1924244848108f6 0xfb41fa833f0c6e 0x240c00283bb0cfa 0x217c2c082cf0f5a))) (q (q (w 0xb862c08d87088a 0x1ee43a888051085 0x25fc4188455112e 0x9bc3178f491ad6) (w 0xeec33e8901120a 0x217c16787ad1206 0x223c2c08d870c6e 0xb841f685cb0c16)) (q (w 0xcac1bc8005067e 0xb8442f87a70896 0x92448042e18c16 0x1e9c170867d07df) (w 0x115657a8bbe85c3 0x11540e582db1d35 0x139401f80810562 0x3b2c312843f1d12)))) (q (q (q (w 0x9bc21391071ad6 0xc5bd85011202 0x167c19f888f0702 0x240c1dd867d07da) (w 0x217c16780050f5a 0x172c17084470892 0x16046c386370c16 0x1fba040c85f1da6)) (q (w 0x1e2c460426f8dfe 0x252c33742b18412 0x30bc2a487af0a5a 0x44400783830c42) (w 0x13408a81f11b3e 0x9b41388f20859f 0x202c5958daf0002 0x1e843b3877f1296))) (q (q (w 0x1fcc3f487ed0f72 0x1440268053059e 0x3a136c2ef022a 0x20f43b383830fe6) (w 0x7c4088826d02a2 0x54634f8896801f 0x21d2136c1151a01 0x9c643f88e7070a)) (q (w 0x257c34785d10675 0x7c446242cf8dea 0x340c44a42db822a 0x976108825c85c3) (w 0x172c12f824d2141 0xe0677788f6849b 0xecc36082950481 0x428418f84471b4e)))))) (q (q (q (q (q (w 0xcfc44685cb0012 0x1c425443ed800a 0x3d2a21fcabd0342 0x30e406e8ab718d2) (w 0x1f743b089af0ad6 0x1ebc3d987b7177e 0x361c61b8f8b0c6e 0x23e41dd81f105de)) (q (w 0x238c45688fd11ea 0x19ea22ac0050102 0xeac3738f8b05ce 0x1d743b289750f6e) (w 0x3cf2173c1f10776 0x353c6d043ab821a 0x20b43d087db0692 0x4541dd8e491062))) (q (q (w 0x141a242c0050102 0x2dec0408143168a 0x182c2e582ac8913 0x9c42428024855b) (w 0x12d46d38331032e 0xab400381c70766 0x18dc407844706f2 0x6cc0218481007e)) (q (w 0xba4446825f049a 0x16d42d789031202 0x2d6c76f87150b7a 0x1419f85070912) (w 0x2dec46080810286 0x965bd807f0c16 0x1fe329858f149d 0x2dec01284fd11f1)))) (q (q (q (w 0x17dc51d8240804b 0x175c720833c8367 0xfb411c8ac7055a 0x90644684dd0872) (w 0x960128b5d11f1 0x1419f82410a0d 0x167c5bd80810286 0x379c2e58465004a)) (q (w 0x23045ad87170c16 0xc7415981b28483 0x104419b82a90d26 0x1419f83990bf2) (w 0x8bc31682e88367 0x93630988c116f6 0x20400284f30701 0x240c47a802516f6))) (q (q (w 0x231c47188fd1ac6 0x421c73b88fc84bf 0x3c457425f84be 0x97c2ef869f11c6) (w 0x140408115004a 0x22b2138c9031bce 0x9c425b88e3001e 0x9412f85df1bce)) (q (w 0x240c0028081022a 0x1cfc66b400f8c16 0x230435488ad11c6 0x20412f802516f6) (w 0x7e407c81b284e3 0x141c471889510f6 0x2dec46080810286 0x1fa44db80250b3e))))) (q (q (q (q (w 0x6541d782710496 0x3c2b38eef12fe 0x20408a84cf004a 0x1b0c331824d000a) (w 0x41347cd400f84be 0x23d206ecab701ba 0x3c34f81b39602 0xd94225400f96f6)) (q (w 0x195452c829719d6 0x3b2c22a89030fc2 0x23042e58d870482 0x97c33180250b3e) (w 0x3c25b89010c16 0x12dc46084df03f3 0x3c48080c911ee 0x272c6758af68483))) (q (q (w 0x225486187e114b2 0x23040a186b50a0e 0x41c448184cf0b3e 0x9040d9802511c6) (w 0x3bc4002808116f6 0x3c48089030dfe 0x2a7c4bf82708497 0x159c16d88e30f1e)) (q (w 0x6cc08a89010496 0x2dec04080050482 0x238a120c00f004a 0x1fa457e424b9f26) (w 0x238c65d81f119c6 0x92e08a85670496 0x15ac2b080dd1e09 0xeec17782e7177e)))) (q (q (q (w 0x361c473863703e2 0x6cc456852703f2 0x2dec04080050496 0x437c012825f0482) (w 0x407c00e864083f3 0x7e43098b0115d2 0x437c12588c116f6 0x97c0128081000a)) (q (w 0x1ad47f789ca800b 0x240400289030dfe 0x9400782410a3e 0x1a8c0d940059182) (w 0x2040a183270062 0x2bec69d400f800a 0x20c43d08c6c804b 0x3e0078b7a8063))) (q (q (w 0x238a040c207083d 0x3c58541f9918e 0x3bd488c4005800a 0x339a007c25d0b86) (w 0x10c437d42419cae 0x15fc27b87090df2 0x111423d8b628497 0x9362178ce70dea)) (q (w 0x19b433a844f0c75 0x43d46ff826084bb 0x9861068b0b04bf 0x39a138c8bd1dad) (w 0x4cc27440e78a8e 0x78c80b42ad8966 0xb6e121839c8567 0x2302173c3b10b29))))))) (q (q (q (q (q (q (w 0x18fc3c042e98732 0x15e4217433789ee 0x2e8c4604365800a 0xe061688d0686f3) (w 0x1312018c03118ad 0x41a21cccafb0ee2 0x1204527439d8aba 0x371a1d9c58f1292)) (q (w 0x3dc3e943ed8252 0x10c660d88c0883f 0x204a160c56f0581 0x5f446044398cbe) (w 0x113e07c88c082fb 0x3fca22ac4a10f75 0x1bda232c6250ee2 0x2302242c64f1c56))) (q (q (w 0x250446040eb81d6 0x11242c4875a8913 0xc7e18f88c08943 0x7160e282ab0141) (w 0x10da25ac7071ba1 0xfa445540f981f2 0x13162708ec2886f 0x23021d1c3a31181)) (q (w 0x251c46042298452 0xcd619a88c089bb 0x230219cc3391181 0xe2c46044df927e) (w 0xe5e1cb88c08717 0x230219dc33b1181 0x25dc460433d867a 0x15864a188c089cb)))) (q (q (q (w 0x230207ac0f51181 0x38446040e581ca 0x3a607488c081c3 0x2302077c0ef1181) (w 0x8b446040fb81f6 0xc6e18d88c0845b 0x2302197c32f1181 0xc7446043318662)) (q (w 0xe461c888c0863b 0x23021c9c3931181 0x8d4460422f845e 0x8e611c88c0846b) (w 0x230211dc3270475 0xe9446043a7874e 0x160655a88c0874b 0x23022caca3d1181))) (q (q (w 0x2b2c46045b59512 0x177e53188c08b7b 0x23022fccc051181 0x2e5c460460b97ae) (w 0x188660188c08c27 0x2302316cbab1181 0x2c74460463b8ef2 0x190652c88c08c7f)) (q (w 0x23021f8c3f11181 0x2f44460464996ca 0x197e5de88c08c97 0x2302337cb6f1181) (w 0x2cbc4604675963e 0x19f65d388c08cf7 0x2302360cba91181 0x30cc46046cd98b6))))) (q (q (q (q (w 0x1bb641088c08dcf 0x230239fcab31181 0x1f8c4604751981a 0x1de663c88c08eb7) (w 0x23023c5cc7f1181 0x3264460478f995e 0x1eb64fd88c08f4f 0x23023ddcc3d1181)) (q (w 0x31dc46047c7933a 0x1f8651788c08fb7 0x23023f1ccf91181 0x2e0c460480599b2) (w 0x20865f388c0901f 0x2302412ccd71181 0x36ac460482d9b36 0x21d66d288c0907b))) (q (q (w 0x2302446c9e91181 0x363446040c18182 0x22664b988c0911f 0x2302457ce5f1181) (w 0x39e446048b593d6 0x231674c88c0917b 0x2302014c0291181 0x1d6446048c79a7a)) (q (w 0x232e6af88c08eb3 0x2302467cf151181 0x2f34460481f903e 0x25061938f5c927f) (w 0x23024a1cbc11181 0x418446049479d02 0x254e75c88c09293 0x23024aad0371181)))) (q (q (q (w 0x41944604959985a 0x257e80e88c092bb 0x23024b1d0011181 0x346c4604965a01e) (w 0x25be81088c092d7 0x23024b9cffd1181 0x3a2c4604977a106 0x25fe5be88c092f3)) (q (w 0x23024c1cd611181 0x4304460499199da 0x26767f688c09333 0x1524d0cf911181) (w 0x37c4604055864e 0xa8615088c081bf 0x23020abc1571181 0xbe446043018602))) (q (q (w 0x46608c88c085f3 0x23024d2c3272245 0x1664460458b8b16 0x14e629c88c08b33) (w 0x23024d4c9e11181 0x2dc460407d80fa 0x26b66ae88c0816f 0x23020d5c1ab1181)) (q (w 0xc9c07e49bba06a 0xc9e56188c081fb 0x23024decd731181 0x22dc46041c18382) (w 0xf1e1e388c0916f 0x23023a0c7411181 0x334446047398e72 0x13e02788c0937f)))))) (q (q (q (q (q (w 0x23024e1cec91181 0x1f2c46040f381e6 0x5560aa88c08f97 0x23022e2c5c51181) (w 0x1e2446043d987b2 0x147628e88c08f13 0x2302119c2331181 0x10ec46047c38f86)) (q (w 0x17ce2f988c08877 0x2302304c6091181 0x1b9446046c78d8e 0x5b60b688c08dcb) (w 0x230211fc23f1181 0xb3c460453d8a7a 0x271662c88c0859f 0x23024e5ca791181))) (q (q (w 0x1448440f981f2 0x42dc49b48c1921a 0x145c21749cd9232 0x6cc35749cf8312) (w 0xd861b086a30e2e 0xd545b6827d04c9 0x32448a49d582ce 0xc7434b49159182)) (q (w 0x2d2c4ac46978d7a 0x2e46c149db8b7a 0xc6c24483510ac2 0x270457249dd92de) (w 0xb2c16a80a893bf 0x6124f0c5bd0422 0x13c40f445158a2a 0x278e3fa8c5483d3)))) (q (q (q (w 0xb7a4f2c6c10bb1 0xa541d683db0812 0x2fa40598e38852b 0xfe42bf84ab1f0e) (w 0xddc15740b389e2 0xdde1218a2c855f 0x6c2078c0f11619 0x1ebc3d9894b0ec2)) (q (w 0x395424c8fb28363 0x7ac3c387c90362 0x6c629785250ace 0x366439b8c5f1c0d) (w 0x14d41da8fb30f0a 0x21dc72a849905c6 0x159c0f581b106ea 0x3160628e068363))) (q (q (w 0x23021bac1030911 0x34fa1d6cb3d0d32 0x1bd21edc90d130e 0x21ca1fcc6bb0b12) (w 0x324480452f8c4a 0x11fc16287708e6f 0x1e1625584f11e56 0x171a29bc5370895)) (q (w 0x24b444345c78afe 0x3af432482f88f0f 0x69a17cc9530636 0x1e943ff43198632) (w 0x1e961be8cdc8c93 0x25fa3ffc0eb1291 0x2f0c5bc4873845e 0xfcc13688d490ef))))) (q (q (q (q (w 0x12b6256844a87e7 0x112176c2ed073d 0x3a419c40438086 0x8f41219098808b) (w 0x1b4487b864092a7 0x27a685a893693cf 0x27ae0a6823d222d 0x12224f6c07d06ad)) (q (w 0x159c67849ef96ae 0x20bc799819293e3 0x34d43f48a811e7e 0x159c31c8a1f09aa) (w 0x1c346e04193933e 0x27ce11a833a89ab 0xcca2a8c55119e5 0x2bec0ee43338a7a))) (q (q (w 0xe661d9839883bb 0x69a4fac2350b01 0x10f20d3c07101ea 0x121e27b8b53090e) (w 0x139c2df861f1f55 0x1124243461f8d1a 0x18545a14449800a 0x12e625c83e2890f)) (q (w 0x20446748d8904dd 0x179a4fdc0050dfe 0x24622f3c4b70192 0x72c87a869d12ce) (w 0x259e103833f07e6 0xbdc456869d12a5 0x1f741a3823d05be 0x5344a8875d075e)))) (q (q (q (w 0x15f44b34347852e 0x1c742a28ef50aba 0x18c435c834692a7 0x365c36c85cd09b2) (w 0xb7a1a3c5450e3a 0x100c2048bed13d6 0x72c19f83f3068e 0x26942764347840e)) (q (w 0x11dc1a38f8707e7 0x254c2df847d08f6 0x151477a8213223e 0x264a1a3c0c30e3a) (w 0x24dc48c88870b6e 0x34443447b8d3a 0x43d423d80d11072 0x12ac36c84031bae))) (q (q (w 0x84c1a384c70d1a 0x447c1fa859f1dea 0x1a740bf871d0a8a 0x131c23b83f282ff) (w 0x12ac27888c90b7e 0x34431857d1f0e 0x447c0bf90f510d6 0xda20bfc71d0a8a)) (q (w 0xdaa109c17f04be 0x1a740bf82131bfe 0x84e27b8d3e82ff 0x1a3435b877100a9) (w 0x18947338d1f0d16 0x5fc47b90bf028a 0x29cc6e6836880ab 0x5fc85f80550e3a)))))))) (q (q (q (q (q (q (q (w 0x1a142f6802280ab 0x269471e862b0d12 0xe8417f844b01fa 0x14bc2ab80b517d2) (w 0xdac7c384ab09e2 0x2c0bf871d217e 0x1a7402a879f00aa 0x15687a87de8047)) (q (w 0x36648680d9126d 0x18bc36c86b70895 0x7344438fb50742 0x42fc450879901b2) (w 0x84c02a817f0e3a 0x84040844a81b3 0x1541b5871d09ee 0x15454780d902fe))) (q (q (w 0xd8448c40218d3a 0x23d401080c90bce 0x85c729402180aa 0x1560bf8021217e) (w 0x2c34e8c0b06d1 0x38c04240818042 0xad4256830917d2 0x17240788e3d0952)) (q (w 0xe845f6808109fe 0x85c85f8055071e 0x1c740bf80230042 0x8468490c88043) (w 0x161426d40238e3a 0xf3c20b8f17030e 0x34246cb88cb0046 0x1c742a2888d0d6e)))) (q (q (q (w 0x275c010820712ca 0x15140108d090e3a 0x3426c89e88047 0x846848a1b11ee) (w 0x22011c8f50046 0x13c4789858b08f2 0x1a340118f2b1f0e 0x1c7447a8545111a)) (q (w 0x1df2010c0211a12 0x82011c31f1a12 0xa5a02acb4f2032 0x5e2228017011a) (w 0x8602a82490041 0x1560bb90f510d5 0x1b62040cfb90f5d 0x21635a903f1282))) (q (q (w 0x281c32c8653207d 0x1cf40a540d99d3a 0x25bc1a840e38ae2 0x340bb40f18636) (w 0x42ca0a2c4cf0a22 0x2ca20a5c13d04b6 0x1a64435417f8032 0x7364af88ac830f)) (q (w 0x2222109c69f1181 0x2472124c28d0f1a 0x244212fc9110192 0xad64698897128a) (w 0xd1e42180c91089 0x1e421b0ce0b1159 0x22b206ac0d500a2 0x25c46a436b845e))))) (q (q (q (q (w 0x4c4163438f8042 0xfce41084890012 0xba41c585150181 0x18b445a883d0012) (w 0x100e4e884f507da 0x59401cc0391aed 0x105e27a89d1025a 0x22b223cc70b1a25)) (q (w 0x1a64491447b8516 0x12a6684908688fb 0x19d2256c69b1245 0x13ec25644db8d1e) (w 0x144611c833c895b 0x1a64486451581de 0x155e3ad88ac8a5f 0x27ba2b8c2e90679))) (q (q (w 0x118c161458580fa 0x43a161cd090f8e 0x1a4c3be44639a12 0x16de34c88fe8b17) (w 0x23e40058901169e 0x3cc201400b91ee 0x38418f83388b93 0x15c607585708b9b)) (q (w 0x4bc2f3c07d0911 0x8ce1cb82328bdb 0x263a305c12f0c15 0x1cd4499465395c2) (w 0x1a1646d8885113e 0x23d2011c0e10045 0x1a2647b869b082e 0x1a2444c85110011)))) (q (q (q (w 0x1a6448080231a12 0x144620b86648047 0x22ba344c9d109ea 0x3ac174820b10ea) (w 0x147c2cf87270492 0x23d4295887a8d6f 0xc0c131873a8e3b 0xc0439a88a103fe)) (q (w 0xbe483e888711ba 0x15c476c89370e4e 0x167c36188bd045e 0xbe647b800b0046) (w 0xbe448084cb11fd 0x221a17cc8f70046 0x132c486852b10e6 0x13ec37243018052))) (q (q (w 0xbe418086b70492 0x2c014802311ee 0x185c83e828a85f3 0xbe418888bd045e) (w 0xc0601188fe85f3 0x106c20a831d13f9 0x82c2b884dd0607 0x1376344884a8837)) (q (w 0x212c201c4170805 0x212a20bcd091202 0x1d64426452b89ea 0x1a26097865e8ae3) (w 0x85446387590ce1 0x1a7c15a467189f6 0x36ec2d387e912ea 0x2fa15ac6530492)))))) (q (q (q (q (q (w 0x1b1c0df8e170202 0x15744e582b5079e 0x20a479786950962 0x17b409681670066) (w 0x1b9448088c70012 0xc741b740bf8806 0xb7c4e582968203 0x60c34a8101007e)) (q (w 0x3a8c70f84ed0cb6 0x15746fd8e431bf2 0x132c4808005056a 0x7fc20186710dca) (w 0x101c20784fb02aa 0x1c842f98009025a 0x13ec05f8d13081a 0x344c39080050996))) (q (q (w 0x10f40e7403f8ce2 0x176c31a84450b36 0x10343378693065e 0x8cc2c683ed0a2a) (w 0x1c8401f800301de 0x1427d84cb1a26 0x167c47b82f90602 0x343c37e403f8016)) (q (w 0xc33a868f039e 0x2fe1cb83d101de 0x1be4797840d02cd 0x13a434684b30012) (w 0xe5c1e880bf144e 0x2db401982de817f 0x102c20686eb02ce 0x55623c8416825b)))) (q (q (q (w 0x59400d89c308c1 0xb7a0c1c0ef0006 0x11c416e840b0dd6 0x56c13389bf012a) (w 0x1cec031801b00be 0x3bc001839707a2 0x180c1788d26812b 0x12543c188ad0fda)) (q (w 0x193c16b892f0502 0x14c44df86f70c6e 0x1034204884d0472 0x60c04a8169042a) (w 0x164c2c7815501de 0x182c49480bf0aba 0x221c68489010e76 0x11e41cb83d105d2))) (q (q (w 0x103426d86f6812b 0x19541cb83d102d2 0x2fe077873b012a 0x240405f85c91095) (w 0x2fe00184791a12 0x334c096868d0ded 0x30405f8a270012 0xba42c98589030a)) (q (w 0x19541cb83d10716 0x19ba05fc73b012a 0x1bf437d868f081a 0x25432a80bf097a) (w 0x14ac1cb83d10e76 0x2c684890108f2 0x2e01188f7007e 0xfc47b847909b9))))) (q (q (q (q (w 0x313204ac00b0046 0x25448089971ea6 0xfc00586df07ea 0xde2005c8f70046) (w 0x7fc0648369130e 0x385a011c00b099e 0x11a4393830b046a 0xcf40ff89a1063a)) (q (w 0x25ec75680230b3e 0x2c26781ff1246 0x342828d548047 0xc7418587270012) (w 0xf643be8e17082a 0x2c26781ff046a 0xfe28a85f3067a 0x8e01f85150045))) (q (q (w 0x104a01fc68f0ef9 0x2561e88297175a 0x23fc18e870b046a 0x2fe3be833d007e) (w 0xfc04a8705021d 0x8d405f877d063a 0x3447a40bf867a 0x432c47f40c18016)) (q (w 0x2c39b80c107b6 0x14c434240c19202 0x1662096c921110a 0x268434a832b0a02) (w 0x56e00288fa82ab 0x21ec0e9853113e1 0x23fc005815b112a 0x61676b88ac8307)))) (q (q (q (w 0x262c3d0834b0486 0x25141e4891f1062 0x226c002811b0aea 0x2c0c1892311ae) (w 0x30405f812d1206 0x30606086990f5a 0x111c0c482f5115d 0x355428086a92142)) (q (w 0x17cc18e85150012 0x2fc2c587270efa 0x60e060841b0416 0x240c0dfc8c311a5) (w 0x3243bc8983039f 0x2fc00580c10306 0x133c34c89cc8183 0x1d443be41838016))) (q (q (w 0x2c2678d5502c6 0x60a119c0c1042e 0x2fc11985030f5a 0x30410b896b1202) (w 0x23c7ac8d548183 0xf640048297024a 0x11a418f8515046a 0x7fc19e877d063a)) (q (w 0x22c4850408f8182 0x4940b0803307b2 0x215c35485150012 0x23c011871702aa) (w 0x1df418e831f08d2 0x2c26780c103fe 0xce05f833d0b16 0xcc05f88a70045))))))) (q (q (q (q (q (q (w 0x23444be88948047 0x226a047c4cf114a 0xebc04780c1a1c6 0x23e18e830b0822) (w 0x5744d089491206 0xcc05f84cf0a0a 0x22092c00b0046 0x6c0928d550be6)) (q (w 0x1c841814125867a 0x1eb404741558efa 0x5a428289a11206 0x133c0118155024a) (w 0xcc05f833d0016 0x221c29887348047 0x1a64047c8dd1142 0x82c48180c1024b))) (q (q (w 0x2c05f802303fe 0x1a6c4e640238636 0x240438d8b9a817f 0x1df4019803f0046) (w 0x23e04789368047 0x92461a41559246 0xe540114183914a 0x30449340238066)) (q (w 0x1a6449b40c18016 0x11a418e877c8417 0xcc01182170e4a 0x1a642864023867a) (w 0x1dc424e90f88067 0x8ce45b84c90fae 0x8cc05f81cf0015 0x5b4184867b05b2)))) (q (q (q (w 0x133c0a080bb0e76 0x8c1c582e90016 0x85c0b18d551be6 0x5b44e64233847e) (w 0x85c00584cf0d36 0x6fc0b688f2856b 0x13fc40782b5121a 0x37cc10b800b0466)) (q (w 0x3cc6aa8066837f 0xcc10b8f2509fe 0x342448081bf0067 0x6fe0058df30046) (w 0x342448080330015 0x1712019cdf30046 0x16ec2d781c702ba 0x101410b823f0112))) (q (q (w 0x2fa119c0230e76 0x5c22540bf899e 0x16439f867f0b72 0x3c9427f88b700be) (w 0xcc11980bf039e 0x37cc0df87110816 0xe2c1cb82e90016 0x415a00bc2170046)) (q (w 0x3c9427f88cf01e6 0x16605f852e8067 0x24043918033109d 0xce00b80231a12) (w 0x16205fce290e75 0x2c2678141119e 0x10641e78d091202 0x58c11780bf04fe))))) (q (q (q (q (w 0x85c1cb8d5502d2 0x8c00b80331be2 0x27245f08058817f 0xe5c00580bf09fe) (w 0x8c68489010716 0x258c00b80331be2 0x8a00bc217002e 0x261469840338952)) (q (w 0x34244808699121a 0x2fe231802280b3 0x164736814191fe 0x36d202cc0230066) (w 0x237444388a10a62 0x1fa44ba83ac837f 0x210c14685670f06 0x24020e7c87d1222))) (q (q (w 0x8be68482178b6e 0x8ba119c699110d 0xba400581cf1cda 0x11f20e7cd091202) (w 0x24040e789071cda 0x3424480869f1a12 0x73e0118059002e 0x244440286030fc9)) (q (w 0x14736890911a6 0x82a117c8ad0016 0x2404174822f024a 0x496407809b1a12) (w 0x244440281d30305 0x304092802910fa 0x203c33d83af0d3e 0x133c0e7809b042a)))) (q (q (q (w 0x342448082e90016 0x49602c80170046 0x16da0c1c8150015 0x106417f890b1cda) (w 0x7fc0c1873b079e 0x8c6848901072e 0x2fc0aa4183824a 0x8c684890105d2)) (q (w 0xe540c18059002e 0x1640928183025a 0x8c684890105d2 0x1b7c0604059802e) (w 0x1c2c23e40c1802e 0x5c02c80c1124e 0x3060118d091202 0x2c38580bf037d))) (q (q (w 0x164684890105d2 0x2342092c0c10046 0x3dac06788fb0fca 0x19c481809b0cc6) (w 0x22b46aa816910ee 0x103425b80290a02 0x1c9c002800b099e 0x49402c80170cc6)) (q (w 0x225a014c0231a12 0x244443e88d30e6a 0xba4014869f051a 0x4940118d091202) (w 0x1c8404740298182 0x24041748029025a 0x16400b80231a12 0x240434c81250182)))))) (q (q (q (q (q (w 0x19a00bc0231a12 0x8fc6aa816901e6 0x5c011840d0a02 0x1a7c47a402980b2) (w 0xa468480679202 0xa601180bf11fe 0x10346e387411ff1 0x5c192802300b2)) (q (w 0x24116828a811f 0x2204dc11f02ba 0x26c0b08063117a 0xa4192808f0d52) (w 0x103420580bf11fe 0x5e00b802300b2 0x215a014c03311e9 0x1224280840d0242))) (q (q (w 0xa47eb87cb1cda 0x50400b8023072e 0x2e005881513a6 0x2a00bc05d1159) (w 0x11b46c840238d46 0x3b9c45640298e16 0x2cf43fb85ea8067 0x2a02cc6390c06)) (q (w 0x48c6a2405d8d42 0x22b2047c4fb000a 0x432c480409b9db2 0x39aa011c02311ea) (w 0x17401140bf930e 0x17630c88ac8047 0x22b2060c02311fd 0x1a7406040f3850e)))) (q (q (q (w 0x46c53040c18016 0xd4412785bc8237 0x17c050411f8636 0x48416a800900e2) (w 0x47c5bb83510256 0x18ec05b85bd140e 0x25cc41b80eb0efa 0x1b7c18d833f0c42)) (q (w 0x4c444780088247 0xc6c4d58125826e 0x7cc0918a452076 0xfd40e581eb03be) (w 0x373c85482448247 0xc6c34d886b0e12 0x1b8c6c0412d87d2 0x61a0a0c31b0862))) (q (q (w 0x218c096886108de 0x219479c89010276 0x4b61f484890246 0x2a2c1f3826506a9) (w 0xaa460b41558636 0x281c1d180750b02 0x146c37e41838636 0x197422587cd034a)) (q (w 0xc3424e84a3212a 0xdc03a8bdd0146 0x29dc2254187807a 0x2a20dfc4d5094a) (w 0x6fc18b86f31e6a 0x2a8414b810102f2 0xf412d85bd030e 0x5540c18359006e))))) (q (q (q (q (w 0x55642983f50636 0x214c410882d140d 0x5e6096885503a2 0xe8c03a86610631) (w 0x15e47b141838526 0x1274251844b0d76 0x61e05080a305a2 0x1df46c585ad13c1)) (q (w 0xc6c3848d1906a2 0x129418b41bf940e 0x61e05080a3030e 0x12742c186590915) (w 0x38d42de844b00ca 0x21842a380e70346 0x2ec0df886b0d36 0x1dc03880090172))) (q (q (w 0x6c2ef4077830e 0x60c432807700d2 0x2a84046844a80ef 0x15fc7b180e78d76) (w 0x3d8a0c3cb4900f6 0x2e474380e70f9a 0x1dc04c81870012 0x5540bc89550306)) (q (w 0x48c43283f50396 0x76c41981d110a6 0x40203bc12d10aa 0xfc14b80090172) (w 0x47c12781830ac2 0x25544b780f10912 0x8a428740e790a6 0x16c1a88a07060a)))) (q (q (q (w 0x20cc03b80e704aa 0x4b442a81d103b6 0x2203bc1cb0636 0x3bc37640e7927e) (w 0x48407080b681e3 0xfd407880090203 0x2162078c0770a72 0x9945b684ff0a06)) (q (w 0x4b6310865f128e 0x39e095812101cd 0x744096c89b025a 0x1dc31081230396) (w 0x1884096415581e2 0x5e62b88008825b 0x28a43ac87c31085 0x5e434d89c702d2))) (q (q (w 0x5e6090812b1a32 0x76c0bc81591339 0x48c0788155025a 0x36020acc0770396) (w 0x281c5bb835106da 0x3ac038818300be 0x56444088470012 0x188418d812b0242)) (q (w 0x3c40aa812d03b6 0x4b60e5812300ee 0x274444085030f0d 0xdc5b6816101d6) (w 0x4b432f894704ca 0x48c03b80f102aa 0xfa424440778396 0x78c0eb887101e3))))))))) (q (q (q (q (q (q (q (q (w 0xf9c244412380ee 0x1a6c44b412d84ca 0xc6c096835482ab 0x5664fe8580825b) (w 0x112c24e8087014e 0x1d41d1853b0a96 0x10bc384883e810f 0x225c28b818907ee)) (q (w 0x1d404380f9034a 0x281c1f083e70746 0x1224003831b1cfe 0xc6c73f81af025a) (w 0x48c03b81d70396 0x137c0728008810f 0xd54325896f04aa 0xc6c09180870912))) (q (q (w 0x21c078889a810f 0x21e03b81d703e2 0x29e6b8831b111d 0x210a078c8811136) (w 0x21a07cc84d0d36 0x19424540a7814e 0x127404686590b82 0x38d422585bd0b06)) (q (w 0x2e405d8e870346 0x1965a48009058e 0x56405040b99042 0x281c1f083a300ea) (w 0x19405c803b006a 0x3f942a3815080cb 0x2641c0406580ca 0x1aec25086fd0b76)))) (q (q (q (w 0x65c2de8391139e 0x15fc0d383f70342 0x176a05cc07101ea 0x29ac0518cab0036) (w 0x281c2bf808d0cb2 0x26418b8d06811b 0x2a840cf86fd13ba 0x135431a808d0b7a)) (q (w 0x2e429d90951e6e 0x60c03d8739140e 0x4f400480f500e2 0x6bc032857f026a) (w 0x78c04380f1014e 0x1dc0a181f103ae 0x502032c3f50396 0x21fc1fa887d2152))) (q (q (w 0x1ec237823280f7 0x4dc09888890012 0x21c41f48f390276 0x78c04380f100ca) (w 0x19603b81f103ae 0x1de0f181d110a9 0xae03b802b10a5 0x291444d81d710c9)) (q (w 0x7ac0ef887080f7 0x40ec87d8864810f 0x1963418064811b 0x140c3c381d110b1) (w 0x17c41b409989fe 0x28e438800903ce 0x76c004805f1069 0x5a409080a303a2))))) (q (q (q (q (w 0x28e0e581631aaa 0x22648318b6d06a9 0xc6c04c80a313a2 0xc6c0c840998396) (w 0x1342051c099024e 0x27444e9869b06d2 0x804051816108ea 0x26409381cb0122)) (q (w 0x24444c80b68123 0x2461fa8099024e 0x1941fa80eb07e1 0x19bc00440998122) (w 0x4ac090815d0636 0x58204cc1cb0132 0x3ac0e5809901ce 0x3a6c15b40918122))) (q (q (w 0x211c0f388808133 0x6c32f8977002a 0x72c077816100be 0x2da02fc0e70122) (w 0x1944a440a381d6 0x12b42e740a781ce 0x38448380091a92 0x79c42380a713a2)) (q (w 0xfd444d80a31102 0x28e02f80e70122 0x21fa053c69b138d 0x29c44384fb102a) (w 0x21c00a80091a92 0x17c07580e1138e 0x39c051894903d6 0x1ffc440401580ca)))) (q (q (q (w 0x39c00a81d103be 0x2200ac0650122 0x5f47a8405f8cea 0x75c03d814510c6) (w 0x552048c0150352 0x24434c88a31306 0x28e0a288628123 0x352a053c82d2055)) (q (w 0x139400481370322 0xc6c26f83a300ea 0x184c0db819e8173 0x10ec02f40bb80e2) (w 0x40ac24481370262 0x1a6c0c5831b0172 0x35c404180d28173 0x1ca44cc85b50012))) (q (q (w 0x4254284857b0b86 0x127425184a50896 0x1a940e580f90172 0x5405181ed0122) (w 0x9da041c3f500ca 0x7c3bf80a116b2 0xb2c3538009103a 0x3c1c3a1823d05aa)) (q (w 0x4dc08f8351115a 0x1df45c583e5043e 0x1f8c58983390b2a 0xc6c0518083089e) (w 0x7e04880150396 0x4ec041c0a70911 0x7e048801f0173 0x24641981f1108d)))))) (q (q (q (q (q (w 0x34e0f681f310c9 0x5400f80b900f5 0x28c0f882ec8173 0x7e00f80150172) (w 0x242c089fd17b9 0x3d407285bd00ea 0xd5432f902b07be 0x72c18d84891292)) (q (w 0x34c048807b00ca 0x35b41a840b9802a 0x1c481585bd0036 0x3d431d877d0672) (w 0x34c04880b91ae2 0x540e5831b00f6 0x128c84a843e8037 0x1c46838435093a))) (q (q (w 0xb2c004808901ea 0xf941a88131026e 0x3d405d40718636 0x1c603885bd1ae2) (w 0x218a03dc1d71129 0x1df44aa813d17a6 0x62c03d885510de 0x1c42de831b0206)) (q (w 0x540e580650036 0x22840eb886a8113 0x6c038807a8173 0x121c434407b8396) (w 0x25543be8371057e 0x14433818b0636 0x5c205dc8ad0782 0x129443491250c72)))) (q (q (q (w 0x22b4433886f091a 0x38416680a881c3 0x208404488630aea 0x2ec09e803b006a) (w 0x21bc1e080b9000a 0x6c038807b10aa 0x72c0328015003e 0x72c03880b904e2)) (q (w 0xee00d801f002a 0x4dc098895500bd 0xc6c41981db10aa 0x17e01d818b002a) (w 0xec02f8125035d 0x20c0d7403b8636 0x29c42a405f8076 0x17c419848903b6))) (q (q (w 0x9d202fc03b002a 0x180c17786e10eea 0x22b410f848710d2 0x8f42de82550b02) (w 0xd5432f83af12aa 0x14244894910ce 0x19418d886b10de 0x6c00f818b002a)) (q (w 0x40ac44a40718076 0x9545ea80a100ea 0xfd40048037007a 0x160407280f50396) (w 0xd5432f84870b7a 0x19418d84891292 0x75c02f803b0036 0x20c450401b80e2))))) (q (q (q (q (w 0xec03881d70036 0x78c435401b803e 0x78c43d401f910e 0x2f9431d403b8036) (w 0xc6c01d80a309a6 0x6c015902b011a 0xe1415f403b802a 0x21bc429886710d2)) (q (w 0xafc1b889f480bf 0x78c4458883110a 0x22b438f890100be 0x2f9412a8b4121ea) (w 0xec00f894906aa 0x23403283af2056 0xac09b831b1766 0x4dc24480150036))) (q (q (w 0xee00a801b0056 0x24b400487e10ce9 0xac18d84890262 0x6c0f1803b002a) (w 0x21fc006892c80bf 0x1ee32089f480e3 0x18fa041c4d31259 0x20c49680710fc2)) (q (w 0xfd418d81e300be 0x5400d808d0056 0x1ec480405f8076 0x197c244902b0d32) (w 0xac02f80a30276 0x2daa02fc0150036 0x4ec4da84f71dae 0x9c41324071800a)))) (q (q (q (w 0x1418d83550cbe 0x15440f806680f7 0x43d431f814080ab 0x20e002831b0fc2) (w 0x6ec03980190389 0x40ac4ae81bd0372 0x20c0bb81410dc6 0x4c4004843100aa)) (q (w 0x79c419807100f6 0x72c1fa831b10a6 0x1401d808d0056 0x5400d805f003e) (w 0x2ac252888480ab 0xaac15f80730032 0x1b8c1d7902b12ba 0xc6c218814106e2))) (q (q (w 0x1c6456888307ea 0xc6c1aa865f04c9 0x1c6002807080e7 0x411203dd0f50579) (w 0x9c4002807300e2 0x3b5c039407180f6 0x222c038813b09ee 0x1402a81e30566)) (q (w 0x23401d805f003e 0x1940e5801b0056 0x3e1c47c4015802a 0x6e2558df90012) (w 0x1bf44ec86371cc9 0x202c2d2855d0ac6 0x20642478491135e 0x7e35380ff1036))))))) (q (q (q (q (q (q (w 0x10ea01dcc070db5 0x1c241b240558fc2 0x1962c88dfc80bf 0x242038c3d51229) (w 0x147b9407381a6 0x22600283128107 0x1ea048c4450ead 0x14673407b9bfe)) (q (w 0x28e10782fc8143 0x53a053c31b20b1 0x75c6d840a98c06 0x2e638189908157) (w 0x3a05dc37f0541 0x141cd400f8422 0x386302819881a7 0x279a073c1f713b5))) (q (q (w 0xa4414a40f18da6 0x3e630d88ac81eb 0x22b208fc3051159 0x8a44564121860e) (w 0x49617b88ac8247 0x22b2095c3111159 0x1834456412d8c2e 0x50630888ac826f)) (q (w 0x22b20a2c2fb1159 0x16c456406380c6 0x53e11688ac80b7 0x22b20a8c27d1159) (w 0x9444564155849e 0x57612988ac82b3 0x22b20b0c2591159 0x8ac456416384ae)))) (q (q (q (w 0x5de11888ac82e3 0x22b20bcc2551159 0xa0445641838506 0x62614288ac830f) (w 0x9920c8c26b04cd 0x9ac11d419784d6 0x1a613580688333 0x30aa0c9c7370325)) (q (w 0xdac2ec419f8a46 0x1ab20d1c12d0343 0x5e400440f981f2 0xfac32a80d2834b) (w 0x4840a2829681a7 0x3dc44e08e00834f 0x220d4c3b905de 0x18c00b81511cc6))) (q (q (w 0x6de584885e82a3 0x12ac6bb847f013d 0xd5c37786ae813f 0x4bc69b84eb1f1a) (w 0x65a0dcc47f000a 0x1741f386ef1d46 0x1abc58c835506a6 0x1bd20ddc005025e)) (q (w 0x164c09480a10c86 0x6fe02e87d8837b 0x90c1dc8eb51821 0x2ec34a8598838b) (w 0x4bc04f40bb86e2 0x12bc6998008813f 0x12ac1cc41cf8d2a 0x75e212862c83a3))))) (q (q (q (q (w 0x2bca0edcd431aed 0x5de09b85cb02ee 0x1574275842900b1 0x1662558e030272) (w 0x5d42ae823d1985 0x18e43fa8975167a 0x1f2c0e785d082eb 0x220e7c6b113a2)) (q (w 0x33820efd0ab1b3a 0x4ec2448175075e 0x79e35885ff002a 0x220f6c2ef19c9) (w 0x3de6ef8a7101ee 0x5fa0edc4ab03b5 0xd401c417f803a 0xd4c1698196806b))) (q (q (w 0xe619181350f56 0xa5a09ac93f039d 0x281c190835702aa 0xdac2ef41cf8fce) (w 0x7fe02e8a0a83ef 0x8061a882ab0305 0x82e02882230eed 0x8561778fb31411)) (q (w 0x1ec413d814901c5 0x1e544ff877b0eca 0x8541108fdd0f26 0xbbc301820b0e7a) (w 0x52623b828881c7 0xe5c39d8155014d 0x190422b8484814f 0x1ad431590e90daa)))) (q (q (q (w 0x85609183d08417 0xdc14b812308f5 0x142c343422182b2 0x85419e42298c9a) (w 0xd40c342158826 0x1b644ad8159097e 0x3ec347831d0012 0x342428e833d066a)) (q (w 0x1a2c702422b8256 0x5040ae9040845b 0x8c668486d6845f 0x25b2012c07f0049) (w 0x25c468407f8afa 0x25c46942338042 0x1fba04bc8e50042 0x3c4788423ba17e))) (q (q (w 0x662078c12d06d6 0xdac2ee4027804e 0x214472d4199825a 0x189c0cc42458afe) (w 0x2a542fe424f8ee2 0x5b2128c6470c8a 0x108c60342198432 0x91211bc633046e)) (q (w 0x13c40b586fb0902 0x14da129c57f0956 0x9563f084c70fae 0xaea110c2210305) (w 0x1d60b88075023e 0x47e31881710bad 0x5e00b80630011 0x1602031c15102cd)))))) (q (q (q (q (q (w 0x3bc0d241518246 0x40608080b7128e 0x251a0a7c14f0671 0x5420d2c179027a) (w 0x4bc0804151874a 0x1f544d984428203 0xa7c229829a84af 0xedc37e86370cd6)) (q (w 0x9662ae83af0762 0x1a3470f8d0f09cd 0x1f3212dc6f90df6 0x1ad438184670aaa) (w 0x99e247856c84cb 0x1d2135c2f32179 0x55432040758c62 0x281c5ab83510862))) (q (q (w 0x54618d81510fce 0x9c61a782ab030d 0x1e6c40890e90895 0x63a13acd090e0a) (w 0x1ac696418f83ca 0x15fc6de868b04a2 0x112a128c5ef0e1a 0x1e8c380820b07f2)) (q (w 0x15fc381823a8417 0xf9c5248f628477 0x1bc1a642778522 0x9dc1ab83530dfa) (w 0x10a44f1406f8d1e 0x9ee081827789da 0x19b213ec2d5032d 0x18dc3fd8e471f52)))) (q (q (q (w 0x72c1d790a484ff 0x1bf2140cc2f1f46 0x12641d782e704fe 0xa5a13fc2ef07fa) (w 0x19241c442838d2e 0x19b422882a70c46 0xd6c37e8637134e 0x181c61783fd075e)) (q (w 0x311c3a9428585de 0x7a133cc6904ce 0xff41d7835b077a 0x7e353881d0f72) (w 0x2b1a143c3a313e5 0x26ec19342898cfa 0xa4e18e86be8517 0x3b0a145c2e90515))) (q (q (w 0xff441d801f031a 0x7e353881d0f72 0x6361ae86430475 0x9f2055c2ef0155) (w 0x193c320403d807a 0x1442105c3870416 0x13d445a89d10da2 0x9cc352872f0d3a)) (q (w 0x112c1d9810e8477 0x1a7431688b508ba 0x9cc27a84a10956 0x4e470a423b8476) (w 0x117c32c844a84fb 0xe9c07380131ba6 0x154c35a804f089e 0x16a412c80fe81cf))))) (q (q (q (q (w 0x2064405881b135e 0x123c1e542598d4e 0x21ec03c87bf04b2 0xedc37e863701ce) (w 0x1fd436184cf075e 0x3b3c42081f11026 0x9cc40d89af0d6a 0x202c47e8d03112a)) (q (w 0x20743dc87a11032 0x2b8c80940798d4e 0x187433586370dfa 0x1a9407f851f017a) (w 0x1a9c40c880b0d6a 0x179205ec89511fa 0x13bc21480bd0cce 0x3e2c1b883450206))) (q (q (w 0x340c0f880791506 0x12ac47e88fb10be 0x1cbc468869d04e6 0x20743d087b90d4a) (w 0x8ec35388130fea 0x340c42f40bd9aca 0x234436f80bd1996 0x8ec353881d0f42)) (q (w 0x2f647188f91aca 0x1e42408e4f1965 0x23ec1398ce9149e 0x1e844688d031996) (w 0x1b7c6b286a7103a 0x2f442f869d021e 0x1e647188f90476 0x2f6647819f04ad)))) (q (q (q (w 0x27a073c69d02a1 0x146442f409f89ea 0x446a0a8c07904e6 0x1fc434987c502e2) (w 0xebc85580ed0396 0xd40e7816502ce 0x40400380031b3a 0xd9c27a812f013e)) (q (w 0xc3c42f8d6504e6 0x1e2001c07902a2 0x1f8431d403581ce 0x1a7418d81a51b16) (w 0x1a9401a872f04e6 0x2f4480409f80f2 0x16a479f848f1996 0x39c08581f10aba))) (q (q (w 0x20743dc86df013e 0x1e4353881b135e 0xe7a001c0031aca 0xe001807901ce) (w 0xe001803510d9 0x1fac3d18af70ff9 0x6740bf8168806b 0x11742ac86650012)) (q (w 0x27442508df90aae 0x12ac27a862d116a 0x9cc01a810e80f3 0x104277409f8006) (w 0x4b40c440419f1a 0xc6c0a740bd86d6 0x3c2c08740e796ae 0x13c4122816b0902)))))))) (q (q (q (q (q (q (q (w 0x40613984ab0006 0xd4a085c41f0011 0x9d4087406f80de 0x36a2080c1010d3a) (w 0x13d425e8de515f6 0x1c14012414f8956 0x5460248186804b 0x9cc080814f10bd)) (q (w 0xb844684165821e 0x594353881d0f42 0x1474091829682cb 0x220b5c0e902f6) (w 0x19040b5817b82ee 0x12ac0b280d30ed6 0x238c139869d0202 0x9408740d3821e))) (q (q (w 0x9606982730202 0x251c00480fb01cd 0x34e0b181a50f56 0x13c4428865104a9) (w 0x5847af40e78956 0x1aec6d3831f0012 0x172c03585d90ee2 0x942ff817706d6)) (q (w 0x40434e80d301ce 0x61a012c2730956 0x1bd402d864d0082 0x86c07d868f0012) (w 0x26a410a860f066a 0x32f41cb81230bf2 0x12ac04f812b0e1e 0x1a74012803500f2)))) (q (q (q (w 0xe5c209404184e6 0x4ac3878cbd07ba 0x1a740128041013e 0x18240ae82828083) (w 0x10434e8f690b96 0x10613980250956 0x1af40d3812d0451 0x12ac122864d0dea)) (q (w 0x942035c70d09e2 0x94020806b0282 0x40c672402584e6 0x2b5c04384e911f6) (w 0x36fc27a814f13ee 0x23f417788d10956 0x202c13f4041806a 0x207440c887b0f72))) (q (q (w 0x217c353898303e2 0xd460088fd0082 0x234448088e30d6a 0xd634e802504e6) (w 0x14d424c801f051d 0x3e2c054828506b6 0x1ee43b387f51016 0xbbc40e88131032)) (q (w 0x23f447d86a70f2e 0x1e3c34180151802 0x2404471885f0d6a 0x1b7c01a833f0a32) (w 0x7e34e802504e6 0x1a6400f83c51201 0x2cc087401f91f2 0x322200fc273003e))))) (q (q (q (q (w 0x53406180258ee2 0x153c08683b9129e 0x7c2c785890896 0x27443eb403584e6) (w 0xa020c4ab09ea 0x7c2bf827301a6 0x1ae0488b988007 0x21c43c81d31125)) (q (w 0x1a74020885e80f3 0x163c2c4844b04e6 0x1ac6004087803e 0x1b7c0ec8cca80d7) (w 0x43c01a88d08123 0x24434e88e30006 0x7c36f8ccb010e 0xc161810e8007))) (q (q (w 0x1a742c785890896 0x1624225824f003e 0x7c139869d0b1e 0x1fac24788fc8007) (w 0x149408289010f92 0x21ec76189b70a6a 0x147c01287a70186 0x1d9c4d785a50b52)) (q (w 0x1574353881d1036 0x1b7c665844b089a 0x24434e80030ee2 0x163c1398589010e) (w 0x9cc001806b003e 0x7c2c785890896 0xe00f857f11f2 0x215200fd0391221)))) (q (q (q (w 0x35e470240258276 0xd62ff89010c4a 0x36ba012c12f0049 0x1874566406b929a) (w 0x23fc0df8816810f 0x269407e81da8123 0xdf404083e2813f 0x2a609b85d68103)) (q (w 0x23fa059d02b150d 0x9c2ea40d382b6 0x18944b0868b1c0a 0x1a540dc40278c2a) (w 0x39e27d812f0376 0x27a07ecd7d1201 0x12ac2798cc91b52 0x18543ec409f800a))) (q (q (w 0x9e38980268203 0x282082c4491a59 0x15fc2df850b0c3e 0x1b82091c70900be) (w 0xea403a41418776 0x53e4158b3c80eb 0x1e00280070071 0xe627b80050245)) (q (w 0xafc34883c11121 0x554059412385de 0x5865288357023e 0xe42df84730209) (w 0xe627b87090afe 0x1e12082cdff1615 0x112a0b1cf8716ae 0x1c6422a80b500fe)))))) (q (q (q (q (q (w 0xa5c1e9820480ff 0x1b7434786b90c62 0x99a05ac7170db2 0x20c44178767135e) (w 0x2ee40cb8b9282cb 0x3fac37d813d0d1e 0xf5c385800500de 0x1a3c59986f680df)) (q (w 0x1aba09ec35306ae 0x1bc2c7813d09c6 0x1be385800507ae 0x5ae255876b02f5) (w 0x5de2bb857d03d1 0xd620bdc56f19e1 0x120c3b98695007a 0x15140bb807e807b))) (q (q (w 0x17c40ee407f89e2 0x71a0bfc4ab08fe 0x5d4404419d807a 0xa6a0bac6390ce6) (w 0x1c5c1b0419f86f6 0x23fc27988f4834f 0x6ee81581608373 0x6720dcc6a30371)) (q (w 0x18c4809419d8276 0x73e0c288fe838f 0x3de07b813902fd 0x7420e9c0650011) (w 0x76e25081d18dfe 0x16443fc874f0f01 0x27c7868afb0f3a 0x22540bf80f70206)))) (q (q (q (w 0x2447b581b90062 0x1447d863910be 0x5fa018c8fd11fe 0xbbc1e188950276) (w 0xc44688d3f11c6 0x23f400288fb0372 0xc640b88ff0122 0x240c25081d1102d)) (q (w 0x6e447f80050062 0x5dc3e040319616 0x5da04fcf870a8a 0x225207bc57d0a86) (w 0xbbc46884d30ae6 0x23e41fd88e3100e 0x23ec47e890310be 0x2440188817000a))) (q (q (w 0x74445c409191fe 0x24458580050942 0x3b6c47f80310372 0x23fa018c8ff0122) (w 0x22048c0310136 0x22540fe8d4916f2 0x23e20dcc3c315c2 0x4bc0ba81b9020a)) (q (w 0x13ec481880711a2 0x1447d8f6b011e 0x23f401188e305de 0x1bfc1bf8900820b) (w 0x1a343d781bd0502 0x332c094897104ee 0x3dac27d81a9112a 0x238c47e800511f6))))) (q (q (q (q (w 0x39c46886df0046 0x39c69788f881cf 0x23fc0188091020a 0x17741758fba8063) (w 0x484314817108f6 0x9a423d40918522 0x40440b40e78306 0x2a2018c03111fe)) (q (w 0x7c481340a98b96 0x4163a583fe8203 0x3e62065c0cb1945 0x159c0404121876a) (w 0x32e2a980ca8103 0x4a6583880110bd 0x1fcc3b381e110bd 0x69c78485fb0b52))) (q (q (w 0x72c01888f710f6 0x23e4585865311fe 0x3a9a097c841043a 0x6dc44a8fad0eba) (w 0x217c00288fb11fa 0x80c452890302e3 0x5d647f803111ee 0x54c01780110859)) (q (w 0x27fc3ae87e9065a 0xdf40a790671f5a 0x159c080810901a2 0x217c00288fb11fa) (w 0x5d4481802f91c6 0x23dc09781cb10f6 0x42647c88ff0062 0x210481985ff0655)))) (q (q (q (w 0x225447a863903fa 0x238c15288fb11fa 0x23e443d80230ace 0x23dc06488ff000a) (w 0x2c2c48180310212 0x23443ae81168213 0x45e42f81e50252 0x384c4208ec502e1)) (q (w 0x159c38b8fad0fd2 0x23ec47e811710be 0x217c0f2802f000a 0x23fc01888f710f6) (w 0xbe58588f91206 0x206018808111ed 0x18c49c83af1789 0x2fd409391011006))) (q (q (w 0x225404088d10656 0x261c47a8567054a 0x32447d88fd1206 0x8c47181eb06fa) (w 0x1401888f710f6 0xbc47c8b0b11fe 0x21c4c0402f8212 0x1ab457d86370bfe)) (q (w 0x127c77e85070aba 0x1ad437f8d311fd6 0xfa43af808480c7 0xebc1ce8de28103) (w 0x794068811512a2 0x4fc15c8d7e810f 0x3b1419189811692 0x2bec09e876d05a2))))))) (q (q (q (w 0x123432980891776 0x18c1eb849f1dfa 0x2252031c6ff000a 0x2262ae856918ea) (w 0x2240808081036d 0x21c468806311c6 0x217c43d88f503ca 0xbc37f800511fa)) (q (w 0x23fc01888f70192 0x20673688f480c7 0x32401780bf00c5 0x23e447f803111ee) (w 0x18e2808184805f 0x23da017c02f1615 0x88c06a40878062 0x2fe5af814c8113))) (w 0x2a4c4d881130241 0x218401188e48193 0x1ab 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,25389360799403214108672004),(1,17114521721),(2,2040039),(3,1121514516997365801),(5,12953264180),(6,139102516093015),(7,77380661308244735986737297),(9,1148538315798208669),(10,100609676443681),(11,84122438541352),(13,76472749417889753648480352),(15,9371900838335818244189),(16,139103321989175),(17,16711688345),(18,968374535332282392),(19,76473745654662470675374121),(20,9408960995957830828192),(21,711654513232584737),(22,89464680084040120937947153),(23,1080987066341195829),(24,14429388853),(25,140204444229672),(26,8892321538811125268585),(28,1148554809278431447),(29,9335115471768526487716),(30,4665503919204100297630403827720233),(31,138001326964788),(32,968391031631585332),(33,896320791733747847),(34,959364588171845684),(35,314473343821889584590173216793),(39,9335020892328060756020),(42,671110017394835484),(43,7139687984254185742843306739548164),(44,338957130970386377639716747539128030519337),(45,79723788034088),(46,16712015912),(47,1148554810285105371),(48,38386604799000266578067481),(49,136903493099560),(50,972895730904850567),(51,2064596),(52,684622468900487209),(53,240180014953576495066407682068),(54,76775645027646455489609894),(55,77078208559963438266638377),(56,1139537163924963430),(57,1008889889078911009),(58,1139505824017817640),(59,711652308370595869),(60,864778000343506977),(61,1139547610023165980),(62,106115691372596),(63,1139543211977138389),(64,140754199715924),(65,1121518367436087502),(66,42540468506036443022952400717771669557),(67,8053768245),(68,2213848002167532888069),(69,14093884491596093415511),(70,1008892088639037473),(71,136903627317395),(72,76775681921134052213366824),(74,77380661420819881385214124),(75,1139534415010627648),(76,1008893187613794337),(77,136903627317288),(78,1148554809748234455),(79,9335174021313736646805),(80,77380661420850671200747726),(81,1153027619761135761),(83,869298644212678696),(84,129757875568680),(85,96718234826095207435722777),(87,28412155085388391460806675),(88,4685765761687045275670),(89,824254400864444566),(90,9335174018563480977591),(91,864791743836618804),(92,1148557008301187124),(93,38718146905118767168106451865201778740),(94,8892123368331013423144),(95,38386973832945537395114004),(96,1581209),(98,3468379716619109343251),(99,1842001386330562566),(100,11601750960417628497419087494991463771153142792196),(101,9408979020803042893981),(102,38387564200847577683779625),(103,48362678154870443296931856),(105,983142),(106,1121512861085466648),(107,85772108210197),(108,77380661434356520065622188),(109,314467903397302783790098489373),(110,1012754948353597334298070089753),(111,1062973771168653364),(112,38387859380282902230523945),(113,1416251144851671784596857271950946092357664774),(114,86321663205428),(115,70126183859674299409661992),(116,117107988783156),(117,86321931657268),(119,84122639835188),(120,633901773564531379452405776424),(121,1044926384022028328),(122,5172638442649035714316601402818702),(123,1013432526336352469),(124,140754200436776),(125,117107988668468),(126,16712081532),(127,4464580493531446640672),(128,240188780588150949056281255958),(130,279807093712908628154850344992),(131,58491711198744486430295583891032055828),(133,8117535783460613013638),(135,2064505),(136,4611978784842451255318),(140,1148557009911996468),(141,1860034478551121951),(142,139102515527708),(143,1139538264241578024),(145,450657931555735156025012486185),(146,106114751782952),(149,132504104607784),(150,16175145000),(154,9187451443337139265588),(155,15638257704),(160,15237582624166085402679),(162,132503030849576),(164,9445818463005751959728),(165,7932924208295196221575),(168,792724804888494089),(170,100617059360808),(171,127557644099636),(172,96218475716648),(173,2039910),(174,127005338427432),(175,72540235113777322879426582),(176,76473118235660041717989416),(177,1139534415213011127),(178,948296225826056582657030217753),(181,69823657405504590424719400),(182,9445881489757880590388),(183,15053106167432971141196),(185,1148557009912258713),(187,1013432526470570197),(188,100616522227752),(189,38387564200849228762972191),(190,1013428127953821748),(191,9335025397028340621462),(192,136351656353846),(193,1044931881714614312),(194,16711876648),(195,792724804889280552),(196,8560081975006121230376),(198,9408979012007151460502),(199,12987016787980898770969),(200,1035927981061619753),(201,2576173062949459788438929007673366),(202,4685909891718998056985),(203,1035923583015108649),(204,1085497265722130472),(206,569519521387219274613153587241),(207,307042075775556673538621874222),(208,1044959371517657128),(209,1085491768163991592),(210,968374534258720808),(213,1139508573870653492),(214,864796144030818462),(215,711647910324084761),(216,2576106208142118839890548996939801),(217,136903760986196),(219,86871619854359),(221,76473118204128797012443176),(223,136903627808808),(224,1139534963693428788),(225,139104932995288),(226,279805581928377254618731978783),(227,1148557009106755743),(228,132506655056079),(230,103366374359080),(231,14496497704),(233,7969961827572535935108),(235,968391028141760564),(237,77078356174456672470360277),(239,65289927318509008431759492),(243,338957130970312101237064413761559838752816),(246,279805581116707001826910928918),(247,106115153993840),(251,100615246479400),(252,16711024704),(255,140204713123880),(256,70124671231164953828556840),(261,1148557009375387700),(262,136904298405940),(265,116556622135398),(267,2064632),(268,9445881507352281227316),(272,70124560519167615516966952),(274,69521204589670399349014662),(275,1315111018065862660),(277,5192923329040419722055532677595176),(278,1139548710609158308),(279,1085494518957334568),(280,9445872513899807907892),(281,16980385985),(282,11611185204),(283,138002468020357),(284,11074052148),(287,7969709596305851031604),(288,77380661420845722727334087),(291,1139528367697477686),(292,1135023664799686749),(293,9408961002007292469438),(294,348491517981192893463843736415967293112476),(297,77380661330765482836009150),(301,77380661330763833635692734),(302,61146779985817827149733313980473409580),(303,1144053407936053374),(304,16711950489),(305,1153027619224346784),(306,140204712927389),(309,111225344864159682557124625),(310,963857185367072791),(311,1148557009912316124),(312,57733181580107307199561768),(313,1736825),(314,77078356133924275756736564),(317,8377184876975509421504930320293911),(318,8191322758109539328135),(323,801735851965055028),(324,8560244116687334580276),(325,106113409269812),(326,954848891298914397),(329,1017933926738911284),(332,6382978816356022435886),(333,4575283464424686731308),(337,4685896368825488080928),(341,12819341489),(342,999917878961758355),(343,1842040971433844782),(344,9187446908949172985908),(348,130302598029444),(352,1697926885017133087),(354,1013430327178879126),(356,136905372664001),(359,42540468468896125929040758836617707572),(365,89464680079549716725309476),(369,11806488200064071442464),(370,572010485164548127),(372,106115556941876),(391,140202699579596),(394,123159530381408),(397,12282388532),(398,12550823988),(399,12013690932),(404,8782540869556344792471200375939080),(405,136904768659609),(408,98417364869172),(409,76473450484245343655075892),(410,103366039732276),(411,77380439947316950917095584),(413,846774597487591476),(414,103365100077108),(416,38386973832963681350393873),(419,1139528367697166352),(432,17181909032),(433,138554572144725),(437,11073388584),(441,1000293939306747561356342763552),(442,104465885986839),(443,38387195094810625283792928),(453,106115557187636),(454,126457864577158),(455,1139534415145738326),(457,139100906020916),(458,16712081601),(467,139100905775156),(469,10330469445491778330632),(481,38387564200849226951163935),(483,72846562344937013403631668),(486,2292169806059659504054935750869000),(487,106115691282591),(497,96718751479049958212427805),(503,14362312789),(505,64684541936372975169208372),(509,136904298897601),(512,138552693170260),(539,1153061707037728927),(540,1697926885889548343),(544,76473819225449491799990417),(548,136904298946775),(551,117108525670452),(556,314470925933356879279032705049),(557,572008833883758614),(562,9335137995815453892814),(567,140204444491989),(577,15436669071),(580,104465886789684),(585,16643711061),(587,1004420928699408543),(592,1148544363515281623),(602,9408961006404130816159),(604,2576106205723566224386490624090137),(605,139652339056725),(610,475416127657131489626027114516),(614,77380587629354832205881492),(616,138555109081173),(619,1139547610023633044),(620,1139547610023633084),(624,864776896871931929),(649,9445872504552818409685),(654,959370085729984564),(665,1139547610492436564),(666,10330361346456203501573),(670,76473265994280010949894196),(671,66196547783641049131622548),(672,9408960997608440193181),(676,309519165960660268824102510624),(680,64382863906313925882445969),(687,1540284404982276118),(706,968380035038740532),(714,824246153050751028),(715,106391228194838840603238431),(718,11806353092076122742801),(721,257506036793989633953746829320),(725,37480131907821365780660252),(731,2031741),(734,103915527053364),(739,77380661308242536896782496),(742,90170222338100),(744,8597155632980245651604),(753,1121528813534683332),(755,106115154231348),(772,132506654711860),(775,959372834509135924),(798,117661972275286),(800,139100905914420),(809,131951059804241),(815,100617059221556),(820,2576145827361974932342054689685536),(826,97866468073524),(827,4685864843627156725785),(828,117660629770304),(830,124807187562548),(832,38387564205356125113475113),(833,15503646772),(836,968374536943902772),(857,279807698175895012607363776544),(864,124805576818740),(866,2292184664666115886695800855928864),(868,15502590004),(870,9335025395928627650612),(881,1135012671898640540),(883,968361341596360756),(884,968361341193601156),(888,29319919527919613718749209),(910,116558702321757),(920,38387564200831633624137759),(921,4685909874125201203225),(923,8322211925),(925,106115557081140),(926,222652312633348),(930,31435871731111196889522201),(931,18740379517029239962648584),(932,89464680084040121072164881),(934,15200680120022714261529),(938,139104395731121),(944,3449113),(946,3514649),(947,3547417),(948,7969961829225024659588),(949,8523395679382683246727),(951,161079661477892),(952,119861063303365),(953,8191322758108935544991),(956,1139516820878950452),(958,103366039601204),(959,3547433),(960,1121518367436087494),(964,8560266648430977515572),(965,1139516820879081524),(971,4464621008333759127584),(975,136905372737751),(976,3547447),(978,19647332212729982784610326),(980,4685864843627962032153),(988,3547457),(989,968380035038961716),(990,972895731307413637),(992,9187478466036428349572),(995,1148557007965921332),(996,217709342736460),(999,1153061709319733421),(1000,1753173),(1001,990910129816895621),(1004,136904768676053),(1005,1139542110049198132),(1006,3383607),(1008,117107988676660),(1013,1148557009375371469),(1018,3383655),(1027,4685981958109330333737),(1029,3481969),(1030,111225861386506744732450857),(1034,712789),(1040,104465886666804),(1041,10134659209),(1042,1153027610968834064),(1043,3137905),(1046,100616925061172),(1061,136353669947512),(1063,16644735101),(1067,7969736621752241520786),(1095,97867072053300),(1108,77078208487905295748047000),(1109,1153061707037786271),(1113,314466089934835922396606816260),(1114,990910129816936500),(1117,123159530176599),(1119,572010482681241625),(1122,959367336950997044),(1125,1153060607123234868),(1126,1967628966458616865710637108477956),(1135,138550679609398),(1136,7933045821429597528223),(1173,9298194926832661831741),(1180,104465886683271),(1181,2892073),(1182,126458065264742),(1183,100615582687284),(1185,9335183005420361007156),(1187,100616455241780),(1189,3383639),(1195,959372835784204340),(1196,9408623198495705374772),(1200,1153060609606951132),(1204,38387195238940657437827097),(1210,3383679),(1212,633902378470167533839113682996),(1215,1139500876215558196),(1216,1148557009912430812),(1217,139102516387892),(1219,119307280253012),(1220,119305065365528),(1222,115457101755155196991250463),(1226,257511175503540295367743766536),(1229,1148557009912299708),(1231,34155954870289456265691158),(1233,38387564200849228897583136),(1237,1148518522240098454),(1238,1085495068713132084),(1239,3514721),(1240,29319919527907518755242016),(1243,12987070831177568067609),(1244,1153061709319864508),(1246,117109934825524),(1248,2629943),(1250,8117540287063797243956),(1253,106114818875444),(1256,117108257234996),(1258,4726370955357657052963518199046294),(1259,1153060609002799292),(1263,11843102459536431374361),(1266,1044942876696543284),(1270,869295344537747508),(1276,121510330744989),(1277,5172640921855542077620071496843420),(1279,3416373),(1283,140200551833772),(1285,140204713124072),(1292,139103053660317),(1294,38387564200831634563792928),(1299,118207768879236),(1300,100615582834820),(1308,38387859353261304466300969),(1325,3449129),(1328,227052842434582),(1334,1139531116677685405),(1336,1139529467276009619),(1359,139104932921537),(1360,140204578291884),(1361,1441249191900184608),(1362,1148557007496159389),(1364,9445881522747323621569),(1379,1044959372592316565),(1383,279807093712985204193264795680),(1384,1157565308677881968),(1385,1157562001888608368),(1387,100066161860671),(1388,2629913),(1390,19647258394216945212899348),(1392,79172421296209),(1397,1153061709319880894),(1400,10330613552982870097937),(1405,139103053717710),(1408,136903762026582),(1411,1860056471602651158),(1413,2064437),(1417,959367336615452819),(1426,139654889193557),(1429,11806479192864883712025),(1435,140754200305879),(1447,136904298913985),(1451,118209782145156),(1452,79167588868105),(1482,1013431976379195542),(1484,126451958226985),(1486,8855473099851636269140),(1503,38387453479834795660148768),(1517,136904298922177),(1522,954848893111279751),(1527,9445872506201682968733),(1530,7969817686545936883860),(1533,9297978754048064987190),(1534,9445881516150320775340),(1535,138548934615101),(1536,131949516365865),(1550,1139547609352544449),(1551,1153061709319749822),(1554,1837530776884428881),(1559,11806425149670160670752),(1562,4685909895569302077472),(1565,968380035039117471),(1567,108313439338637),(1579,14093884489946423025695),(1597,4464580457792821952520),(1604,990910129817288852),(1614,7932955736241568268447),(1615,623989487689483388551901184148),(1618,1819489987478298665),(1634,1153060609002537147),(1639,257506036793998641153001570312),(1650,255035295425001063863829135382),(1659,9445881521099398045855),(1662,140204444623064),(1668,139101174472756),(1673,140754200223897),(1676,140204444491992),(1680,139104932864153),(1687,140204444491929),(1688,140204444418241),(1690,3579091739247999451158),(1701,62870046294216368882516103),(1714,131956831363177),(1716,17114800369),(1719,824246153117843588),(1726,16980582641),(1733,9445881505702342967468),(1740,10330568516987066195975),(1743,4612122917624860639254),(1747,137454457340082),(1765,1148557007965921437),(1769,9335178530960543547549),(1771,1153061709319626942),(1777,1148557009912316094),(1788,999917878962176135),(1791,139104932864215),(1793,1121518367436087431),(1794,1139543212446990500),(1795,3468379716618840866835),(1800,14093884482798926438455),(1801,12987016787982039588881),(1807,1130525566757953671),(1808,11806208975238779346969),(1821,77380587521267341637361870),(1824,1135039063399170237),(1827,111225344864159681416273961),(1828,1720444884026400823),(1842,111225344864159680141066285),(1845,140204713124056),(1862,1153058409375604949),(1865,139104932921408),(1873,999917878961823879),(1879,8302034750497363517593),(1888,572004985794191385),(1901,140204444491991),(1902,77682855991273379860316352),(1903,140204444549345),(1909,1139547610493493461),(1914,9445746396616225054880),(1916,1121515609998917656),(1920,1139534415213011092),(1922,1837521980522930254),(1924,83572547723273),(1932,141303956119637),(1936,1396163716931960851),(1940,4685981958108659130390),(1942,7464233777429770646554098381996108),(1944,11437553330685045162015),(1947,123709689569425),(1973,131956831232041),(1978,37783101318059662709833774),(1980,1860034478551121945),(1998,1720444884026400827),(2000,14942047361034562379782),(2006,1860056472676524126),(2030,11363487112520941248532),(2032,1153061709319626945),(2040,2029313002487754702868),(2049,972865490711117847),(2057,140200551743647),(2061,725163654659670032),(2069,105015642783903),(2071,140202699489439),(2073,34156213156237184156049425),(2082,824246153117745284),(2093,9150287705672744869909),(2108,1085498917339480236),(2115,2064469),(2120,436899747228540953),(2121,138553498271829),(2122,123709890871453),(2126,19647332212716788175257620),(2133,896316943107244164),(2135,12987016787981905371153),(2143,139103322218702),(2154,9445872497404247769248),(2165,38387564205356124442247190),(2167,9445881516149313994911),(2170,139104932864213),(2174,500916249433740749382464885348342731997225),(2186,67103020796430335752716433),(2189,1139534964834541732),(2197,77380661308242536427020448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613815 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1cf402882230799 0x381c08980e306e6 0x2fe2b38603017e 0x21c39b90f5012d) (w 0x1a8447f802f1202 0xeec042890281c7 0x4543d28545075e 0x1cdc38a88d111ea)) (q (w 0x21c0f183f51202 0x23fc002802f01c6 0x1c541b040858d42 0x22c87e880c8213) (w 0x36208bc2ef0c72 0x11ac08b89030f9e 0x13f42a285131c76 0x3f7447d853311ea))) (q (q (w 0x1ed44ba89ff1016 0x3dac61787af0f62 0x240439b87150212 0x3441be859f000a) (w 0x1a8404388ff03c6 0x38c017808511fa 0x2404690885e810b 0x21401786a111fe)) (q (w 0x23fc03d8900810b 0xbe3508085005e 0x72c10786531345 0xe842a9871721aa) (w 0x23dc47c89010ace 0x1ee471815b1206 0xbc03d803311c5 0x1cdc47a803111fe)))) (q (q (q (w 0x234203dc03111ee 0x2d447c890308b2 0x24041d08553154a 0x1ec01888f7005e) (w 0x8c42f80d311fe 0xd1a042c8e311fe 0x3eb405187e91c26 0x1c5c22c8567048e)) (q (w 0x2862038c00500e2 0x1c412f8dcb1fc2 0x241c47280d50e2e 0xbc03d8085121e) (w 0xc447f88f70e6e 0x40c0dd407191fa 0x1d47608193112a 0x18e40c590331082))) (q (q (w 0x25a4468856703e2 0x584081819280eb 0x19a41d783c1112a 0x7c431c818b00ea) (w 0x1744b488d10ace 0x240a03ac15b11f2 0x1c403a807b83fe 0x23fc017803111ee)) (q (w 0x209c4c640759202 0x17fc44a884104d6 0xcac0fa82090c72 0x5c73581691206) (w 0x262442f8a7101da 0xbc47b815b0e6e 0xc403a88f911fe 0x203200bc90100e2))))) (q (q (q (q (w 0xefc1da8c2f033e 0x2efc3d788090922 0x18e42b38b070d66 0x1d630181f105de) (w 0x1ebc2d5894b0abd 0x187461789b1020a 0x9bc4c083710aba 0xbbc39b89031336)) (q (w 0x7c40c5899f00ea 0x1d60ad86030aa6 0xca461288310115 0x44c05f8147018e) (w 0x159c0f886390d66 0x1b12042c2ef0c06 0x2bac1b8861d0c6e 0x1bfc4cd898107d2))) (q (q (w 0xbbc48181b711a2 0x180c03a8115010a 0x23dc017855302b6 0x50c00b88ff0062) (w 0x23e4480807103e2 0x3b40fa8bf480eb 0xf0c42f88d1112a 0x262440382ef11f2)) (q (w 0x1c400b80d3005e 0x1d401888f70e6e 0x3b437f84cc802f 0x5c2a9885f1206) (w 0x1d401787371312 0x240401888ff11ee 0xc447b873711ea 0x23dc39b88f4802f)))) (q (q (q (w 0x5e00b88fc80e3 0x144c0cd8ef51c75 0x13f438a854d09b2 0x5c48084d71dd6) (w 0x1cdc47a88ff005e 0x238a00bc03111ee 0x23aa011c85f0046 0x4252017c00507f6)) (q (w 0x8440078f372256 0x5e3508016801f 0x2582018c8ff01f2 0xa645fe4075845a) (w 0x21a042c55d0aca 0x1c4c585408b902a 0xc647f80170062 0x5c33181f911fd))) (q (q (w 0x2d64b488d08147 0x2fe05180d3010e 0x23d4063d0f511f1 0x2fc35087371202) (w 0x178a05fc8ff010e 0x240a068c44b0ee2 0x5c05f80d39ad2 0xea401340bf91fe)) (q (w 0x23fc389855317de 0x7e2013c0170c4a 0x22406440d98cc6 0xdf408080c50362) (w 0x21ea044c56703e2 0x28c0448031004e 0x9e58580870062 0xc647c871f1d19)))))) (q (q (q (q (q (w 0x5c01380898c2a 0x21c40a88f511fe 0xbe017891e804f 0x2c2a013c0271205) (w 0xfa425a844b0fd6 0x2fc0138707086e 0x2c2a064c01711fe 0x15a4080887b0196)) (q (w 0x50c0648895036e 0x9c0518087017e 0x5a013c8f5002e 0x23d401388ff0112) (w 0xcac43740278116 0x28e34580d0810f 0x202013c02710bd 0x23fc00b80270e26))) (q (q (w 0x1a7404586a11202 0x9e14e8e64802f 0x243a040c38f11cd 0x20448d408b812e) (w 0x25e3b580088103 0x2fe4898003124d 0x241a064c1c908c9 0x40ac64e408b8116)) (q (w 0x3462c891148197 0x2342071c16311a1 0x22076c8e303de 0x1dc43e9849704fa) (w 0x8cc47c40f98956 0x38c47a410191c6 0x23dc001890281c7 0x44e296816e8213)))) (q (q (q (w 0x244208bc67911c9 0x178472441218976 0x4a616280f6824f 0x4be29f85510895) (w 0x2bec25584f50ed1 0x75c00b8901116a 0xe9c6e9413d802e 0x3447b4147802e)) (q (w 0x54e09e8901029f 0x58625b8987039d 0x12dc4c381c311fd 0x23f406688fa82c7) (w 0x140409a40cd8ace 0x3344688135802e 0x5840b188ff000a 0x14047358902819b))) (q (q (w 0x33647b80cd11fe 0x33447c84d711fd 0x54c471801713a2 0x5c0058901027a) (w 0xa5c00b82928017 0x8bc0d18771019b 0x5c2e586090392 0x18e421c86a6827b)) (q (w 0x58638d822a82a7 0x7da0b1c00b10bd 0xcea0b4c1a50fc2 0xd600b80350986) (w 0x1f744ba81270685 0xd41b883e30f5e 0x238a01ac3bb008e 0x51c43d803502c2))))) (q (q (q (q (w 0x66447d868b0d26 0x4b409e8e0511f2 0x58c1b5807f0c4a 0x5c480800d0212) (w 0x14743658da6806b 0x176424b816b063e 0x17fc6b285cb0152 0x232c44a887b008e)) (q (w 0x1a9447c872d117e 0x42400184ab06d6 0x2a600b83f5001a 0x13c407481770035) (w 0x167c00dcf010a8a 0x542054c0170152 0xa5c63d812502b2 0x13043c481c10bfe))) (q (q (w 0x794004813902fe 0x21ec18e80c301f6 0x19f419a833d112a 0x342445f851d1306) (w 0xd405488e30202 0xdac480800d0212 0x2f201ac01702c6 0x5c0a2815900b6)) (q (w 0x234400b816880b7 0xd6480814f006a 0x5c31283330191 0x5c023811c8153) (w 0x9f437484ee808f 0x2bec06f81490b22 0x342411889d70d16 0x11c471871b0eaa)))) (q (q (q (w 0x22fc44a80a91732 0x1fc312890311f2 0xe00b80030956 0x11e00680470211) (w 0x154c22780f9009d 0x13e00b851d14da 0x1fe79488b31f59 0x12ac2128497012d)) (q (w 0x195c246848a812f 0x3fc21985910126 0x322428f8afb052e 0x24e00b833b063a) (w 0x80c6a58591094d 0xae442080490ed6 0x3ec5788c7b0012 0x176c0e080930186))) (q (q (w 0x23ec2e5911b012e 0x7940c7853500fe 0x12ac28e804f10f6 0x206c4d788130b3e) (w 0x42445f88951a12 0x1a9c40e8767001a 0x342024c0171802 0x1b9c085812f0272)) (q (w 0x13e00b8553089e 0x14f409980d10895 0x5c21085d3012e 0x3443b586e88127) (w 0x11046d340978b22 0x25c57d8c890662 0x14d403f88fb0126 0x13c43d81e5031e))))))) (q (q (q (q (q (q (w 0xb41e788410406 0x12410f82350472 0x238c45f8d09112a 0x1d9c3bf89af0212) (w 0x2074409881b11fa 0x12ac00686a7008e 0xe00b80031802 0x58c001801b11f1)) (q (w 0xe00b80351202 0xb2c61f80a50439 0x2403481970dce 0x67401e8043071a) (w 0x12ac21284970ee6 0xc6c065902b0276 0x10a42f4401b802e 0x6c6448afb11c2))) (q (q (w 0x12ac0d580cb047a 0x1a9c40987f50636 0x37e200dc0171732 0x2425584c1092e) (w 0xb600b80e901f6 0x2457d84bf00c9 0xf600b80e901f6 0xec36d82351285)) (q (w 0x52c320802d007a 0x6c07480fb0012 0x7bc16088950276 0x424331862501da) (w 0xc6c47d88f9001a 0x12dc07186a711a2 0xc00586c91732 0x6e00b8901006a)))) (q (q (q (w 0x203424880270535 0x3e7472382e30f2e 0x20743dc801505de 0x2064405881312ea) (w 0x9e00b86390d4e 0x238c3bc80fb0b09 0x23ec00d88fd004e 0x1b2446888f91732)) (q (w 0x12dc001810901c6 0x5c01a8901001a 0x1f1a001c901029e 0x1c0ef400d9552) (w 0x9e07d87bc8037 0xb600181bf11fd 0xd660f81c71371 0x76a001c00311fd))) (q (q (w 0x27c780403b800a 0x40c1dd81ec807b 0x22540f3817f11a2 0x23f447d82ef0786) (w 0xec002890311c6 0x138400b84f30386 0x5c27984ab0d9a 0xec01e88f88077)) (q (w 0xb448081630006 0x1e2c11c8584805b 0x3074001403b802e 0x1d2016c901005a) (w 0x5c1b58719025a 0x8040bc87e0807b 0xdac18d81cd03ee 0x802021c01700ba))))) (q (q (q (q (w 0x7dc1f9864105a6 0x1741b5831b039a 0x25a47494047802e 0x1447d88f911a2) (w 0x2c02e8157008e 0x43d401688f702c6 0x2e00b89010006 0x11e47d80b511f1)) (q (w 0x12600b83931989 0x15a027c45911f9 0x79406285351b32 0x3eb443d875d0fd2) (w 0x5c2b388fd1306 0x333a02bc00511f6 0x23e2029c2f100a6 0x2c6be90f500ae))) (q (q (w 0xc01688f702c6 0x18bc4c0400b9202 0x378c6eb902f15f6 0xcfc0f683af15ae) (w 0x3447140578dfe 0x232c43d81e500ae 0x45448188fd0dfe 0x3600b807b1afa)) (q (w 0x5c481811911a1 0x31c00688fa80af 0x58c005800500ae 0xb400188f71202) (w 0x2e1c280da8007 0x3647f86990005 0xb600b87110431 0x26b2022c31f0089)))) (q (q (q (w 0x5c01340578d26 0x11600b8044804f 0x1a627881291729 0x14d46cc88cd020d) (w 0x1d60f289b7031e 0x24e203dc2ef1655 0x5e40c180f30556 0x5c227828680ff)) (q (w 0x1ac41068edc8127 0xc361885f0d5e 0x2204bc017001a 0x23c020830f1c06) (w 0x34013885f012e 0x1ba41124041802e 0x8c006405980b2 0x219c3408868812f))) (q (q (w 0xfd4020409f90b6 0x12dc77c88f7012e 0x74c4fc4041801a 0x5c25589c50dce) (w 0x2945ff8376814b 0x90c0f88733112a 0x234436188fb11f2 0x13cc01381bf000a)) (q (w 0x2c2054c003001a 0x48a058c6c317fe 0x2c446c88db17f6 0x380c00482ad0056) (w 0x5f403480f70206 0x1b0c054879f0892 0x6fc0a180050006 0x5c00684f3004e)))))) (q (q (q (q (q (w 0x13cc67e890280d3 0x7b2054c069001a 0x2c656b8895021a 0x164c05287c1193d) (w 0x23f425081f10162 0x14361890311f2 0x23ec46884f30956 0x3d455040a5800a)) (q (w 0xcdc12081ad059e 0x13cc38482530d56 0x1204002848302fa 0x240c00b80830f02) (w 0x1f040c88009055a 0x29422480f71c06 0x6fc01380690152 0x1400186c309e6))) (q (q (w 0x32034c3f5001a 0x1a447b4083830a 0x39042eb40698082 0x1b0c4f286c10842) (w 0x24a052c0170006 0x5c006861500ae 0x43bc0518cf680af 0x1c1c009805712b2)) (q (w 0x238a009c017001a 0x1a400684f30592 0x494110405791ee 0x1e24049c38b0e76) (w 0x239c0ab80090d62 0xdac0df805d008a 0x2252051c017001a 0x23e4481873300b2)))) (q (q (q (w 0x23f45a78d310486 0x12ac00288e311f6 0x34279802709e6 0x1a405180570082) (w 0xc7404a402791a2 0xba411a877d007e 0x34385844f0c1e 0x9c47b403f802e)) (q (w 0x34031885e804f 0x16f402d80a48083 0x18c0468073089e 0x55c1b580450012) (w 0x15e00b800d00ba 0x2a8a02cc0d30019 0x1b8c3b280e70f6e 0x294061844f029a))) (q (q (w 0x1b0c08a806100b2 0xdc401380050006 0x1e2427e80570082 0x1741fa808306d6) (w 0x1064688017001a 0x3cc442f901b019d 0x116a02bc6a50486 0x219c42482092006)) (q (w 0x12dc0c5844f00ae 0x159c1a083bb000a 0x5c70888310f42 0x2e005887a80af) (w 0x2c441892b07c5 0x384441887b900ae 0xc4005c0050d86 0x15e044800c8063))))) (q (q (q (q (w 0x10430a8031032a 0xeec0138003001a 0xd244e08e208063 0x454121887b17fe) (w 0x13f4023898880b3 0x1a9400284b70062 0xa018c027001a 0x27a005c00d0016)) (q (w 0x2c47c8f6b041a 0x104013800d000a 0x12dc4c480170062 0x57a005c00d0d4a) (w 0x3400288fb022a 0x9c018800b0776 0x33f4043400b8082 0x1dba018c00d0c2a))) (q (q (w 0x9e400882270096 0x1f7452d8f2105b6 0x167408287af0f66 0x8fc4208ae103e6) (w 0xcac05d81c5112a 0x217c47e89d105de 0x147b58243096e 0x340138003002e)) (q (w 0x4600580310082 0xc600b820d10bd 0x23e2023c1cb1329 0x23ec00680110062) (w 0x12dc4c4800d000a 0x3e82008c00d0d4a 0x15a465280af009a 0x2254672806b0e8e)))) (q (q (q (w 0x7c4121811515ae 0x113404286f08063 0x14c425a88ab0896 0x16443d83af076e) (w 0x367c08880310026 0xc361808903e2 0x444818707022a 0x3401380410016)) (q (w 0x972009c00d02b6 0x202461785a50706 0x90c7bc87af0fd2 0x7b41db8f7505de) (w 0xc60f88115133e 0x168408982af0209 0x2b3c1578c248097 0x3dd4018804b0a92))) (q (q (w 0x267c0f68031876e 0x4447b588fd05de 0x1400181f11b3e 0x440098115001a) (w 0x2c2025c0270082 0x23f42a0800f035e 0x1eba02cc05f0e12 0x16443d807b14c2)) (q (w 0x12c48188fd11f2 0x454005800d0006 0x90c01380110026 0x367c018400b8082) (w 0x7c4215811103da 0x23f447c874505de 0xc00584fd1ed6 0x454020800d000a)))))))) (q (q (q (q (q (q (q (w 0x23ec00980270022 0x2e468800d000a 0x32008c00d0046 0xc6005801381b2) (w 0x21ec58385670e99 0x238c019860f1206 0x4408a800b0006 0x5c006836b004e)) (q (w 0x165c08d87e88067 0x10402988248083 0xfc43d81e50a62 0x180c47189030e16) (w 0xc12188fd009e 0x4540a1800b001a 0xcc01880270022 0x3400288fb002e))) (q (q (w 0x2404988e88023 0x1143c4815709fa 0x341b5805d0106 0x43ac4814031802e) (w 0x180c47c84fd1a32 0x4c006824311fa 0xc40138097022a 0x44017800b0022)) (q (w 0x2344005800d000a 0x3409a885e8017 0x2c4c6b740118016 0x1df41b887a9112a) (w 0x5c18d844f016e 0xebc1ba8d348027 0x2ffc43d82a30a62 0x1b0c06985670026)))) (q (q (q (w 0x1f6400888f7002a 0xc6c4de83950c2a 0x5c001800d0016 0x46006866303f2) (w 0x23da013c0430019 0x5c18d8b010036 0xbe41080088037 0x20b42e88a07095e)) (q (w 0xc6c4de88c5089e 0xc600b800d0d62 0x9c18d89bd0035 0x6e00b800d0016) (w 0x1edc3b089af00e9 0x2ffc43d8c2f0f66 0xce361885f11fa 0xfa44d58131005d))) (q (q (w 0xca017c0170636 0x1b0c357872b0062 0x4400d859f004e 0x541fa800d026a) (w 0xc600b80030016 0x14409f80ad0001 0x2b742d18821009a 0x40c1b8802f140e)) (q (w 0x87c05b877d1206 0x2314227882d0026 0x23f401982ef0316 0xc6c4de84b71312) (w 0x133c00280271ed6 0x1a9409a80110036 0x2c00a83f5001a 0x600b80310006))))) (q (q (q (q (w 0x2409890911129 0x179c43d88210a62 0x8c471895700fa 0x3418d89bd0006) (w 0x2c00d8001002e 0x1222001c0570003 0xebc44a8821208a 0x23ec4818a1d0cee)) (q (w 0x5c00a800510be 0x26f400d88fd05de 0x3409a80030636 0xe00b800b004e) (w 0x4001846f11f1 0x23e2001c8e3001a 0x34000800307f6 0x23fc001c2730003))) (q (q (w 0x15ac2d08f2c8017 0x23d2006c6391f5a 0x3743e440118002 0xa2419e40139e0a) (w 0x24d410589188037 0x5c000890d0e6e 0xbe34f8010804f 0x23f401780fd0015)) (q (w 0x5c000801a8063 0x23dc04d885e8037 0x7d442b40338e6e 0x50447d403f81d6) (w 0xcc17783fd0f5e 0x4401880050776 0xfc4bf40338016 0x5cc481403f802e)))) (q (q (q (w 0x1cdc47b803310be 0x1a7c008800b1202 0xac404c40338022 0x5c1fa859f00f2) (w 0x10401f887a8083 0x7ac00584fb011e 0xdac02e801a807f 0xfc42f401b802e)) (q (w 0x44480873711ee 0x387c05040338066 0xca01fc59300ca 0x2a019c0110d3e) (w 0x5b2011c0330046 0x2342019c017041e 0x24ec3a440238046 0x1f444844041a15e))) (q (q (w 0x107425c887a8087 0x1cac36783a70bba 0xfd4331859f0dbe 0x421a022c01706e2) (w 0x4402289031416 0xdac02e801b0d5a 0x5c01180310016 0x11640389028037)) (q (w 0x1bfc1d385930069 0x7c402289010162 0x6c00588f507de 0x5c01880230002) (w 0x24042c989fa806b 0x2c434f83ef006a 0x6c40388f51206 0x7c4331800b0b3e)))))) (q (q (q (q (q (w 0x23ec00080230062 0x6e468800b000a 0x444718a9f210d 0xd6005801b00ba) (w 0x1d743b1880b0019 0x1484009400d8c06 0x123c4d140138a4e 0x315a009c0130ad6)) (q (w 0x4352022c1d902ca 0xba438b80130396 0x3448080170a3e 0x2092006c5210a4e) (w 0x10400b89010e2e 0x114471800d0027 0x198c0028f6b0486 0x4434f80110c72))) (q (q (w 0x4a006c00511f6 0x238c31c80450e3a 0x147b58001001a 0x1a7c12180110cc6) (w 0x3600288fb0022 0x1448182751201 0x4e29483ef002e 0x1c2c01980411081)) (q (w 0x198c0028f6b1206 0x198c00888e30026 0x922009c243001a 0x5c28f801f0f8e) (w 0x4340208824803f 0x240c0f28ff10e16 0x3dac0a1887b01ae 0x400f8663000a)))) (q (q (q (w 0x90c00988e3002e 0xd447d800d0022 0x8c018800b000a 0x28e2006c8d10036) (w 0xc48640138c0a 0x7e00b833a8037 0xc6a011c01701dd 0x5c18e4033802e)) (q (w 0x10600b8488806b 0x16f2022c0170b29 0x5c39d404b802e 0x13e00b8640809b) (w 0x19d2028c0170cbd 0x5c3ed4053802e 0x16600b882080af 0x223a02dc0171059))) (q (q (w 0x5c49f4061802e 0x19600b897880c7 0x462034c0170171 0x5c03e406b802e) (w 0x1d600b80b680e7 0xf1a03cc0170d05 0x5c4a3407b802e 0x15600b805480fb)) (q (w 0x392041c0170c11 0x5c4e54085802e 0x22600b87ba810f 0x682046c01713d9) (w 0x5c1b5408f802e 0x5600b80148127 0x173204ac0170d11 0x5c0e64097802e))))) (q (q (q (q (w 0x26e00b81f68133 0x69204fc01701e1 0x5c05340a1802e 0x5e00b828a8147) (w 0x4041907900f5 0x34000831480f7 0x241c6be90928107 0x20c4918001001a)) (q (w 0x27a041c00d1242 0x1c6401e90bf0936 0xf40878934807b 0x16da01ec0830f3e) (w 0xf601e80830f3e 0x4e3cf801311fd 0x189438c804900f5 0x4c0018929126a))) (q (q (w 0x9c49b40138f3e 0x4e3cf80130006 0x212c041803d0d32 0xf4009879f0002) (w 0x403840138106 0xf638f8360804f 0x4e009802f004d 0x4013c69b0115)) (q (w 0x4c34c802f801a 0x23bc01084d08093 0x124486801300e3 0x126041879f0002) (w 0x23fa03dc001022d 0x124001807b072a 0x13dc0c240138026 0x4e00988fc8093)))) (q (q (q (w 0x4469879f0301 0x3400988d711b6 0x1ec12388de80f7 0x4e009800111a6) (w 0x22ea03dc00d11f1 0x344898001001a 0xbc0a980128107 0x1a6400986631aca)) (q (w 0x12447f8001127a 0xd400f402f80f6 0x334225401f852e 0x17d42fb843302ba) (w 0x15c0ae801e806b 0x1b41688188803f 0x24d408f8035003e 0x7456380490006))) (q (q (w 0x24c2eb845f084e 0x198c03d86df0002 0x172c09b808f0026 0x4024884f005e) (w 0x2e74070400380f6 0x198c000869b1212 0x401380030026 0x98447f401d801a)) (q (w 0x37fc494401f90be 0xc4038012804f 0xbc6ff88ee805f 0x1ec4808021004e) (w 0x14005401d803a 0x8634c801d803a 0xc00088070426 0x2432001c013003a))))))) (q (q (q (q (q (q (w 0x72013c8e5169e 0xc01080270d3e 0x443e8800100f6 0x7605f89228007) (w 0x86000869b0035 0x6340328023144d 0x421c27c857f0e06 0x400d809310d6)) (q (w 0x24dc48c800d003a 0x85a011c0030042 0xc00e893704ca 0x4272013c00d0042) (w 0x1a41d788a1021a 0x24dc8438703183e 0xc00d905b110e 0x9c03881430002))) (q (q (w 0x246449b857f0046 0x6c006801d0042 0x6c24980010006 0x282c849401b8002) (w 0x340008907124e 0x76001801b00ba 0x740248edf0241 0xc000801b00ba)) (q (w 0x764ef80aa8037 0x860558ad90755 0x8e17881d5199d 0x24444378f191a25) (w 0x2c03d80030002 0x3c2402385c6804f 0xbe177800f212a 0xff40f6827b0f5d)))) (q (q (q (w 0x214c03b803585de 0xebc4338243005e 0x21742bf800504b6 0xe404e85ff169e) (w 0x13dc384866300be 0x9c69780130036 0x22023c00b00f6 0x404c126855b046e)) (q (w 0xfe034803f055a 0xebc121802f008e 0x96c2ff886710ba 0xe404e857f1a5e) (w 0x4013870900be 0x1400d80130cc6 0x2c03d8b4f09ee 0xe0018902804f))) (q (q (w 0x7ec01a80211139 0x42545ac85c70396 0x1c2427b8005001e 0x15fc01c866300be) (w 0x1401a88fa801f 0x3c015857f09ee 0x2742ff824b075e 0x6c005807b0006)) (q (w 0xfc01381430026 0x1400d8001001e 0x17c384802709ee 0x15fc01c80130cc6) (w 0x27412583af0bfe 0x238c001800b00f6 0x3e005807b169e 0x1a94006801f11f1))))) (q (q (q (q (w 0x3c041400d8016 0x90c00e8894803f 0x1a4033401d91f6 0x6c002800d003a) (w 0x7c00180010026 0x8c420401d8016 0x238c44a802d16b2 0x90c33180051ed6)) (q (w 0x14000804304da 0xf741038028800b 0x7400288e30b0e 0x3c006801f0006) (w 0xe009801b0016 0x2342002c2ef0e61 0x55410040038006 0x243c006c12d009e))) (q (q (w 0x24c01980011216 0x24d2007c0030132 0x24c019892f001a 0x2252009c0030132) (w 0xd7c020813b05ca 0x24940488249052e 0x554027804b1262 0x1ab41008ad115a6)) (q (w 0x1a6c009804900ba 0x24c03c80330002 0xfbc00780030132 0x25c004400f801e) (w 0x4e001809300c6 0xb9444b813b0165 0x241c0488911051a 0x1a6448680491ad2)))) (q (q (q (w 0x62c37180790002 0x24c096807f00aa 0xfd400180990136 0x40c020401b8d86) (w 0x159c61a83af1a6a 0x35a44838911051a 0x241434c890d007a 0x1fc02a818b0036)) (q (w 0x24c000890b025a 0xc00a80990136 0x3e007869f001e 0xcc03080850011) (w 0x60a004c0030136 0x4b4095804d02aa 0x24c000890b11ca 0x6e00780030132))) (q (q (w 0x28c476800d11e1 0xc04c80930066 0x3600d869f001e 0x243c0818051009d) (w 0x2643008699098a 0x241fa809b0186 0x4c43080791212 0x448380030142)) (q (w 0x6cc0c24009801a 0x133c0008009121a 0x2d5c00c82708013 0x13c0aa805106a2) (w 0x24c019869b126a 0x1a7c001809b0132 0x2402007c009001b 0x24c1008155009e)))))) (q (q (q (q (q (w 0x3c02e80990066 0x26004869f0006 0x1441a8882304e1 0x264049803302aa) (w 0x1002007c0030136 0x4486800f009e 0x2402480030132 0x260048049001a)) (q (w 0xc04c800f009d 0x4400483ee801b 0x232004c0110d3e 0x4940aa81871046) (w 0x24c00088e5009a 0x24001809b0132 0x2400690868013 0x14c5ab80748013))) (q (q (w 0x3aba006c0030066 0xc01980632156 0x2f9402d902a801f 0x4e001800110aa) (w 0x40ac0cb805b17c9 0x114020807d00a2 0x2403c80010276 0x6e44a80198006)) (q (w 0x25400785b313a9 0x1e401980631452 0xf0c47d400f8006 0xc4177800300f2) (w 0x249a00ec9030012 0x1e400e891f000a 0x240188003002a 0x140359086800b)))) (q (q (q (w 0x16001800b0022 0x59c75181b51129 0x65c009803709f6 0x94020807d00a2) (w 0x1e400483f5001a 0x3600280030016 0x1400681430035 0xf0450e88fa800b)) (q (w 0x54018800905de 0x3b6c481800300f2 0x6444a800b000a 0x13dc59b86b1001e) (w 0x240058007000a 0x447a87d10006 0x1e40a8010800b 0x447280891209))) (q (q (w 0x238a006c0050006 0xec1b1400f800a 0xe54000890b122e 0x46001800b001e) (w 0xec0ec824902f5 0x241406a8897120e 0x1403c80011212 0x1cc02c8011002e)) (q (w 0x46001800b001e 0x3c47b803b1201 0x46008869f0006 0x445a7863d0101) (w 0x3c00580050002 0x30ec3e8800c800b 0xc019800f000a 0x24140378910800b))))) (q (q (w 0x3c1ca80090002 0x36002800b0006 0x24037803b1649 0x2c0078395000a) (w 0x2472006c00d0006 0x2c000800d1152 0x6002800f0182 0x24746c585b104c5)) (q (w 0x21c5a78bdb0e46 0x1e40198351032e 0x3c03980590012 0x400280030016) (w 0xe 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h58 h59 h64 h92 h100 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2613815 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3821,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z810,Z1634,Z2652⟩,⟨⟨(R Z298 u69 69),Z3952,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1036 u92 92),(R u101 Z1996 101),Z2907⟩,⟨⟨Z510,(R (R Z4112 u36 36) u100 100),Z510,Z510⟩,Z1218,Z2265,Z3292⟩,⟨(R Z665 u69 69),Z1514,Z2415,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,Z894,(R u114 Z1755 114),Z2768⟩,⟨⟨Z400,Z3978,Z400,Z400⟩,(R u21 Z1081 21),Z2051,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z541,Z4137,Z541,Z541⟩,(R u121 Z1274 121),Z2330,Z3308⟩,⟨Z719,Z1542,Z2437,Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3906 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,Z944,(R u37 Z1873 37),Z2815⟩,⟨⟨Z455,(R (R Z4038 u36 36) u100 100),Z455,Z455⟩,(R u21 Z1131 21),Z2158,(R Z3155 u117 117)⟩,⟨Z564,(R (R Z1362 u25 25) u28 28),Z2365,Z3328⟩,⟨Z772,Z1563,Z2483,Z3649⟩⟩,⟨⟨⟨Z179,Z3929,Z179,Z179⟩,Z982,(R u101 Z1938 101),(R Z2858 u117 117)⟩,⟨⟨Z488,Z4064,Z488,Z488⟩,Z1182,Z2201,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z612 u92 92),(R u85 Z1481 85),Z2385,Z3434⟩,⟨Z788,Z1592,Z2601,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3826,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z814,Z1646,(R u114 Z2674 114)⟩,⟨⟨Z334,Z3959,Z334,Z334⟩,(R Z1040 u92 92),(R u101 Z2000 101),Z2911⟩,⟨⟨Z516,Z4117,Z516,Z516⟩,Z1222,(R Z2273 u100 100),Z3296⟩,⟨(R Z670 u69 69),Z1525,Z2420,Z3524⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,Z920,Z1765,(R u114 Z2792 114)⟩,⟨⟨Z404,Z4018,Z404,Z404⟩,(R u85 Z1103 85),(R Z2060 u100 100),Z3095⟩,⟨⟨Z545,Z4151,Z545,Z545⟩,Z1305,Z2341,Z3312⟩,⟨Z724,Z1546,(R (R Z2460 u44 44) u64 64),Z3610⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,Z956,(R u101 Z1895 101),Z2838⟩,⟨⟨Z463,Z4046,Z463,Z463⟩,(R u21 Z1144 21),(R Z2167 u122 122),Z3192⟩,⟨Z570,(R (R Z1366 u28 28) u59 59),Z2369,Z3338⟩,⟨Z776,Z1572,Z2487,Z3665⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3936,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z988 u81 81),Z1957,Z2878⟩,⟨⟨Z495,Z4070,Z495,Z495⟩,Z1196,(R Z2219 u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z617 u92 92),(R u85 Z1488 85),Z2389,Z3458⟩,⟨Z792,Z1598,(R (R Z2618 u49 49) u59 59),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,Z818,(R Z1653 u92 92),Z2680⟩,⟨⟨Z344,Z3965,Z344,Z344⟩,(R u85 Z1060 85),Z2025,(R u121 Z2942 121)⟩,⟨⟨Z520,Z4123,Z520,Z520⟩,Z1226,(R u101 Z2304 101),Z3300⟩,⟨Z694,Z1532,Z2426,Z3564⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u114 Z925 114),(R (R Z1788 u33 33) u36 36),(R u114 Z2797 114)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4024,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1108 85),(R u121 Z2102 121),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z550,Z4163,Z550,Z550⟩,Z1322,Z2345,Z3317⟩,⟨Z755,Z1554,Z2468,Z3615⟩⟩,⟨⟨⟨Z155,Z3917,Z155,Z155⟩,Z968,(R u37 Z1908 37),Z2842⟩,⟨⟨Z471,(R (R Z4053 u36 36) u100 100),Z471,Z471⟩,(R u85 Z1159 85),Z2188,Z3200⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1389 u92 92) u123 123),Z2373,Z3352⟩,⟨Z780,Z1583,(R u114 Z2583 114),Z3689⟩⟩,⟨⟨⟨Z284,Z3940,Z284,Z284⟩,Z999,(R u37 Z1961 37),(R Z2883 u64 64)⟩,⟨⟨Z500,Z4077,Z500,Z500⟩,Z1201,Z2250,Z3251⟩,⟨Z622,Z1500,Z2394,Z3501⟩,⟨Z796,Z1603,Z2636,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,Z823,(R Z1657 u92 92),(R u114 Z2688 114)⟩,⟨⟨(R Z352 u69 69),Z3971,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1076,(R Z2034 u36 36),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z528,Z4130,Z528,Z528⟩,Z1231,(R u101 Z2320 101),Z3304⟩,⟨Z700,Z1538,Z2430,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3900,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u114 Z929 114),Z1811,Z2811⟩,⟨⟨(R u65 Z443 65),Z4032,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1112 85),(R (R Z2139 u41 41) u44 44),(R u121 Z3138 121)⟩,⟨⟨Z556,Z4167,Z556,Z556⟩,(R (R Z1338 u92 92) u122 122),Z2358,Z3322⟩,⟨Z762,Z1559,Z2475,Z3619⟩⟩,⟨⟨⟨Z172,Z3923,Z172,Z172⟩,Z972,(R u101 Z1934 101),Z2852⟩,⟨⟨Z475,Z4058,Z475,Z475⟩,(R u85 Z1169 85),(R (R Z2195 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨Z595,(R Z1393 u123 123),Z2379,Z3412⟩,⟨Z784,Z1587,(R (R u114 Z2591 114) u122 122),Z3716⟩⟩,⟨⟨⟨Z290,Z3946,Z290,Z290⟩,(R Z1014 u28 28),(R u101 Z1986 101),Z2887⟩,⟨⟨Z504,(R (R Z4105 u36 36) u100 100),Z504,Z504⟩,Z1214,Z2256,(R Z3260 u123 123)⟩,⟨Z654,Z1506,Z2411,Z3510⟩,⟨Z806,(R (R Z1629 u28 28) u64 64),(R Z2644 u123 123),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,Z1635,Z2654⟩,⟨⟨Z331,Z3954,Z331,Z331⟩,(R Z1037 u92 92),(R u101 Z1997 101),Z2908⟩,⟨⟨Z512,(R (R Z4113 u36 36) u100 100),Z512,Z512⟩,Z1219,Z2268,Z3293⟩,⟨(R Z666 u69 69),Z1515,Z2416,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,Z897,(R u114 Z1757 114),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z401,Z3979,Z401,Z401⟩,(R u21 Z1083 21),Z2052,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z542,Z4138,Z542,Z542⟩,(R u121 Z1277 121),Z2332,Z3309⟩,⟨Z720,Z1543,(R (R Z2456 u44 44) u64 64),Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3907,(R u65 Z129 65),(R u65 Z129 65)⟩,Z945,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2829 u53 53)⟩,⟨⟨Z459,Z4039,Z459,Z459⟩,(R u21 Z1133 21),Z2161,Z3158⟩,⟨Z565,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2366,Z3333⟩,⟨Z773,Z1566,Z2484,Z3651⟩⟩,⟨⟨⟨Z181,Z3930,Z181,Z181⟩,(R Z983 u81 81),(R u101 Z1939 101),Z2859⟩,⟨⟨Z489,(R (R Z4067 u36 36) u100 100),Z489,Z489⟩,Z1187,Z2203,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z614 u92 92),(R u85 Z1482 85),Z2386,Z3436⟩,⟨Z789,Z1595,Z2613,Z3737⟩⟩⟩,⟨⟨⟨⟨Z35,Z3829,Z35,Z35⟩,Z815,Z1647,(R u114 Z2675 114)⟩,⟨⟨Z335,Z3960,Z335,Z335⟩,(R Z1041 u92 92),Z2009,(R u121 Z2939 121)⟩,⟨⟨Z517,Z4120,Z517,Z517⟩,Z1223,(R Z2274 u100 100),Z3297⟩,⟨Z671,Z1527,Z2421,Z3525⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u114 Z922 114),Z1782,Z2793⟩,⟨⟨Z405,Z4019,Z405,Z405⟩,(R u85 Z1104 85),(R u121 Z2093 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z546,Z4152,Z546,Z546⟩,(R u58 Z1307 58),Z2342,Z3314⟩,⟨Z731,Z1547,(R (R Z2461 u44 44) u64 64),Z3612⟩⟩,⟨⟨⟨Z147,Z3914,Z147,Z147⟩,(R Z959 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2839⟩,⟨⟨Z465,Z4047,Z465,Z465⟩,(R u85 Z1156 85),(R Z2168 u122 122),Z3193⟩,⟨Z576,(R (R Z1367 u25 25) u59 59),Z2370,Z3339⟩,⟨Z777,Z1579,(R u121 (R u114 Z2516 114) 121),Z3666⟩⟩,⟨⟨⟨Z261,Z3937,Z261,Z261⟩,Z989,Z1958,(R Z2880 u64 64)⟩,⟨⟨Z497,Z4072,Z497,Z497⟩,Z1197,(R Z2220 u123 123),Z3245⟩,⟨Z618,(R u85 Z1490 85),Z2390,Z3465⟩,⟨Z793,Z1599,(R Z2619 u59 59),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,Z819,(R Z1654 u92 92),Z2682⟩,⟨⟨Z346,Z3966,Z346,Z346⟩,(R u85 Z1062 85),Z2026,(R u121 Z2943 121)⟩,⟨⟨Z521,Z4124,Z521,Z521⟩,Z1227,(R u101 Z2310 101),Z3301⟩,⟨Z695,Z1533,Z2427,Z3568⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3895,(R u65 Z115 65),(R u65 Z115 65)⟩,Z926,Z1808,(R u114 Z2798 114)⟩,⟨⟨(R u65 Z434 65),Z4025,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1109 85),(R u121 Z2106 121),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z551,Z4164,Z551,Z551⟩,Z1331,Z2348,Z3318⟩,⟨Z758,Z1556,Z2471,Z3616⟩⟩,⟨⟨⟨Z158,Z3918,Z158,Z158⟩,Z969,(R u37 Z1913 37),Z2849⟩,⟨⟨Z472,Z4054,Z472,Z472⟩,(R u85 Z1166 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3204⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1390 u92 92) u123 123),Z2374,Z3359⟩,⟨Z781,Z1584,(R u114 Z2586 114),Z3690⟩⟩,⟨⟨⟨Z285,Z3943,Z285,Z285⟩,(R Z1010 u28 28),(R u37 Z1969 37),(R Z2884 u64 64)⟩,⟨⟨Z501,Z4078,Z501,Z501⟩,Z1202,Z2252,Z3252⟩,⟨Z645,Z1501,Z2395,Z3505⟩,⟨Z797,Z1605,Z2639,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,Z825,(R Z1658 u92 92),Z2691⟩,⟨⟨Z353,Z3972,Z353,Z353⟩,(R u21 Z1077 21),Z2045,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z531,Z4131,Z531,Z531⟩,(R u121 Z1265 121),(R u101 Z2322 101),Z3305⟩,⟨Z709,Z1539,Z2432,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3901,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z930 u81 81),(R (R Z1813 u97 97) u100 100),Z2812⟩,⟨⟨(R u65 Z447 65),Z4033,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1128,Z2152,(R u121 Z3143 121)⟩,⟨Z557,(R Z1339 u122 122),Z2359,Z3323⟩,⟨Z767,Z1560,Z2478,Z3620⟩⟩,⟨⟨⟨Z173,Z3924,Z173,Z173⟩,Z979,(R u101 Z1935 101),(R Z2853 u117 117)⟩,⟨⟨Z480,Z4061,Z480,Z480⟩,(R u85 Z1170 85),(R (R Z2196 u41 41) u59 59),(R Z3209 u122 122)⟩,⟨Z596,(R u21 Z1449 21),Z2380,Z3417⟩,⟨Z785,Z1588,(R (R u114 Z2592 114) u122 122),Z3719⟩⟩,⟨⟨⟨Z291,(R (R Z3949 u36 36) u100 100),Z291,Z291⟩,(R Z1015 u28 28),(R u101 Z1987 101),Z2897⟩,⟨⟨Z505,(R (R Z4107 u36 36) u100 100),Z505,Z505⟩,Z1215,Z2259,(R Z3262 u123 123)⟩,⟨Z656,Z1511,Z2412,Z3512⟩,⟨Z807,(R Z1630 u64 64),(R Z2645 u123 123),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,Z812,Z1636,Z2656⟩,⟨⟨Z332,Z3957,Z332,Z332⟩,Z1038,(R u101 Z1998 101),Z2909⟩,⟨⟨Z513,Z4114,Z513,Z513⟩,Z1220,(R Z2270 u100 100),Z3294⟩,⟨(R Z668 u69 69),Z1516,Z2417,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z906 u17 17) u50 50),(R u114 Z1758 114),(R u114 Z2790 114)⟩,⟨⟨Z402,Z3980,Z402,Z402⟩,(R u21 Z1084 21),Z2057,Z3052⟩,⟨⟨Z543,Z4139,Z543,Z543⟩,(R u121 Z1280 121),Z2333,Z3310⟩,⟨Z721,Z1544,(R (R Z2458 u44 44) u64 64),Z3604⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,Z953,(R u101 Z1889 101),(R Z2832 u53 53)⟩,⟨⟨Z460,Z4040,Z460,Z460⟩,(R u21 Z1140 21),(R Z2164 u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨Z566,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2367,Z3335⟩,⟨Z774,Z1569,Z2485,Z3661⟩⟩,⟨⟨⟨Z184,Z3931,Z184,Z184⟩,(R Z985 u81 81),(R u101 Z1940 101),Z2862⟩,⟨⟨Z491,Z4068,Z491,Z491⟩,Z1191,Z2205,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z615 u92 92),(R u85 Z1484 85),Z2387,Z3437⟩,⟨Z790,Z1596,(R (R Z2615 u49 49) u59 59),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,Z816,Z1648,(R u114 Z2677 114)⟩,⟨⟨Z336,Z3963,Z336,Z336⟩,(R u21 Z1044 21),Z2011,(R u121 Z2940 121)⟩,⟨⟨Z518,Z4121,Z518,Z518⟩,Z1224,Z2276,Z3298⟩,⟨Z690,Z1529,Z2424,Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,Z923,Z1785,Z2794⟩,⟨⟨Z406,(R (R Z4022 u36 36) u100 100),Z406,Z406⟩,(R u85 Z1106 85),(R u121 Z2096 121),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z547,Z4153,Z547,Z547⟩,(R (R Z1309 u25 25) u28 28),Z2343,Z3315⟩,⟨Z747,Z1550,Z2466,Z3613⟩⟩,⟨⟨⟨Z149,Z3915,Z149,Z149⟩,(R Z962 u17 17),Z1905,Z2840⟩,⟨⟨Z466,Z4049,Z466,Z466⟩,(R u85 Z1157 85),(R Z2169 u122 122),Z3198⟩,⟨(R (R Z588 u28 28) u44 44),Z1381,Z2371,Z3341⟩,⟨Z778,Z1580,(R u114 Z2579 114),Z3668⟩⟩,⟨⟨⟨Z262,Z3938,Z262,Z262⟩,Z995,(R u37 Z1959 37),(R Z2881 u64 64)⟩,⟨⟨Z498,Z4075,Z498,Z498⟩,Z1199,(R Z2221 u123 123),Z3246⟩,⟨Z619,(R u85 Z1493 85),Z2391,Z3491⟩,⟨Z794,Z1600,Z2626,Z3761⟩⟩⟩,⟨⟨⟨⟨Z61,Z3860,Z61,Z61⟩,Z820,(R Z1655 u92 92),(R u114 Z2684 114)⟩,⟨⟨(R Z348 u69 69),(R (R Z3969 u36 36) u100 100),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1066 85),Z2031,(R u121 Z2944 121)⟩,⟨⟨Z522,Z4126,Z522,Z522⟩,Z1228,(R u101 Z2311 101),Z3302⟩,⟨Z697,Z1536,Z2428,Z3569⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3896,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u114 Z927 114),Z1809,(R Z2803 u117 117)⟩,⟨⟨(R u65 Z437 65),Z4030,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1110 85),(R Z2112 u97 97),(R u121 Z3132 121)⟩,⟨⟨Z554,Z4165,Z554,Z554⟩,(R (R Z1336 u92 92) u122 122),Z2354,Z3319⟩,⟨Z760,Z1557,Z2473,Z3617⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3919,(R Z163 u36 36),(R Z163 u36 36)⟩,Z970,(R u101 Z1932 101),Z2850⟩,⟨⟨Z473,Z4055,Z473,Z473⟩,(R u85 Z1167 85),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3205 u122 122)⟩,⟨Z592,(R (R Z1391 u92 92) u123 123),Z2375,Z3372⟩,⟨Z782,Z1585,(R (R u114 Z2588 114) u122 122),Z3691⟩⟩,⟨⟨⟨Z287,Z3944,Z287,Z287⟩,(R Z1011 u28 28),(R u37 Z1970 37),(R Z2885 u64 64)⟩,⟨⟨Z502,(R (R Z4103 u36 36) u100 100),Z502,Z502⟩,Z1205,Z2253,(R Z3258 u123 123)⟩,⟨Z647,Z1503,Z2401,Z3508⟩,⟨Z804,Z1606,(R Z2641 u123 123),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,Z829,Z1712,Z2753⟩,⟨⟨Z371,Z3974,Z371,Z371⟩,(R u21 Z1078 21),Z2046,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z532,Z4132,Z532,Z532⟩,(R u121 Z1268 121),Z2325,Z3306⟩,⟨Z713,Z1540,Z2434,Z3577⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,Z936,(R (R Z1814 u97 97) u100 100),Z2813⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1129,Z2154,(R u121 Z3144 121)⟩,⟨Z558,(R (R Z1340 u92 92) u122 122),Z2361,Z3325⟩,⟨Z769,Z1561,Z2480,Z3633⟩⟩,⟨⟨⟨Z175,Z3925,Z175,Z175⟩,Z980,(R u101 Z1936 101),(R Z2855 u117 117)⟩,⟨⟨Z484,Z4062,Z484,Z484⟩,(R u85 Z1171 85),Z2198,(R Z3210 u122 122)⟩,⟨Z600,(R u21 Z1461 21),Z2382,Z3432⟩,⟨Z786,Z1589,(R (R u114 Z2593 114) u122 122),Z3721⟩⟩,⟨⟨⟨Z292,Z3950,Z292,Z292⟩,Z1025,(R u101 Z1988 101),Z2900⟩,⟨⟨Z506,(R (R Z4110 u36 36) u100 100),Z506,Z506⟩,Z1216,Z2261,(R Z3263 u123 123)⟩,⟨Z660,Z1512,Z2413,Z3514⟩,⟨Z808,(R (R Z1631 u28 28) u64 64),(R Z2646 u123 123),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,Z813,Z1642,Z2665⟩,⟨⟨Z333,Z3958,Z333,Z333⟩,(R Z1039 u92 92),(R u101 Z1999 101),Z2910⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,Z1221,(R Z2271 u100 100),Z3295⟩,⟨(R Z669 u69 69),Z1517,Z2418,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z908 u17 17) u50 50),(R (R Z1760 u97 97) u100 100),(R u114 Z2791 114)⟩,⟨⟨Z403,Z4017,Z403,Z403⟩,(R u21 Z1085 21),(R Z2058 u100 100),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z544,Z4140,Z544,Z544⟩,Z1288,Z2340,Z3311⟩,⟨Z723,Z1545,(R Z2459 u64 64),Z3608⟩⟩,⟨⟨⟨Z139,Z3909,Z139,Z139⟩,Z954,(R u101 Z1891 101),Z2837⟩,⟨⟨Z462,Z4043,Z462,Z462⟩,(R u21 Z1142 21),(R Z2166 u122 122),Z3186⟩,⟨Z567,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2368,Z3337⟩,⟨Z775,Z1571,Z2486,Z3663⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3933,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z986 u81 81),(R u101 Z1941 101),Z2869⟩,⟨⟨Z492,Z4069,Z492,Z492⟩,Z1193,(R Z2217 u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z616 u92 92),(R u85 Z1487 85),Z2388,Z3439⟩,⟨Z791,Z1597,(R (R Z2616 u49 49) u59 59),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,Z817,Z1652,Z2678⟩,⟨⟨Z343,Z3964,Z343,Z343⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2019,(R u121 Z2941 121)⟩,⟨⟨Z519,Z4122,Z519,Z519⟩,Z1225,(R (R Z2299 u41 41) u61 61),Z3299⟩,⟨Z692,Z1530,Z2425,Z3563⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u114 Z924 114),(R (R Z1787 u33 33) u36 36),(R u114 Z2796 114)⟩,⟨⟨(R u1 Z411 1),Z4023,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1107 85),(R u121 Z2100 121),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z548,Z4162,Z548,Z548⟩,Z1319,Z2344,Z3316⟩,⟨Z751,Z1553,Z2467,Z3614⟩⟩,⟨⟨⟨Z152,Z3916,Z152,Z152⟩,Z967,(R u37 Z1907 37),Z2841⟩,⟨⟨Z470,Z4050,Z470,Z470⟩,(R u85 Z1158 85),Z2170,Z3199⟩,⟨(R (R Z589 u28 28) u44 44),Z1384,Z2372,Z3351⟩,⟨Z779,Z1582,(R u114 Z2580 114),Z3670⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3939,(R Z270 u5 5),(R Z270 u5 5)⟩,Z996,(R u37 Z1960 37),Z2882⟩,⟨⟨Z499,Z4076,Z499,Z499⟩,Z1200,(R Z2222 u123 123),Z3247⟩,⟨Z621,Z1496,Z2392,Z3495⟩,⟨Z795,Z1601,Z2630,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,Z822,Z1656,(R u114 Z2686 114)⟩,⟨⟨(R Z349 u69 69),Z3970,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2033 u36 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z525,Z4129,Z525,Z525⟩,Z1230,(R u101 Z2317 101),Z3303⟩,⟨Z698,Z1537,Z2429,Z3570⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3897,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u114 Z928 114),Z1810,Z2806⟩,⟨⟨(R u65 Z441 65),Z4031,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1111 85),Z2117,(R u121 Z3137 121)⟩,⟨⟨Z555,Z4166,Z555,Z555⟩,(R (R Z1337 u92 92) u122 122),Z2356,Z3321⟩,⟨Z761,Z1558,Z2474,Z3618⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3922,(R Z164 u36 36),(R Z164 u36 36)⟩,Z971,(R u101 Z1933 101),Z2851⟩,⟨⟨Z474,Z4056,Z474,Z474⟩,(R u85 Z1168 85),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3206 u122 122)⟩,⟨Z593,(R (R Z1392 u92 92) u123 123),Z2377,Z3410⟩,⟨Z783,Z1586,(R (R u114 Z2589 114) u122 122),Z3708⟩⟩,⟨⟨⟨Z288,Z3945,Z288,Z288⟩,(R Z1013 u28 28),(R u101 Z1985 101),Z2886⟩,⟨⟨Z503,(R (R Z4104 u36 36) u100 100),Z503,Z503⟩,Z1213,Z2255,(R Z3259 u123 123)⟩,⟨Z648,Z1504,Z2409,Z3509⟩,⟨Z805,(R (R Z1628 u28 28) u64 64),(R Z2642 u123 123),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,Z883,(R (R (R Z1733 u33 33) u36 36) u50 50),Z2767⟩,⟨⟨Z372,Z3977,Z372,Z372⟩,(R u21 Z1080 21),Z2047,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z539,Z4134,Z539,Z539⟩,(R u121 Z1271 121),Z2329,Z3307⟩,⟨Z718,Z1541,Z2435,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R u65 Z127 65),(R u65 Z127 65)⟩,Z943,(R (R Z1815 u97 97) u100 100),Z2814⟩,⟨⟨(R u65 Z450 65),Z4035,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1130 21),Z2156,(R u121 Z3150 121)⟩,⟨Z560,Z1341,Z2362,Z3327⟩,⟨Z771,Z1562,Z2482,Z3645⟩⟩,⟨⟨⟨Z178,(R (R Z3928 u36 36) u100 100),Z178,Z178⟩,Z981,(R u101 Z1937 101),(R Z2856 u117 117)⟩,⟨⟨Z486,Z4063,Z486,Z486⟩,Z1180,Z2200,Z3211⟩,⟨Z604,(R u85 Z1475 85),Z2383,Z3433⟩,⟨Z787,Z1591,Z2594,Z3722⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3951,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1034,(R u101 Z1995 101),Z2906⟩,⟨⟨Z507,(R (R Z4111 u36 36) u100 100),Z507,Z507⟩,Z1217,Z2262,Z3291⟩,⟨Z663,Z1513,Z2414,Z3515⟩,⟨Z809,(R (R Z1632 u28 28) u64 64),Z2647,Z3817⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
