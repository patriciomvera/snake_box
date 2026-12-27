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
private def s1881794 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1941613) (lf 141838207991812) (lf 141838207991812)) (node (lf 123705863954577) (lf 3195139) (lf 123705863954577) (lf 123705863954577)) (node (lf 1441187619047604256) (lf 3309935) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332555817045) (lf 105565196386356) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 15944596496403) (lf 13577312605488242360368) (lf 15944596496403) (lf 15944596496403)) (node (lf 1450033) (lf 3457321) (lf 1450033) (lf 1450033)) (node (lf 972891882010476680) (lf 3506559) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 69825498701911) (lf 131955623329876) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 47832446984199) (lf 16712007896) (lf 47832446984199) (lf 47832446984199)) (node (lf 170428463505430) (lf 3506497) (lf 170428463505430) (lf 170428463505430)) (node (lf 62128917192781) (lf 126454038577176) (lf 62128917192781) (lf 62128917192781)) (lf 1585320401457250336)) (node (node (lf 103914654638235) (lf 1720444884026638398) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905971869) (lf 3424599) (lf 139100905971869) (lf 139100905971869)) (node (lf 1540282755446259734) (lf 1376296) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 15571148998))) (node (node (node (lf 2483200005) (lf 138554573168844) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331929608) (lf 3350935) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14295867589) (lf 3252619) (lf 14295867589) (lf 14295867589)) (node (lf 53332555702301) (lf 139650057355316) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 99516339658901) (lf 2048210) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 3260715) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241787981) (lf 92368640737296) (lf 6241787981) (lf 6241787981)) (node (lf 52232909938719) (lf 126458870415456) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1253401) (lf 141304224768189) (lf 1253401) (lf 1253401)) (node (lf 1499286) (lf 3227975) (lf 1499286) (lf 1499286)) (node (lf 15101206673) (lf 86871887822876) (lf 15101206673) (lf 15101206673)) (lf 9445746397716005191840)) (node (node (lf 8191210140627843072142) (lf 141304359002361) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956091) (lf 3277149) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564384981) (lf 1736788) (lf 14564384981) (lf 14564384981)) (lf 62129454243881))) (node (node (node (lf 22541666164743) (lf 13503584176538181550126) (lf 22541666164743) (lf 22541666164743)) (node (lf 163831125229612) (lf 3227913) (lf 163831125229612) (lf 163831125229612)) (node (lf 56630687948871) (lf 3473785) (lf 56630687948871) (lf 56630687948871)) (node (lf 139103322218709) (lf 126456051843126) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 116558702772373) (lf 1024085) (lf 116558702772373) (lf 116558702772373)) (node (lf 1482805) (lf 3424567) (lf 1482805) (lf 1482805)) (node (lf 6376005711) (lf 139647641436176) (lf 6376005711) (lf 6376005711)) (node (lf 122609976598687) (lf 138554572243056) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1261025489527668744) (lf 1153060609606779068) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1548349) (lf 3195211) (lf 1548349) (lf 1548349)) (node (lf 14698602707) (lf 100066027552796) (lf 14698602707) (lf 14698602707)) (lf 1900740)) (node (node (lf 35736342732825) (lf 141304358904001) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956063) (lf 3490145) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711950553) (lf 1966192) (lf 16711950553) (lf 16711950553)) (lf 1908967))) (node (node (node (lf 10268844169) (lf 62129856946257) (lf 10268844169) (lf 10268844169)) (node (lf 4094009357) (lf 3473689) (lf 4094009357) (lf 4094009357)) (node (lf 15503909063) (lf 3219847) (lf 15503909063) (lf 15503909063)) (node (lf 1826911) (lf 126456722931776) (lf 1826911) (lf 1826911))) (node (node (lf 47830433718279) (lf 25233924200) (lf 47830433718279) (lf 47830433718279)) (node (lf 12617949332) (lf 3326271) (lf 12617949332) (lf 12617949332)) (node (lf 14966972559) (lf 92369177608216) (lf 14966972559) (lf 14966972559)) (lf 1843297)) (node (node (lf 10604478619) (lf 210015244632158) (lf 10604478619) (lf 10604478619)) (node (lf 35738221912093) (lf 3342667) (lf 35738221912093) (lf 35738221912093)) (node (lf 1761367) (lf 1294366) (lf 1761367) (lf 1761367)) (lf 1612349146718330918)) (node (node (lf 53328528744465) (lf 141304224686273) (lf 53328528744465) (lf 53328528744465)) (node (lf 140200551833759) (lf 3424615) (lf 140200551833759) (lf 140200551833759)) (node (lf 1558297154291458074) (lf 98967321215016) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 2040041)))) (node (node (node (node (lf 872488965) (lf 1639378441399271468) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 3227907) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441187618913386528) (lf 3375473) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332555816989) (lf 116560312827956) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 46730922074131) (lf 13577312604388730732592) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416622121) (lf 3522857) (lf 35737416622121) (lf 35737416622121)) (node (lf 1044953874766004360) (lf 3539327) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 53332690001951) (lf 136353669906516) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 100615985504407) (lf 17114833147) (lf 100615985504407) (lf 100615985504407)) (node (lf 170427993604118) (lf 3522881) (lf 170427993604118) (lf 170427993604118)) (node (lf 62128917192721) (lf 131951596797976) (lf 62128917192721) (lf 62128917192721)) (lf 1585320401323032608)) (node (node (lf 88521357615255) (lf 1153061709118423230) (lf 88521357615255) (lf 88521357615255)) (node (lf 138551351550108) (lf 3490135) (lf 138551351550108) (lf 138551351550108)) (node (lf 999917878962176198) (lf 1474612) (lf 999917878962176198) (lf 999917878962176198)) (lf 15973802182))) (node (node (node (lf 78582687194285503361908741) (lf 1957999) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10920940892388331913224) (lf 3449251) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1745093) (lf 3375481) (lf 1745093) (lf 1745093)) (node (lf 105181121517887267174711324) (lf 105565330604086) (lf 105181121517887267174711324) (lf 105181121517887267174711324))) (node (node (lf 117108525703317) (lf 1024121) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446953) (lf 3309867) (lf 62126769446953) (lf 62126769446953)) (node (lf 7315529805) (lf 100065222246416) (lf 7315529805) (lf 7315529805)) (node (lf 69825364418591) (lf 136354475212896) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1261025489527685140) (lf 141304224653501) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12752183446) (lf 3293511) (lf 12752183446) (lf 12752183446)) (node (lf 16174948497) (lf 1277980) (lf 16174948497) (lf 16174948497)) (lf 9445746396616225063072)) (node (node (lf 1318945) (lf 141304359002353) (lf 1318945) (lf 1318945)) (node (lf 35738356211759) (lf 3318163) (lf 35738356211759) (lf 35738356211759)) (node (lf 16711885015) (lf 1753174) (lf 16711885015) (lf 16711885015)) (lf 66527500754985))) (node (node (node (lf 22541666164741) (lf 131957436235982) (lf 22541666164741) (lf 22541666164741)) (node (lf 7315267629) (lf 3178765) (lf 7315267629) (lf 7315267629)) (node (lf 56630687883271) (lf 3506553) (lf 56630687883271) (lf 56630687883271)) (node (lf 123709890928797) (lf 131953610063926) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 1237015) (lf 1024053) (lf 1237015) (lf 1237015)) (node (lf 1540277) (lf 3522871) (lf 1540277) (lf 1540277)) (node (lf 7449747535) (lf 85772107743256) (lf 7449747535) (lf 7449747535)) (node (lf 140202699514015) (lf 139654083887216) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 119307280507029) (lf 1139548160517701820) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738222026805) (lf 3244363) (lf 35738222026805) (lf 35738222026805)) (node (lf 990910679573217476) (lf 105563585773596) (lf 990910679573217476) (lf 990910679573217476)) (lf 15839592644)) (node (node (lf 53328528777241) (lf 141304224751857) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216672799) (lf 3514795) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272217) (lf 2031736) (lf 15101272217) (lf 15101272217)) (lf 16712016103))) (node (node (node (lf 9887797121270329483268) (lf 62129856716849) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7315365933) (lf 3522841) (lf 7315365933) (lf 7315365933)) (node (lf 127008023109831) (lf 3359103) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332690034775) (lf 131954281152576) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 47832447000599) (lf 140754200363224) (lf 47832447000599) (lf 47832447000599)) (node (lf 12617949332) (lf 3350935) (lf 12617949332) (lf 12617949332)) (node (lf 16040714383) (lf 100065759117336) (lf 16040714383) (lf 16040714383)) (lf 53332690051153)) (node (node (lf 1286173) (lf 210015244632126) (lf 1286173) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 3178833) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 188022797295686) (lf 92369580261406) (lf 188022797295686) (lf 188022797295686)) (lf 13208364209916567142438)) (node (node (lf 53330676293657) (lf 141304224555201) (lf 53330676293657) (lf 53330676293657)) (node (lf 139650863194294) (lf 3309933) (lf 139650863194294) (lf 139650863194294)) (node (lf 14967087323) (lf 100066832859176) (lf 14967087323) (lf 14967087323)) (lf 1908905)))) (node (node (node (node (lf 1409359877) (lf 16980517101) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 3252619) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1153027620231151792) (lf 3457393) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 53332555767885) (lf 126455917625396) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 15944596496389) (lf 9445818464107210014928) (lf 15944596496389) (lf 15944596496389)) (node (lf 62125695688745) (lf 3195179) (lf 62125695688745) (lf 62125695688745)) (node (lf 181425459019852) (lf 86871082516496) (lf 181425459019852) (lf 181425459019852)) (node (lf 69825498701903) (lf 139652204838996) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 118209782210711) (lf 16980599003) (lf 118209782210711) (lf 118209782210711)) (node (lf 1396149973036613654) (lf 3547567) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 12396644407632502292496) (lf 136349643374616) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9445746397716005191888)) (node (node (lf 7010483411371519295630) (lf 1153061708313116862) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 3539287) (lf 1564735) (lf 1564735)) (node (lf 999917878962176150) (lf 1490998) (lf 999917878962176150) (lf 999917878962176150)) (lf 1908841))) (node (node (node (lf 4764803079) (lf 69826572574823) (lf 4764803079) (lf 4764803079)) (node (lf 15570641032) (lf 3522821) (lf 15570641032) (lf 15570641032)) (node (lf 14295867589) (lf 3424633) (lf 14295867589) (lf 14295867589)) (node (lf 139103322218715) (lf 116560447045686) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 117110136316053) (lf 991317) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695639569) (lf 3326251) (lf 62125695639569) (lf 62125695639569)) (node (lf 15906480325) (lf 105562780467216) (lf 15906480325) (lf 15906480325)) (node (lf 123710025195735) (lf 139653010145376) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1261021641035644936) (lf 1153060609606910172) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4228358203) (lf 3342663) (lf 4228358203) (lf 4228358203)) (node (lf 14430150867) (lf 92369446043676) (lf 14430150867) (lf 14430150867)) (lf 15906709701)) (node (node (lf 53328528793629) (lf 141304359002337) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823350956087) (lf 3375457) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272277) (lf 1835104) (lf 15101272277) (lf 15101272277)) (lf 66528037642281))) (node (node (node (lf 22541666230281) (lf 139654084813006) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094009381) (lf 3375385) (lf 4094009381) (lf 4094009381)) (node (lf 1468229558850871302) (lf 3539321) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 139103053717709) (lf 116561118134336) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 47830433718291) (lf 696373) (lf 47830433718291) (lf 47830433718291)) (node (lf 12617949332) (lf 3277117) (lf 12617949332) (lf 12617949332)) (node (lf 14966972615) (lf 86871619387416) (lf 14966972615) (lf 14966972615)) (node (lf 9371954918371161194702) (lf 139654889193596) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 972865490711134344) (lf 1153060608667254972) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738222026781) (lf 3260747) (lf 35738222026781) (lf 35738222026781)) (node (lf 990910679573217428) (lf 116558702215196) (lf 990910679573217428) (lf 990910679573217428)) (lf 1892455)) (node (node (lf 53328528777233) (lf 141304224751841) (lf 53328528777233) (lf 53328528777233)) (node (lf 96114251522628260181950494) (lf 3539297) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16711884953) (lf 2064508) (lf 16711884953) (lf 16711884953)) (lf 16712081641))) (node (node (node (lf 44532435656713) (lf 13577312605488510992464) (lf 44532435656713) (lf 44532435656713)) (node (lf 7449468967) (lf 3522845) (lf 7449468967) (lf 7449468967)) (node (lf 14564237449) (lf 3383707) (lf 14564237449) (lf 14564237449)) (node (lf 69825498701915) (lf 138551351017536) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 47832446984211) (lf 17181909224) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 3375425) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 105563317338136) (lf 1712209) (lf 1712209)) (lf 1585320401457348688)) (node (node (lf 85835946946058649289785356) (lf 210015244501054) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139101174472885) (lf 3211601) (lf 139101174472885) (lf 139101174472885)) (node (lf 188022797295638) (lf 105563719991326) (lf 188022797295638) (lf 188022797295638)) (lf 130857454854342)) (node (node (lf 53330676293649) (lf 141303956250817) (lf 53330676293649) (lf 53330676293649)) (node (lf 1581121) (lf 3211631) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029675162) (lf 126455112319016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16712081641)))) (node (node (node (node (lf 2483101701) (lf 16980484301) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331929636) (lf 3326211) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 178126521466949) (lf 3482023) (lf 178126521466949) (lf 178126521466949)) (node (lf 53332555767837) (lf 131953475846196) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 46730922074117) (lf 2056403) (lf 46730922074117) (lf 46730922074117)) (node (lf 62126769446959) (lf 3244331) (lf 62126769446959) (lf 62126769446959)) (node (lf 14631420108) (lf 1179664) (lf 14631420108) (lf 14631420108)) (node (lf 69825364451415) (lf 136353804124246) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 117658348617879) (lf 2072701) (lf 117658348617879) (lf 117658348617879)) (node (lf 1556663) (lf 3195205) (lf 1556663) (lf 1556663)) (node (lf 12396716465226540220432) (lf 139648178307096) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8302034753247350751392)) (node (node (lf 8191210140627843104918) (lf 1148555359906676926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244535) (lf 3440987) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622509781) (lf 1572928) (lf 123709622509781) (lf 123709622509781)) (lf 66528037642343))) (node (node (node (lf 4764917767) (lf 69826572574767) (lf 4764917767) (lf 4764917767)) (node (lf 385069) (lf 3547567) (lf 385069) (lf 385069)) (node (lf 1630279) (lf 3449251) (lf 1630279) (lf 1630279)) (node (lf 139103053766869) (lf 123157516910646) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 117110136348821) (lf 991285) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446929) (lf 3359031) (lf 62126769446929) (lf 62126769446929)) (node (lf 5436465223) (lf 126453501706256) (lf 5436465223) (lf 5436465223)) (node (lf 122610245099679) (lf 131956831289446) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1261025489527685128) (lf 1153060609606910140) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4228341787) (lf 3162443) (lf 4228341787) (lf 4228341787)) (node (lf 14698586323) (lf 98966515908636) (lf 14698586323) (lf 14698586323)) (lf 1933544)) (node (node (lf 53328528793625) (lf 141304359002305) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823350956079) (lf 3440993) (lf 69823350956079) (lf 69823350956079)) (node (lf 14564368537) (lf 1884262) (lf 14564368537) (lf 14564368537)) (lf 16712016103))) (node (node (node (lf 9739988966106397196292) (lf 1974385) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315234853) (lf 3424537) (lf 7315234853) (lf 7315234853)) (node (lf 14430101703) (lf 3187075) (lf 14430101703) (lf 14430101703)) (node (lf 139103053717661) (lf 123158187999296) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 47830836387863) (lf 2039929) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482900) (lf 3211583) (lf 1482900) (lf 1482900)) (node (lf 16040845519) (lf 1245208) (lf 16040845519) (lf 16040845519)) (lf 8265145767599913156766)) (node (node (lf 1269787) (lf 2089087) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 3293515) (lf 35738221977645) (lf 35738221977645)) (node (lf 990910679573102740) (lf 126454307012636) (lf 990910679573102740) (lf 990910679573102740)) (lf 61029808136231)) (node (node (lf 53330676293661) (lf 141304224751809) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200686117023) (lf 3359079) (lf 140200686117023) (lf 140200686117023)) (node (lf 1794139) (lf 2080894) (lf 1794139) (lf 1794139)) (lf 1974505))) (node (node (node (lf 1220629) (lf 13577312605488510992432) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 3309863) (lf 7449600047) (lf 7449600047)) (node (lf 1044953874766020804) (lf 3441023) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 53332690001999) (lf 139650862661696) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 47832447049751) (lf 17181909208) (lf 47832447049751) (lf 47832447049751)) (node (lf 170428463505446) (lf 3440961) (lf 170428463505446) (lf 170428463505446)) (node (lf 62128917192783) (lf 123155503644696) (lf 62128917192783) (lf 62128917192783)) (lf 1585320401457348640)) (node (node (lf 85837127663781805736280076) (lf 1720444884026638398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 3359063) (lf 139101174472861) (lf 139101174472861)) (node (lf 188022327394326) (lf 126454441230366) (lf 188022327394326) (lf 188022327394326)) (lf 15973810407)) (node (node (lf 88521357598865) (lf 9482770504547611443392) (lf 88521357598865) (lf 88521357598865)) (node (lf 1441187619047702560) (lf 3285391) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1810525) (lf 131952670539816) (lf 1810525) (lf 1810525)) (lf 16712016041)))))
set_option maxRecDepth 65536 in
private def p1881794 : Prog := (q (q (q (q (q (q (q (q (w 0xbbe14b830f05dd 0xaba16fc31d05bd 0xb7c14a42af863a 0xc7c12e43b782ba) (w 0xc6a145c2e10516 0xa2c0ae43b9863a 0xeaa1ddc03f0356 0xcfa0b9c17502e6)) (q (w 0x5ce0b9834502e2 0x374121826f04a1 0xc6c18e82ec8757 0xd160fc8344877b) (w 0xbc21cac16f0729 0x70416082f185e6 0x4260848152877f 0xe32127c243049d))) (q (q (w 0x3b412e438d82de 0xf0e18e82bc8783 0xd3e1a7802d06a9 0xd560bf820104a5) (w 0x9521e2c31d0605 0xb41d243c7840a 0xb41d043a58712 0xbac16b4387870e)) (q (w 0xe8604881250556 0xab604882890559 0xe0a0aac14d02a9 0xa61a780290056) (w 0xc6a1a7c0e10169 0x9a411e43838786 0xc36187830c8787 0xc7417b43c9857e)))) (q (q (q (w 0x5f6122817c85ef 0xc6a155c2ab0121 0x3241b2431b878a 0xf160358102863b) (w 0xb821e5c10b03a1 0xc3c15842e1861e 0x2fe12e80bf063e 0x416983090505)) (q (w 0x6840ad42b1824a 0x3ee07d8068879b 0xb8a143c289050d 0x39412e428985e6) (w 0x2fe07680be85c7 0x70214dc28f0535 0xa0c00042f38286 0xa3c1514283850a))) (q (q (w 0xa3e14782b2850b 0x492151c2a70121 0xc1c18242a785a6 0x1ec03983528567) (w 0xa6418382a085a7 0xa860c381be8533 0xa5a182c03302c1 0x3940624297861e)) (q (w 0xc1e08783cc818b 0x54a133c0f904cd 0x5d412043538216 0x3ce07983ba879f) (w 0x15600c807f00a9 0xc6e12c831b043d 0x73a1ddc1710475 0x87a096c1d1025a))))) (q (q (q (q (w 0x7e412043d18402 0xf56106825887a7 0xb1a1ebc1ef0479 0xc7c13042c78632) (w 0x7660ec82f9061e 0x2130c20b03b9 0xe0c12f4287850e 0xc3e106821e85f3)) (q (w 0x8f2161c2c50585 0x43c13041f583ea 0x5ae0b5824084c3 0x2a000c2810001) (w 0xa94048400b851a 0x24615480908503 0x492146c2cf0249 0xb5409242a585a2))) (q (q (w 0xb3e16b81248553 0x5e2092c2d90249 0xb1414e417985ce 0x2e162800a853b) (w 0x2146c3170519 0xc6414040018632 0xa9618c82a48503 0xb22148c3090521)) (q (w 0xbfc04842c58612 0xaa617f82a88123 0xb3a164c2eb0595 0xaec15c42cb85d6) (w 0xaee1e480fe8573 0x972131c24304c5 0x50409242cf833a 0x9402842d1827e)))) (q (q (q (w 0x70c1aa822285ab 0xb2c17d820285af 0x6760ce81be8407 0xad216cc085010d) (w 0x98a048c0db0122 0x60c0ce40db81ee 0x4260ca8108833b 0xb6a0cac3b904b9)) (q (w 0x58a0a3c147051a 0x9c02842b58232 0x37405940278026 0x8c010818a85b7) (w 0xa9c154828305d2 0x976074825c8047 0xb9e135826f0735 0xb9c1cf82790765))) (q (q (w 0xe7413883b485cf 0x772138c2e70762 0x4cc12c41198232 0x22a099c1a50382) (w 0x8e20d2c0510532 0x32a0eec1030792 0xbe40804045808a 0x2d601780b48533)) (q (w 0xad60b4814d0569 0x962173c20b04b1 0xa82175c1bf077a 0x9d411f42a180ee) (w 0xbee117837885f3 0x7d217fc10b02ad 0x7bc0ef41f584e6 0xc5e0a681528613)))))) (q (q (q (q (q (w 0xd4a0b5c1f902d5 0x5b417f431982da 0x5560b3815486a7 0x12a1aac19104a9) (w 0x3b4145438380f6 0x684150428b8342 0x70410d825e8543 0xb0c17683210202)) (q (w 0x68417282df0512 0x8140e7425f879a 0x5340b481088513 0xbb601682fe8213) (w 0x8f20bec1ad02f9 0x5d411d42ff83f2 0xec60558220873b 0x6fa1d9c1e50471))) (q (q (w 0x5bc17643b58346 0xc5e085831685db 0x8fa0b2c15102c9 0x6440a9423f84d2) (w 0xf2601680b6877b 0x5f21e9c17507a5 0x84a0a8c18d02a2 0x4bc08a417d8276)) (q (w 0xf660d0815c8427 0xc5a1edc01500a1 0x2ea1eec16d0322 0x284082402d805a) (w 0x80406882528143 0x70c11181dd02fe 0x2ee057814300fa 0x416105819904c9)))) (q (q (q (w 0x2fa1efc19907a9 0x1bc1da40bf8342 0xa2e14583d8876b 0xc5a0c5c1290315) (w 0x7cc1e7431782d2 0x6040c2812487c3 0xd3e017834e87c7 0xac21dbc3b70095)) (q (w 0x56c01a81118222 0xf406142b182ba 0x27604e8210807b 0xef2061c1ab02b9) (w 0x24c10141ab82ce 0x962049c21d0442 0xdc06143e5834e 0xdc0d4815c8187))) (q (q (w 0x6a61668114806f 0x4a60e08129037d 0xba20bdc17b036d 0x4620c5c18b0552) (w 0xec1db411983e2 0xa9c1628114836f 0x13614d804c8553 0x222162c1f90775)) (q (w 0xa1c0d442e98106 0x32c08783048353 0x43c0ad40cb83c6 0x4040ca82bc83c7) (w 0x6ae0a681aa832b 0x106089804102bd 0x56a182c07b0201 0x540a243bb825e))))) (q (q (q (q (w 0x86610c8258802b 0xa1a12cc17f062d 0xa8a1f3c0350072 0xee41ea42918522) (w 0xfa611c830b0547 0xfae07780e90555 0xf8a141c0070505 0xaec11c43e3827e)) (q (w 0xa1c089815e8577 0x24045428787ce 0x7dc0e94005800a 0xeb21f6c2050013) (w 0x9b41cb43ad84f6 0xeb41cf439784de 0x20c0ed4397872e 0xe7e055822283b7))) (q (q (w 0x88a16cc09505b1 0x29610e8211014a 0xaaa075c0eb0555 0x1a2069c0d301ae) (w 0x11c064406982fa 0x35e03e82f2808f 0xd8a0bec20f043d 0xc405b4223816e)) (q (w 0xeb6116837285e7 0x96e12d820b03bd 0x5f2026c04d05c9 0x44c088417d814e) (w 0x1f405781008223 0x1f60a1807d077e 0x77a057c0e701d5 0x4ec07d40e785ce)))) (q (q (q (w 0xf6a075c215026e 0x3ee177807980f2 0x572089c27705fd 0x44c1b3404d809a) (w 0x7941444113875a 0xdf40f683ae8277 0x7b409d837083bf 0x70407d83268277)) (q (w 0x89207dc13d0296 0x80418d41e58416 0x44026421584aa 0xc241c8404d8072) (w 0x6da12ac20b041a 0xf9c1f141b780f6 0x12c01381bf0382 0xafc160829705e2))) (q (q (w 0x8d611a836284ef 0xc0c00982df0561 0x26c04a821f034a 0x29c06941a58122) (w 0xa5e13a83d68513 0x3e4021806904cd 0x97c13082988087 0x79c18740698342)) (q (w 0x9860f582e884bf 0xdda098c1310775 0x302158c1ef0786 0xa5413182af01ca) (w 0x5c417c40c18332 0xc74029804682e3 0x31c07c80bd0446 0x5641bb80b1047e))))))) (q (q (q (q (q (q (w 0x3041c14047846a 0x9a408983a9036e 0xabc06240538076 0xe0c0cc829504c6) (w 0xdb401d8113036e 0x14e02982690106 0xd1402982690589 0xddc1b083c306ca)) (q (w 0x8fa023c2b1008e 0x11e1bb804702ea 0xf340e0812f0351 0xa6c17082f1004e) (w 0x684191831f0642 0xedc01980c8804f 0x14e08981a100f6 0x14e02983d3066d))) (q (q (w 0x11c029817106d9 0xd401380e680a7 0x68403d804d076e 0xa5c1f0838f0676) (w 0x9e08981d503e6 0x5fc07d81e505d5 0x3841398205078e 0x3a407781a4817b)) (q (w 0xa6408181850302 0x2ac106827705d6 0x16c05e839303d2 0x68403d804d048e) (w 0xcaa026c0b10226 0x9cc10282250296 0x95414d839300f2 0xa8417582f50416)))) (q (q (q (w 0x7e40268351030e 0x684013839100f6 0xf4c19d40278226 0x5c41c74027804e) (w 0xa2c1b64027804e 0x9c0b881130076 0x1ac0558068809b 0xc240fa80eb0686)) (q (w 0xa2c019803f066a 0x7cc14b83e1067e 0x44c076825701fa 0x1a60b9823a807f) (w 0xe741a08083017e 0xfc089827303fa 0x11c0298027009a 0x6840ec40bd846a))) (q (q (w 0x1a405fc20d03d2 0xe741a083430106 0x2f40fc811301da 0x14c013804d007e) (w 0xcba034c235008e 0x1f40ba803300aa 0xebc1af81a10516 0x15607683a90682)) (q (w 0xf3c1a180bf067d 0x9d407980550106 0xfc05e81f900d2 0x134089802701da) (w 0xd8411a804700a6 0x92c08e81d2804f 0x8f412080b3011a 0xdcc013823503fe))))) (q (q (q (q (w 0xfe038804a804f 0x2c4013801f0445 0x83c14c401f846a 0x79c0f5837e804f) (w 0x13609d8360808f 0xaaa00fc22d003d 0x56a013c3eb004e 0x572029c2c90426)) (q (w 0xf2a01cc0530072 0x1a61d1805583e2 0xd8a03ec1ef0795 0x8bc1c0408d845e) (w 0x3fc1448100817b 0x2a41f540bf87d6 0x35406c82aa8183 0x3fc0608102818b))) (q (q (w 0x31e0d381788183 0x2fc060808f01a5 0x32a05fc1a100a6 0xb7c1dc82e305ce) (w 0x32e08681268193 0x1a2069c07b0575 0x3540134069845e 0x9e06080ab01b2)) (q (w 0x1a2070c09f07a1 0xda2034c07d003e 0xd8c034807d803e 0x80409e839e80d3) (w 0x322073c24d0396 0x42c00440c98342 0x4e40da4009840a 0x54a032c06700ca)))) (q (q (q (w 0xeac0464067844e 0x89c1de40e98322 0x6441aa8251039a 0xed4036833281d7) (w 0x6240e140f3837e 0x28e051810081f3 0xd2207dc02507cd 0x3ce079833500e6)) (q (w 0x43619b80730695 0x28a03cc0fb00f1 0x7dc0e740a381de 0x78c09040ef840a) (w 0xb2a07dc16f0032 0x40c060821b07ca 0x44e04f821e8183 0xb2a08ec2030742))) (q (q (w 0x9e0948027033a 0x14c048829f05b1 0xd9a048c00f017e 0x87a05fc08d01ba) (w 0x3dc132820b0142 0x3de00c81208143 0x3cc09a810b02de 0x1d40ac817b064a)) (q (w 0x6640de813d00da 0x6cc09340f382fe 0x2841ac40f381e6 0x81c100806d01e6) (w 0x9440c78197049e 0x9440cb834b0486 0x3bc1b840a18486 0x68c06d835881e7)))))) (q (q (q (q (q (w 0xc4c17881bf0332 0x90c128817f0472 0x2fc1b080f303da 0xacc05040db86ce) (w 0x8e4189831105e2 0x2fc1b080f303da 0x2861bb836701b6 0x1a206dc10b01f5)) (q (w 0xee41ea836f0166 0x3cc0f682390616 0x2fc05081a106c2 0x19e03382508143) (w 0xcac00c83070241 0x5fc0de813d0286 0x7c1c6810b00ce 0x2cc1b140bf8342))) (q (q (w 0x70409e80da81f7 0x2ac0f681dc825f 0x3440508361026b 0xd3c17d413981e6) (w 0xd3c1a5413b869a 0x28409c8077011a 0x11c02a81de8273 0x87c08281be8297)) (q (w 0x93c128820102fe 0x2ac07283770486 0x2ac18a82c30202 0xc4c17883110566) (w 0x90c1bb41058472 0x65c1a5415384a2 0x41403b815302e7 0x3cc09c80a106c2)))) (q (q (q (w 0x4140f68360820b 0xe4062410581e6 0x5f41a783d5069a 0x8641bc83390182) (w 0x704117812f027e 0xb7c18a82c30252 0xc44159830b0772 0xc4c17880d70652)) (q (w 0x4ea01cc1a10472 0xe60a5803900ee 0x97c0ae809102b5 0x3b409f8219004e) (w 0x4d405181950382 0xa1416180ab048e 0xacc18982f1062a 0xee412e82df0622))) (q (q (w 0x6840f682390616 0x2fc064836e804f 0x1541a0409185be 0x85410683c10122) (w 0xbc4055830b0772 0x6840f682390626 0x1dc0b9802700f6 0x3cc0828039004e)) (q (w 0xdb407780a10272 0x3fc05480ae804f 0x38412940398206 0x77418280d1018a) (w 0xc02e409180ee 0xa7414d802500a2 0xb2c0a082d68007 0x1dc0ee809101a2))))) (q (q (q (q (w 0x17c001801a804b 0x50407c401b819e 0xf6403c814680a3 0x4a40e08133024a) (w 0x1760d08073033a 0x9bc1c480dd0059 0x1741a1402d8342 0x6240de405d84e2)) (q (w 0x4c16a405f8282 0xc2c1dc813280e7 0x9203cc31305e2 0xc54161817f0306) (w 0xc44159831305e2 0x36c19840258472 0x28e06d832c8143 0x56c0ae800f0551))) (q (q (w 0x9bc05083e9015f 0xdc40a1813f0146 0x6fc0e08183027a 0xc4c178830b05be) (w 0x23c10140a18472 0xb2051c0a50422 0xbb405e402d845e 0x70c0bf802d014b)) (q (w 0x28411c831305e2 0x2fe1378376805b 0xf41308283010d 0x76c02080830436) (w 0x484021810f0716 0x90c085801900fe 0x9fc1ca835d065a 0xb409e8143017e)))) (q (q (q (w 0xa3c0dc823703aa 0xbdc16f8315050a 0x9c40d181990616 0x91c00f82390342) (w 0x2840cf819b054e 0xf60518092805b 0x42c00c81f10245 0x2fc1ca832d0732)) (q (w 0xb401e813d0286 0x66c13882a505fa 0xacc05081a1033e 0x91c00f82390622) (w 0x1cc08880ae805b 0x56c0ae8337006a 0xc2c16f83150536 0xc4c17881bf0306))) (q (q (w 0x70402e813f0472 0xb7c18a829b048e 0xc4c178830b0772 0x6a201ec02d0472) (w 0x13c0108011050e 0xb7c1f3815f0096 0xc5414d80730616 0x67c0cd8337024a)) (q (w 0x4611c802d007a 0xd5a010c0bf06cd 0x47c0ab81f10056 0x222016c10b02de) (w 0xec1f380850026 0xb3401680550682 0x86c0298115053e 0x43c007837107aa)))))))) (q (q (q (q (q (q (w 0xf940ad815d013e 0x8403c818b059e 0x6fc0e0817f027a 0xc54142801f048e) (w 0xbc418583b905be 0x2400882390626 0x460dc802706c2 0x2fa010c1a10041)) (q (w 0x84008402d8342 0x4a2008c1b9004e 0xc4c17880110042 0x1340dc80270472) (w 0x8611783868023 0xe6a01ec27906e1 0x6e4013803d0012 0x39402b80648083))) (q (q (w 0x2bc0bb82cf018e 0x6e40ac81bd027e 0xe12019c15d0066 0x7440f88043845e) (w 0xc92025c10b05da 0x6f4019813d01ee 0x43c151804b02fe 0x2fc085816f02b6)) (q (w 0xee4186806b00be 0xb7c020831305e2 0x9c13782390616 0x4403680750372) (w 0xb60dc8027005a 0x42c0ab822f0051 0xb400f817302de 0x684151402986ce)))) (q (q (q (w 0xce02d810c805b 0xf60dc803d004d 0x1060dc80bf004d 0xb405a80690085) (w 0xf4020834b01be 0x8e418580290066 0xd3c05e402d8022 0xa4016833d05a6)) (q (w 0xdc2008c04d0022 0x60c0df402984d6 0x80c089402d8336 0x36406a82ad0067) (w 0x4d4168813f0202 0xacc18a82c30156 0xbc409481c10622 0xdc201ec2390626))) (q (q (w 0x48400c83270286 0x7440ad81f7021e 0xc2c16f81c1027a 0x5bc085831305e2) (w 0x6e401480268033 0x3f41f6827e8053 0xcc06240418216 0xb2c080803381b2)) (q (w 0xd84021c0ab026a 0x67c020802900a2 0x8dc123802d0032 0xb0c00881b9004e) (w 0xacc18982f1062a 0xd2a00cc2390622 0x5bc08581570056 0x6600c81730053))))) (q (q (q (q (w 0xae08583ed06e1 0x13c0b0800d0045 0x33c00183e7007e 0x2a406283a101a6) (w 0xb441658091014e 0xa6c16182470672 0xb418882b3062a 0x5fc18582df00a2)) (q (w 0xbc40e0813f037e 0x91c01e82390626 0x8e418982f1005a 0x31401c837a8007) (w 0x9410580a704ce 0xb0c12381c30126 0x90c18882b3062a 0xc4c17880510596))) (q (q (w 0x6c069400d8472 0x29c05480c50742 0xa4c1658315053a 0xc4c1788051051a) (w 0xcc182401b8472 0x340dd801b03ba 0x91c19c835b0596 0x2ec02883150586)) (q (w 0xacc18982f10486 0x10c0cc82390622 0x90c001819f0346 0xac10b805104fe) (w 0x9c11b8247005a 0xb0c00880fd0372 0xacc18982f1062a 0xe00c82390622)))) (q (q (q (w 0x1c04a8291002d 0xd040eb8089010e 0x14005400780aa 0x41c04c80950026) (w 0xadc16382810002 0xdc01a803b01ea 0x3c10f809f000e 0x94c0ae815b0402)) (q (w 0x4040c580d1019a 0x90c1b080ab026a 0x50c09f827f04ae 0x4a40bf802b042e) (w 0x7c12381bf0382 0x3f40dc8027046e 0xc5414282c30022 0xc4c178830b05be))) (q (q (w 0x6411c83110566 0x20c04e40018006 0xc0407a8087043e 0x23c04a809b0572) (w 0x33408e82d10596 0x34412182d70282 0x2ac09a827f0202 0x68c1b0802b042e)) (q (w 0x40d0819f0336 0x6e40138237048e 0xa14161801101fa 0xacc18982f1062a) (w 0xa2000c2390622 0x5cc008800100ee 0xcdc008800100ee 0x134008800100f6)))))) (q (q (q (q (q (w 0xe1e4808c8003 0x4002c1fb0795 0x40c00e808a8003 0xb7404d8097028a) (w 0x4ac09882a50406 0xacc1f2825f0762 0xb0c14282df0772 0x8e418a830b0622)) (q (w 0x22a003c20d0156 0xa9404b82dd002a 0x88409581310406 0xb7c18a828504be) (w 0x8341f283110566 0x2e11c830b0772 0xd9a006c00106d9 0xf7c0e2400f81d2))) (q (q (w 0xee4159821d027a 0x83411c830b0622 0x934100800f06ee 0xc64113816d008e) (w 0xcf2007c3710322 0x644007827b014a 0x71c0cc82a28023 0x2b419681490102)) (q (w 0xe6c061800b06ba 0xb7c007827b072e 0x91c00882390616 0x6440b680470002) (w 0x2ac1e280e6801f 0xc4416182b306e2 0x19c0688239062a 0x89c0b6810b008e)))) (q (q (q (w 0x3400781910632 0xd0a008c00906c2 0xd1a009c3530042 0x4c1178007074a) (w 0x11c000801f048e 0x1e007819106a6 0xdc4055800b06ed 0x3c008826d000e)) (q (w 0x91c0238361001a 0x61b780090002 0x2003c2db06c5 0x162000c055000a) (w 0x16128806300c2 0x592004c18d0631 0x7241228151000a 0x53c0044005831a))) (q (q (w 0xe9a005c3a30013 0xb14005801f000a 0x241b44005845a 0x403e4005800a) (w 0x160d680048003 0xdca004c02f02a9 0x8a2005c33707a6 0x8ac1ba400d829a)) (q (w 0x461b58001001f 0xda2009c2430019 0xc1b44015845a 0xe19b800b045a) (w 0x2e0d781b1024d 0x5e0e7812d0411 0x3c41b2804506b1 0xdca00cc0e501da))))) (q (q (q (q (w 0x4dc15a401b8456 0x964175401d8232 0x664005835900de 0x741b7820d0006) (w 0x5a4084811702c6 0xdac0098377029a 0x63c18b400b8002 0xdac084800b024e)) (q (w 0xdcc00a83730002 0x5a005c373001e 0x85c123800f83f2 0x5ac1b540158016) (w 0x7e41e58369003e 0x2e005801506ea 0x3ec05b802f01c5 0x85c007401586c6))) (q (q (w 0x3e005836d02e2 0x5e05c83dd0061 0x4c1bb80190575 0x3441b9800106d6) (w 0xdb40f3801705e6 0x124000836b0016 0xc038800f06e6 0x12417940178696)) (q (w 0xecc12d401d8006 0xaf415f83b9061a 0x4c1bb801901fe 0xd2c0018071003a) (w 0x3c1b9800106d6 0x32c08d81e08027 0x59c0d5800501d6 0x4c06880b90062)))) (q (q (q (w 0xc024801706de 0x41b5800b06da 0xd9a002c00f06e6 0x160588005000e) (w 0xbcc000800d06d5 0xc02480b30492 0x60078373000a 0x41ba800f0035)) (q (w 0xda400783ac8003 0xc0c980088007 0x44000800b06da 0xdcc046800f06e6) (w 0xe1b88001801e 0x61ba800101e5 0x8cc00040058456 0x261188000800f))) (w 0xda417f827d0029 0x412380030012 0x2800706e6 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1881794 : (runProg 5 (evenMask 217) (s1881794,get4 s1881794 0) p1881794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h92 h100 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u36 := (R u100 Z1818 100)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1881794 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2753,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z812,Z3319,Z812,Z812⟩,⟨(R (R Z1631 u28 28) u64 64),Z3824,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2330,Z4035,Z2330,Z2330⟩⟩,⟨⟨Z460,(R Z2884 u64 64),Z460,Z460⟩,⟨Z1182,Z3512,Z1182,Z1182⟩,⟨(R u100 Z1866 100),Z3885,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2388,Z4120,Z2388,Z2388⟩⟩,⟨⟨Z532,(R (R (R Z3102 u92 92) u122 122) u123 123),Z532,Z532⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z3618,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2025,Z3933,Z2025,Z2025⟩,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z700,(R (R Z3237 u59 59) u61 61),Z700,Z700⟩,⟨Z1545,Z3719,Z1545,Z1545⟩,⟨(R (R Z2195 u44 44) u59 59),(R u81 Z3982 81),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R (R (R Z2644 u83 83) u113 113) u123 123)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2803 u86 86) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1014 u28 28),Z3328,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u100 Z1749 100),Z3854,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2344,Z4049,Z2344,Z2344⟩⟩,⟨⟨Z497,(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),Z497,Z497⟩,⟨Z1197,Z3522,Z1197,Z1197⟩,⟨(R u37 Z1907 37),Z3900,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2395,Z4134,Z2395,Z2395⟩⟩,⟨⟨Z565,Z3188,Z565,Z565⟩,⟨(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123),Z3645,(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123),(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123)⟩,⟨(R u100 Z2055 100),Z3940,(R u100 Z2055 100),(R u100 Z2055 100)⟩,Z2484⟩,⟨⟨Z775,Z3291,Z775,Z775⟩,⟨Z1557,Z3746,Z1557,Z1557⟩,⟨(R u100 Z2251 100),(R u81 Z3996 81),(R u100 Z2251 100),(R u100 Z2251 100)⟩,Z2654⟩⟩,⟨⟨⟨Z149,(R Z2832 u53 53),Z149,Z149⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3353,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1782,Z3862,Z1782,Z1782⟩,⟨Z2367,Z4058,Z2367,Z2367⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u58 (R u57 Z2952 57) 58),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1288,Z3575,Z1288,Z1288⟩,⟨(R u37 Z1960 37),Z3917,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2426,Z4163,Z2426,Z2426⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z3207 u122 122),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1500,Z3663,Z1500,Z1500⟩,⟨(R u121 Z2102 121),Z3945,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R u114 (R (R Z2591 u82 82) u113 113) 114) u122 122)⟩,⟨⟨Z789,Z3299,Z789,Z789⟩,⟨Z1563,Z3762,Z1563,Z1563⟩,⟨(R u100 Z2266 100),(R u81 Z4010 81),(R u100 Z2266 100),(R u100 Z2266 100)⟩,(R u114 (R u100 Z2676 100) 114)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z2862,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u21 Z1084 21),Z3436,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R u100 Z1799 100),Z3868,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2382,Z4072,Z2382,Z2382⟩⟩,⟨⟨Z521,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z521,Z521⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3612,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u101 Z1999 101),Z3922,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2435⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨Z1514,Z3670,Z1514,Z1514⟩,⟨Z2170,(R u81 Z3962 81),Z2170,Z2170⟩,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z795,Z3305,Z795,Z795⟩,⟨Z1598,Z3787,Z1598,Z1598⟩,⟨(R (R Z2299 u41 41) u61 61),Z4017,(R (R Z2299 u41 41) u61 61),(R (R Z2299 u41 41) u61 61)⟩,(R u114 (R u100 Z2687 100) 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z2778 u50 50) u53 53),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z945,Z3321,Z945,Z945⟩,⟨(R (R Z1632 u28 28) u64 64),Z3826,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2333,Z4039,Z2333,Z2333⟩⟩,⟨⟨Z463,(R Z2885 u64 64),Z463,Z463⟩,⟨Z1187,Z3515,Z1187,Z1187⟩,⟨(R u100 Z1870 100),Z3886,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2389,Z4121,Z2389,Z2389⟩⟩,⟨⟨Z544,(R u121 Z3132 121),Z544,Z544⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z3619,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2031,Z3936,Z2031,Z2031⟩,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z751,(R Z3260 u123 123),Z751,Z751⟩,⟨(R (R Z1550 u86 86) u93 93),Z3722,(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,⟨(R Z2217 u123 123),(R u81 Z3984 81),(R Z2217 u123 123),(R Z2217 u123 123)⟩,(R (R (R Z2646 u83 83) u113 113) u123 123)⟩⟩,⟨⟨⟨Z61,Z2806,Z61,Z61⟩,⟨(R Z1015 u28 28),Z3333,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u114 (R u100 Z1752 100) 114),Z3858,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,⟨Z2354,Z4050,Z2354,Z2354⟩⟩,⟨⟨Z498,(R u58 (R u57 Z2947 57) 58),Z498,Z498⟩,⟨Z1200,Z3524,Z1200,Z1200⟩,⟨(R u37 Z1908 37),Z3902,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2401,Z4138,Z2401,Z2401⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3199,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),Z3649,(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩,⟨(R u100 Z2056 100),(R u81 Z3942 81),(R u100 Z2056 100),(R u100 Z2056 100)⟩,Z2487⟩,⟨⟨Z777,Z3292,Z777,Z777⟩,⟨Z1558,Z3756,Z1558,Z1558⟩,⟨(R u100 Z2257 100),(R u81 Z3998 81),(R u100 Z2257 100),(R u100 Z2257 100)⟩,Z2656⟩⟩,⟨⟨⟨Z155,(R (R Z2855 u87 87) u117 117),Z155,Z155⟩,⟨(R u21 Z1080 21),Z3372,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1785,Z3863,Z1785,Z1785⟩,⟨Z2368,Z4061,Z2368,Z2368⟩⟩,⟨⟨Z512,(R u58 (R u57 Z2953 57) 58),Z512,Z512⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z3579,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u37 Z1961 37),Z3918,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2428,Z4164,Z2428,Z2428⟩⟩,⟨⟨Z595,(R Z3209 u122 122),Z595,Z595⟩,⟨Z1501,Z3665,Z1501,Z1501⟩,⟨(R Z2164 u122 122),Z3946,(R Z2164 u122 122),(R Z2164 u122 122)⟩,(R (R u114 (R Z2593 u82 82) 114) u122 122)⟩,⟨⟨Z790,Z3301,Z790,Z790⟩,⟨Z1572,Z3763,Z1572,Z1572⟩,⟨(R u100 Z2267 100),(R u81 Z4012 81),(R u100 Z2267 100),(R u100 Z2267 100)⟩,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z2869,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u21 Z1085 21),Z3439,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1808,Z3880,Z1808,Z1808⟩,⟨Z2383,Z4075,Z2383,Z2383⟩⟩,⟨⟨Z522,(R (R Z3099 u122 122) u123 123),Z522,Z522⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z3613,(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R u101 Z2000 101),Z3924,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2437⟩,⟨⟨Z671,(R (R (R Z3233 u59 59) u61 61) u64 64),Z671,Z671⟩,⟨Z1525,Z3689,Z1525,Z1525⟩,⟨(R (R (R Z2191 u41 41) u44 44) u59 59),Z3963,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59)⟩,(R Z2619 u59 59)⟩,⟨⟨Z796,Z3306,Z796,Z796⟩,⟨(R (R Z1601 u87 87) u93 93),Z3816,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u101 Z2304 101),Z4018,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u114 (R u100 Z2689 100) 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u114 Z2790 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z962 u17 17),Z3322,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1654 u92 92),Z3829,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2340,Z4043,Z2340,Z2340⟩⟩,⟨⟨Z470,Z2906,Z470,Z470⟩,⟨Z1189,Z3519,Z1189,Z1189⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨Z2390,Z4123,Z2390,Z2390⟩⟩,⟨⟨Z557,(R u121 Z3137 121),Z557,Z557⟩,⟨(R (R Z1366 u28 28) u59 59),Z3620,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R Z2033 u36 36),Z3937,(R Z2033 u36 36),(R Z2033 u36 36)⟩,Z2482⟩,⟨⟨Z771,(R Z3262 u123 123),Z771,Z771⟩,⟨Z1553,Z3724,Z1553,Z1553⟩,⟨(R Z2219 u123 123),(R u81 Z3986 81),(R Z2219 u123 123),(R Z2219 u123 123)⟩,Z2647⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),Z3338,(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R u114 Z1755 114),Z3860,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2358,Z4054,Z2358,Z2358⟩⟩,⟨⟨Z501,(R u58 (R u57 Z2949 57) 58),Z501,Z501⟩,⟨Z1201,Z3525,Z1201,Z1201⟩,⟨(R u101 Z1937 101),Z3903,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2409,Z4140,Z2409,Z2409⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z3205 u122 122),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1449 21),Z3651,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u121 Z2093 121),Z3943,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u114 Z2579 114)⟩,⟨⟨Z781,Z3293,Z781,Z781⟩,⟨Z1560,Z3758,Z1560,Z1560⟩,⟨(R u100 Z2260 100),(R u81 Z4000 81),(R u100 Z2260 100),(R u100 Z2260 100)⟩,Z2665⟩⟩,⟨⟨⟨Z158,(R (R Z2856 u87 87) u117 117),Z158,Z158⟩,⟨(R u21 Z1081 21),Z3432,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R (R Z1788 u33 33) u36 36),Z3864,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2372,Z4068,Z2372,Z2372⟩⟩,⟨⟨Z516,(R u58 (R u57 Z2956 57) 58),Z516,Z516⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3602,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1995 101),Z3919,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2429,Z4167,Z2429,Z2429⟩⟩,⟨⟨(R Z616 u92 92),(R Z3210 u122 122),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1503,Z3666,Z1503,Z1503⟩,⟨(R Z2166 u122 122),Z3950,(R Z2166 u122 122),(R Z2166 u122 122)⟩,Z2594⟩,⟨⟨Z792,Z3302,Z792,Z792⟩,⟨Z1579,Z3764,Z1579,Z1579⟩,⟨(R u100 Z2269 100),(R u81 Z4014 81),(R u100 Z2269 100),(R u100 Z2269 100)⟩,(R u114 Z2684 114)⟩⟩,⟨⟨⟨Z371,(R Z2880 u64 64),Z371,Z371⟩,⟨(R u21 Z1142 21),Z3458,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u100 Z1859 100),Z3881,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2385,Z4077,Z2385,Z2385⟩⟩,⟨⟨Z528,(R (R (R Z3100 u92 92) u122 122) u123 123),Z528,Z528⟩,⟨Z1341,Z3614,Z1341,Z1341⟩,⟨Z2011,Z3925,Z2011,Z2011⟩,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z692,(R (R (R Z3234 u59 59) u61 61) u64 64),Z692,Z692⟩,⟨Z1539,Z3690,Z1539,Z1539⟩,⟨(R (R (R Z2193 u41 41) u44 44) u59 59),Z3966,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59)⟩,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z797,Z3308,Z797,Z797⟩,⟨Z1606,Z3820,Z1606,Z1606⟩,⟨Z2325,Z4027,Z2325,Z2325⟩,(R u100 Z2690 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u114 Z2796 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1011 u28 28),Z3327,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u50 50),Z3830,(R (R (R Z1733 u33 33) u36 36) u50 50),(R (R (R Z1733 u33 33) u36 36) u50 50)⟩,⟨Z2342,Z4046,Z2342,Z2342⟩⟩,⟨⟨Z474,(R u121 Z2940 121),Z474,Z474⟩,⟨Z1191,Z3521,Z1191,Z1191⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u81 Z3899 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨Z2394,Z4130,Z2394,Z2394⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3158,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),Z3633,(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123)⟩,⟨(R Z2034 u36 36),Z3939,(R Z2034 u36 36),(R Z2034 u36 36)⟩,Z2483⟩,⟨⟨Z773,(R Z3263 u123 123),Z773,Z773⟩,⟨Z1554,Z3737,Z1554,Z1554⟩,⟨Z2250,(R u81 Z3988 81),Z2250,Z2250⟩,Z2652⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2815,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1044 21),Z3339,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1765,Z3861,Z1765,Z1765⟩,⟨Z2361,Z4056,Z2361,Z2361⟩⟩,⟨⟨Z504,(R u58 (R u57 Z2950 57) 58),Z504,Z504⟩,⟨Z1202,Z3572,Z1202,Z1202⟩,⟨(R u37 Z1959 37),Z3911,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2421,Z4150,Z2421,Z2421⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z3206 u122 122),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1461 21),Z3661,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u121 Z2096 121),Z3944,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R u114 (R (R Z2589 u82 82) u113 113) 114) u122 122)⟩,⟨⟨Z784,Z3294,Z784,Z784⟩,⟨Z1562,Z3760,Z1562,Z1562⟩,⟨(R u100 Z2264 100),(R u81 Z4004 81),(R u100 Z2264 100),(R u100 Z2264 100)⟩,(R u114 Z2675 114)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2859,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u21 Z1083 21),Z3434,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u100 Z1796 100),Z3866,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2374,Z4070,Z2374,Z2374⟩⟩,⟨⟨Z519,Z3052,Z519,Z519⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),Z3608,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1998 101),(R u81 Z3921 81),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2430⟩,⟨⟨Z618,Z3211,Z618,Z618⟩,⟨Z1511,Z3668,Z1511,Z1511⟩,⟨(R Z2169 u122 122),Z3954,(R Z2169 u122 122),(R Z2169 u122 122)⟩,Z2613⟩,⟨⟨Z793,Z3303,Z793,Z793⟩,⟨Z1589,Z3784,Z1589,Z1589⟩,⟨Z2276,(R u81 Z4016 81),Z2276,Z2276⟩,(R u114 (R u100 Z2685 100) 114)⟩⟩,⟨⟨⟨Z459,(R Z2881 u64 64),Z459,Z459⟩,⟨(R u21 Z1144 21),Z3505,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u100 Z1865 100),Z3883,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2387,Z4078,Z2387,Z2387⟩⟩,⟨⟨Z531,(R (R (R Z3101 u92 92) u122 122) u123 123),Z531,Z531⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z3616,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2019,Z3931,Z2019,Z2019⟩,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z695,(R (R Z3236 u59 59) u64 64),Z695,Z695⟩,⟨Z1542,Z3716,Z1542,Z1542⟩,⟨(R (R (R Z2194 u41 41) u44 44) u59 59),Z3974,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59)⟩,(R (R (R Z2642 u83 83) u113 113) u123 123)⟩,⟨⟨Z808,Z3315,Z808,Z808⟩,⟨(R (R Z1629 u28 28) u64 64),Z3823,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2329,Z4030,Z2329,Z2329⟩,(R u100 Z2693 100)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1881794 ok1881794)
