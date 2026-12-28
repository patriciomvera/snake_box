import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2570154 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443416757) (lf 57349) (lf 57349)) (node (lf 123705863954589) (lf 131952670539816) (lf 123705863954589) (lf 123705863954589)) (lf 46734412161093) (lf 53332555767837)) (node (node (lf 84122371432581) (lf 17249050849) (lf 84122371432581) (lf 84122371432581)) (node (lf 468400752277372936) (lf 15033262176) (lf 468400752277372936) (lf 468400752277372936)) (lf 119310502125705) (lf 1153045214564909264)) (node (node (lf 3025491222364862709779) (lf 3195211) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62125695672361) (lf 62128917192783) (lf 108807456308923179341512744)) (node (node (lf 10404369013426366930962) (lf 15033630816) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16845856923) (lf 52232641470535) (lf 132507192058031))) (node (node (node (lf 1089541) (lf 114248139091603012690067514) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 1597622) (lf 319523) (lf 319523)) (lf 125908377247941) (lf 53332690001951)) (node (node (lf 112709673787525) (lf 3211535) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417379) (lf 139653412798566) (lf 1417379) (lf 1417379)) (lf 1695939) (lf 468429893160960036)) (node (node (lf 117108257235091) (lf 3195235) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 132505178595529) (lf 909419)) (node (node (lf 51129505521685) (lf 116558702215196) (lf 51129505521685) (lf 51129505521685)) (lf 12684992669) (lf 1777753) (lf 62129722499121))) (node (node (node (lf 13221666949) (lf 563017030879117372) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130181) (lf 15033172035) (lf 125905424130181) (lf 125905424130181)) (lf 56630687948871) (lf 123710025195679)) (node (node (lf 113810124972175) (lf 3309863) (lf 113810124972175) (lf 113810124972175)) (lf 12684992677) (lf 3984911095072614285324) (lf 495453140528414758)) (node (node (lf 47830836371475) (lf 3162491) (lf 47830836371475) (lf 47830836371475)) (lf 9002857884217955877012) (lf 8855378520966094717072) (lf 68726792233005)) (node (node (lf 34636831121435) (lf 125354929586206) (lf 34636831121435) (lf 34636831121435)) (lf 17114325175) (lf 119311441666201) (lf 9445818464106941382832))) (node (node (node (lf 11208351879) (lf 141304358756543) (lf 11208351879) (lf 11208351879)) (node (lf 127004935774343) (lf 136352864600136) (lf 127004935774343) (lf 127004935774343)) (lf 1646665) (lf 9371954918371161129118)) (node (node (lf 2951623176328392572936) (lf 3211583) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4058562945784431820814) (lf 6375989263) (lf 66528037642343)) (node (node (lf 118208171532423) (lf 9664552976) (lf 118208171532423) (lf 118208171532423)) (lf 1384601) (lf 51132995624981) (lf 8855504637150434525356)) (node (node (lf 122606218076303) (lf 1335403) (lf 122606218076303) (lf 122606218076303)) (lf 1548449) (lf 6376087635) (lf 2023635)))) (node (node (node (node (lf 548871) (lf 17114783927) (lf 548871) (lf 548871)) (node (lf 10805829777) (lf 12215287860) (lf 10805829777) (lf 10805829777)) (lf 55530236715013) (lf 68725718556749)) (node (node (lf 110512261243017) (lf 3162371) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 139653010145376) (lf 97318121824393) (lf 97318121824393)) (lf 8560262138234951729288) (lf 9445746397715736690848)) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 62127843418185) (lf 132506789404873)) (node (node (lf 102814874558611) (lf 1925272) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860085) (lf 396364601467912214) (lf 140203773452495))) (node (node (node (lf 2483200005) (lf 17114816731) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 15033876576) (lf 1466531) (lf 1466531)) (lf 8412670172896167502018) (lf 69825364451415)) (node (node (lf 112711552966797) (lf 3211543) (lf 112711552966797) (lf 112711552966797)) (node (lf 1532067) (lf 16912449643) (lf 1532067) (lf 1532067)) (lf 1925339) (lf 9003074085041039229092)) (node (node (lf 117108525703317) (lf 3211625) (lf 117108525703317) (lf 117108525703317)) (lf 6863008549520194945170) (lf 132505178595473) (lf 1958123)) (node (node (lf 2213753419977885646860) (lf 126454307012636) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 1564735) (lf 66526963769431) (lf 508967238012370992))) (node (node (node (lf 1543577607) (lf 9445872513900345131196) (lf 1543577607) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 15436636262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 98531217821735768159698950) (lf 140202833862863)) (node (node (lf 113811198828687) (lf 3244331) (lf 113811198828687) (lf 113811198828687)) (lf 15906349229) (lf 15906480325) (lf 131407143297191)) (node (node (lf 100615582834835) (lf 3309947) (lf 100615582834835) (lf 100615582834835)) (lf 16577454263) (lf 5704933395) (lf 110016824868412175078228012)) (node (node (lf 52229017165847) (lf 139648580960286) (lf 52229017165847) (lf 52229017165847)) (lf 105015911309471) (lf 119311307448473) (lf 1007667))) (node (node (node (lf 13356032135) (lf 9445881521099733975230) (lf 13356032135) (lf 13356032135)) (node (lf 127005875298439) (lf 14227955796) (lf 127005875298439) (lf 127005875298439)) (lf 44535120453641) (lf 53332690051105)) (node (node (lf 97316511015053) (lf 3326271) (lf 97316511015053) (lf 97316511015053)) (lf 16040468655) (lf 14966989007) (lf 66527500754985)) (node (node (lf 10268893333) (lf 10470227996) (lf 10268893333) (lf 10268893333)) (lf 4228358203) (lf 414379549934633028) (lf 69826572574823)) (node (node (lf 8191210140627843104910) (lf 16912769148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 2105521) (lf 14967070931) (lf 2056371)))) (node (node (node (node (lf 1335429) (lf 2039929) (lf 1335429) (lf 1335429)) (node (lf 10805813401) (lf 123157382692916) (lf 10805813401) (lf 10805813401)) (lf 97926681079912863791333380) (lf 105181121531399715726917660)) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560081976655523119240) (lf 131956697071716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 745549) (lf 106993846205060452603936802)) (node (node (lf 29139004465171) (lf 3342673) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 53331750363153) (lf 132506789388457)) (node (node (lf 120409073901723) (lf 17046896766) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810909) (lf 119311441649815) (lf 9372026984762366017742))) (node (node (node (lf 9463472261) (lf 2072701) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 1925302) (lf 55528357437477) (lf 55528357437477)) (lf 8412670172895966150788) (lf 52232641437727)) (node (node (lf 25840603766799) (lf 3326235) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094042157) (lf 138554572243056) (lf 4094042157) (lf 4094042157)) (lf 6241787981) (lf 9003074085041038983332)) (node (node (lf 117110136348821) (lf 3342701) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 132506252353741) (lf 68727060930661)) (node (node (lf 6936696433977169445004) (lf 139648446742556) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1432213954964701230) (lf 66526426865737) (lf 132507057856721))) (node (node (node (lf 2617434119) (lf 1153060609204256956) (lf 2617434119) (lf 2617434119)) (node (lf 25841275035655) (lf 16913031292) (lf 25841275035655) (lf 25841275035655)) (lf 127008023060679) (lf 122610245099679)) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 1695823) (lf 9076843046387410583718)) (node (node (lf 118208171548823) (lf 86871082516496) (lf 118208171548823) (lf 118208171548823)) (lf 9076653868811560468630) (lf 14430150867) (lf 139104396091597)) (node (node (lf 34636696838159) (lf 1491107) (lf 34636696838159) (lf 34636696838159)) (lf 140200551833775) (lf 9150593986187843240088) (lf 67076786634802))) (node (node (node (lf 40134925950983) (lf 141304359002353) (lf 40134925950983) (lf 40134925950983)) (node (lf 1384489) (lf 123159664394326) (lf 1384489) (lf 1384489)) (lf 3837319128084159971336) (lf 3579091739248066953248)) (node (node (lf 7674638256168252850316) (lf 3227973) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 16040714439) (lf 62129454227497)) (node (node (lf 10268876937) (lf 11275534376) (lf 10268876937) (lf 10268876937)) (lf 4228341787) (lf 119311307530389) (lf 69826572574767)) (node (node (lf 53328528793629) (lf 11274838056) (lf 53328528793629) (lf 53328528793629)) (lf 581699) (lf 53332555817045) (lf 9224480056518695862450)))) (node (node (node (node (lf 1597575) (lf 8389615675) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 131953475846196) (lf 15100813469) (lf 15100813469)) (lf 112713432342661) (lf 69825498701915)) (node (node (lf 24740957888517) (lf 3350935) (lf 24740957888517) (lf 24740957888517)) (node (lf 876591) (lf 15435915366) (lf 876591) (lf 876591)) (lf 1695949) (lf 59930162520133)) (node (node (lf 46732801122309) (lf 3211615) (lf 46732801122309) (lf 46732801122309)) (lf 16174686377) (lf 101553310987325458780586000) (lf 9150634525732254580904)) (node (node (lf 981886983952621714) (lf 98966515908636) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107357) (lf 9076798002144061571222) (lf 1974385))) (node (node (node (lf 10000375941) (lf 68726792364093) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 17047142526) (lf 55528894341157) (lf 55528894341157)) (lf 43435608825863) (lf 105785658228184424664121374)) (node (node (lf 87420906365063) (lf 3293473) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 7315497029) (lf 61029808365639)) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 29140413874196) (lf 123709085524113) (lf 68727060930605)) (node (node (lf 846763051944411276) (lf 12215107614) (lf 846763051944411276) (lf 846763051944411276)) (lf 12819325087) (lf 119311441764505) (lf 9445818464107210014928))) (node (node (node (lf 10134560903) (lf 69827176546366) (lf 10134560903) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 125357748158536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 127008023044231) (lf 140202699579551)) (node (node (lf 18143082815497) (lf 3244349) (lf 18143082815497) (lf 18143082815497)) (lf 4228243495) (lf 6375989319) (lf 62129454243941)) (node (node (lf 100615985488019) (lf 109960827043856) (lf 100615985488019) (lf 100615985488019)) (lf 2039991) (lf 14430134419) (lf 139104127590573)) (node (node (lf 122606352326811) (lf 14362632278) (lf 122606352326811) (lf 122606352326811)) (lf 1564849) (lf 1794139) (lf 2007251))) (node (node (node (lf 84122371432583) (lf 17249067249) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786647049) (lf 138552827412566) (lf 26940786647049) (lf 26940786647049)) (lf 128106595147973) (lf 436899747296051232)) (node (node (lf 1543675923) (lf 3211591) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 16040714383) (lf 66528037642313)) (node (node (lf 17044376608787) (lf 1597592) (lf 17044376608787) (lf 17044376608787)) (lf 12819341499) (lf 9002984002601856041108) (lf 110621361578709332567638062)) (node (node (lf 1297089471455658000) (lf 123156577386536) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 1630403) (lf 51133398294557) (lf 16980549845))))) (node (node (node (node (node (lf 155653) (lf 9298276040562678857908) (lf 155653) (lf 155653)) (node (lf 88521357598865) (lf 136350717116456) (lf 88521357598865) (lf 88521357598865)) (lf 55530505183301) (lf 68725987057741)) (node (node (lf 110510650499205) (lf 17249018081) (lf 110510650499205) (lf 110510650499205)) (node (lf 468400752277356552) (lf 15772418144) (lf 468400752277356552) (lf 468400752277356552)) (lf 8560262142083443769540) (lf 1013431976446263456)) (node (node (lf 10134659219) (lf 3244363) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 53331750412305) (lf 132506789404901)) (node (node (lf 87421711769747) (lf 15302066276) (lf 87421711769747) (lf 87421711769747)) (lf 9224227824150620029082) (lf 47834326425623) (lf 140203907735759))) (node (node (node (lf 1409359877) (lf 17114833147) (lf 1409359877) (lf 1409359877)) (node (lf 811043) (lf 13423263816) (lf 811043) (lf 811043)) (lf 117111747289221) (lf 69825498701903)) (node (node (lf 95118293082253) (lf 3244303) (lf 95118293082253) (lf 95118293082253)) (node (lf 1532077) (lf 16107044971) (lf 1532077) (lf 1532077)) (lf 1794255) (lf 486445941139210276)) (node (node (lf 117108525670547) (lf 3228003) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 114912858284177) (lf 876643)) (node (node (lf 33537319477261) (lf 117658213859356) (lf 33537319477261) (lf 33537319477261)) (lf 16980091053) (lf 53332287348821) (lf 508967238281003088))) (node (node (node (lf 13221798021) (lf 68726725247036) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 15033983072) (lf 125906229502117) (lf 125906229502117)) (lf 56630687883271) (lf 123710025162959)) (node (node (lf 113811198713999) (lf 3326247) (lf 113811198713999) (lf 113811198713999)) (lf 11611185293) (lf 14027432133) (lf 468430992672604198)) (node (node (lf 47830836371463) (lf 3187075) (lf 47830836371463) (lf 47830836371463)) (lf 12282388647) (lf 1728595) (lf 110016824881924623630630988)) (node (node (lf 52229017165851) (lf 126454441230366) (lf 52229017165851) (lf 52229017165851)) (lf 12819226783) (lf 123709622493385) (lf 9445818463007429755056))) (node (node (node (lf 13355835527) (lf 140203773386943) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 138551887888456) (lf 100617059360903) (lf 100617059360903)) (lf 44535120453701) (lf 9371950412022486253726)) (node (node (lf 2951695233922430500872) (lf 3244351) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879702695) (lf 7449731087) (lf 62129454243913)) (node (node (lf 118209782210711) (lf 131951059927056) (lf 118209782210711) (lf 118209782210711)) (lf 2039961) (lf 46734814781461) (lf 9298240007368015970476)) (node (node (lf 7010483411371519295630) (lf 1925283) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 2105533) (lf 8255168603) (lf 2023603)))) (node (node (node (node (lf 9518817198302440767492) (lf 16577781975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863954577) (lf 12080144436) (lf 123705863954577) (lf 123705863954577)) (lf 55531042086981) (lf 68725718556701)) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766217) (lf 126459138850916) (lf 11342766217) (lf 11342766217)) (lf 8560262142083443769480) (lf 1153045214162190496)) (node (node (lf 12013756563) (lf 3178833) (lf 12013756563) (lf 12013756563)) (lf 11879702673) (lf 62128917192781) (lf 132506789404841)) (node (node (lf 120407060603027) (lf 16107372656) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860061) (lf 423386749323493398) (lf 140203773452463))) (node (node (node (lf 4630683653) (lf 17114816699) (lf 4630683653) (lf 4630683653)) (node (lf 1859747) (lf 15302312036) (lf 1859747) (lf 1859747)) (lf 7822338331541218279556) (lf 52232909938719)) (node (node (lf 918828891648401540) (lf 3277079) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944579064430754) (lf 17046683755) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1053962173398220994) (lf 8707908163813707907236)) (node (node (lf 117108257235077) (lf 3178861) (lf 117108257235077) (lf 117108257235077)) (lf 1482805) (lf 123709085556937) (lf 1925347)) (node (node (lf 88521223397525) (lf 10469859356) (lf 88521223397525) (lf 88521223397525)) (lf 69823216705567) (lf 66526426882121) (lf 508966138500743216))) (node (node (node (lf 2617319431) (lf 1153060609606975676) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 16107044931) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 118211393167559) (lf 123710025097375)) (node (node (lf 927828394321764486) (lf 3260715) (lf 927828394321764486) (lf 927828394321764486)) (lf 15906218125) (lf 13758931085) (lf 9076870068535266394310)) (node (node (lf 118207768879251) (lf 3342715) (lf 118207768879251) (lf 118207768879251)) (lf 12282290327) (lf 6107619411) (lf 139104396091621)) (node (node (lf 52231030448159) (lf 11275624488) (lf 52231030448159) (lf 52231030448159)) (lf 140200551866551) (lf 136903762026649) (lf 811091))) (node (node (node (lf 7305658333200028598407) (lf 9445881521099197104318) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 15772319828) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 44535120437257) (lf 53332689952801)) (node (node (lf 6493974569610265067656) (lf 3350935) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 16040730831) (lf 57731273269289)) (node (node (lf 119307280507017) (lf 10604445726) (lf 119307280507017) (lf 119307280507017)) (lf 4094124059) (lf 414379549934632980) (lf 62129856897103)) (node (node (lf 8191210140627843072142) (lf 17046986878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 2105505) (lf 14967070875) (lf 1859795)))) (node (node (node (node (lf 1597573) (lf 2056315) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 125356405981236) (lf 123705863938201) (lf 123705863938201)) (lf 97926681115943859833552900) (lf 105181121517887267174711324)) (node (node (lf 7379454317793767399556) (lf 3260675) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 385069) (lf 136354743648356) (lf 385069) (lf 385069)) (lf 745551) (lf 15504023779)) (node (node (lf 46732801122323) (lf 3178845) (lf 46732801122323) (lf 46732801122323)) (lf 11879686289) (lf 62127843385361) (lf 136904835899593)) (node (node (lf 120409073868947) (lf 86871887822876) (lf 120409073868947) (lf 120409073868947)) (lf 68723570745373) (lf 122609976533143) (lf 8855513644349823500462))) (node (node (node (lf 10000343173) (lf 68727732019293) (lf 10000343173) (lf 10000343173)) (node (lf 29139809902597) (lf 16107618416) (lf 29139809902597) (lf 29139809902597)) (lf 1630279) (lf 69825364418591)) (node (node (lf 43432789811215) (lf 3178785) (lf 43432789811215) (lf 43432789811215)) (node (lf 7315267629) (lf 139654083887216) (lf 7315267629) (lf 7315267629)) (lf 7315529805) (lf 1892455)) (node (node (lf 117110136283269) (lf 3162479) (lf 117110136283269) (lf 117110136283269)) (lf 33538661720085) (lf 123709085556881) (lf 62129722662989)) (node (node (lf 720662262378037388) (lf 10940039198) (lf 720662262378037388) (lf 720662262378037388)) (lf 1432213954964701214) (lf 66526963769417) (lf 132507057660081))) (node (node (node (lf 4764917767) (lf 2089087) (lf 4764917767) (lf 4764917767)) (node (lf 56628003282983) (lf 17047249022) (lf 56628003282983) (lf 56628003282983)) (lf 118210990497927) (lf 140202699612319)) (node (node (lf 9346855575561) (lf 3244337) (lf 9346855575561) (lf 9346855575561)) (lf 4228259887) (lf 5436465223) (lf 9076870068535266164902)) (node (node (lf 100615582834823) (lf 92368640737296) (lf 100615582834823) (lf 100615582834823)) (lf 1499317) (lf 14698586323) (lf 139104396091565)) (node (node (lf 2287540397372235497486) (lf 1597603) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 140200551833759) (lf 9150562459341049888920) (lf 2023669))) (node (node (node (lf 40134925950981) (lf 141304359002337) (lf 40134925950981) (lf 40134925950981)) (node (lf 26940786663461) (lf 125358687682646) (lf 26940786663461) (lf 26940786663461)) (lf 3837319128084159954952) (lf 436900847076180000)) (node (node (lf 7674638256168252850312) (lf 3260741) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 13893165199) (lf 66527500738633)) (node (node (lf 14563877013) (lf 12080840756) (lf 14563877013) (lf 14563877013)) (lf 8254906427) (lf 1098997070630109380) (lf 69826438291535)) (node (node (lf 53328528793617) (lf 13087604776) (lf 53328528793617) (lf 53328528793617)) (lf 680003) (lf 68725987057755) (lf 16980582645)))) (node (node (node (node (lf 1335443) (lf 8523833435) (lf 1335443) (lf 1335443)) (node (lf 10805780625) (lf 138550545711156) (lf 10805780625) (lf 10805780625)) (lf 125908377215173) (lf 53332690034719)) (node (node (lf 9887797121271134789636) (lf 3178761) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 876603) (lf 131956831289446) (lf 876603) (lf 876603)) (lf 1679555) (lf 59930430971973)) (node (node (lf 10182836931262867980292) (lf 3318163) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16174686353) (lf 101553901283135817486237712) (lf 9150666052579047833768)) (node (node (lf 1286173) (lf 12215091228) (lf 1286173) (lf 1286173)) (lf 16980091067) (lf 9076770979996205891734) (lf 62129856946257))) (node (node (node (lf 11074117765) (lf 68727664902236) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275589) (lf 13422362691) (lf 55528894275589) (lf 55528894275589)) (lf 56630687899719) (lf 105785658223678075989245982)) (node (node (lf 96216999387271) (lf 3326241) (lf 96216999387271) (lf 96216999387271)) (lf 3984766962290204639244) (lf 5167947789) (lf 56631493189671)) (node (node (lf 7822230220957683957892) (lf 3309935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 32988905898004) (lf 132505178546321) (lf 62129722466349)) (node (node (lf 846764701413179532) (lf 109961766567966) (lf 846764701413179532) (lf 846764701413179532)) (lf 17114325179) (lf 123709622509769) (lf 9445818464107210014896))) (node (node (node (lf 11208302727) (lf 69827176415294) (lf 11208302727) (lf 11208302727)) (node (lf 100617059377319) (lf 126457259802696) (lf 100617059377319) (lf 100617059377319)) (lf 7896134315035445444742) (lf 140202699514015)) (node (node (lf 26940249612297) (lf 3277117) (lf 26940249612297) (lf 26940249612297)) (lf 3154436111) (lf 7449731143) (lf 66527500755045)) (node (node (lf 118208171532435) (lf 123154966773776) (lf 118208171532435) (lf 118208171532435)) (lf 12282306713) (lf 14698569875) (lf 130307497500845)) (node (node (lf 88521357582479) (lf 15033720928) (lf 88521357582479) (lf 88521357582479)) (lf 1564833) (lf 6376104027) (lf 2007219))) (node (node (node (lf 110510650499207) (lf 17249067233) (lf 110510650499207) (lf 110510650499207)) (node (lf 216195324652584968) (lf 139652339056726) (lf 216195324652584968) (lf 216195324652584968)) (lf 119311039013063) (lf 123710025179345)) (node (node (lf 3422724115) (lf 3227975) (lf 3422724115) (lf 3422724115)) (lf 26941189333009) (lf 1712209) (lf 66528037642281)) (node (node (lf 32437673631771) (lf 13423018056) (lf 32437673631771) (lf 32437673631771)) (lf 12685107355) (lf 1098995421161226388) (lf 110621361574202983892762670)) (node (node (lf 88521357631641) (lf 125355600674856) (lf 88521357631641) (lf 88521357631641)) (lf 1728707) (lf 68725718605853) (lf 16980549813))))) (node (node (node (node (node (lf 548869) (lf 17114783975) (lf 548869) (lf 548869)) (node (lf 10805829785) (lf 138549740404776) (lf 10805829785) (lf 10805829785)) (lf 55531042054213) (lf 53332555702301)) (node (node (lf 110511187370117) (lf 17248952545) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121824421) (lf 131956428636256) (lf 97318121824421) (lf 97318121824421)) (lf 7969930299079227113608) (lf 1153045214564909216)) (node (node (lf 10403094675) (lf 3260747) (lf 10403094675) (lf 10403094675)) (lf 11215841098488869093392) (lf 62127843434513) (lf 128108608659657)) (node (node (lf 102815008792731) (lf 15436284006) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 423386749323591750) (lf 140203907735727))) (node (node (node (lf 4630585349) (lf 16980599003) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 14228570196) (lf 1351843) (lf 1351843)) (lf 125907840311429) (lf 53332689936415)) (node (node (lf 112710479126669) (lf 3178773) (lf 112710479126669) (lf 112710479126669)) (node (lf 1925293) (lf 16108052592) (lf 1925293) (lf 1925293)) (lf 1925327) (lf 130307766132933)) (node (node (lf 117110136283283) (lf 3309923) (lf 117110136283283) (lf 117110136283283)) (lf 12282388627) (lf 132506252353743) (lf 1007723)) (node (node (lf 51131384602653) (lf 123155772080156) (lf 51131384602653) (lf 51131384602653)) (lf 16980091037) (lf 66526426882133) (lf 508967238281003056))) (node (node (node (lf 7231862348606289805445) (lf 139105067180221) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692565637) (lf 15301640259) (lf 125905692565637) (lf 125905692565637)) (lf 98530627489893313900199942) (lf 140202833862871)) (node (node (lf 96217938911367) (lf 3162411) (lf 96217938911367) (lf 96217938911367)) (lf 15906218149) (lf 15906513101) (lf 495453140528185382)) (node (node (lf 1252017190627065862) (lf 3219847) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12819292327) (lf 5839167571) (lf 110016382146554406048989228)) (node (node (lf 18144022421519) (lf 131951999451166) (lf 18144022421519) (lf 18144022421519)) (lf 17114325167) (lf 123709622493337) (lf 1007715))) (node (node (node (lf 11208417415) (lf 9445881521099734106334) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 139651399532616) (lf 127005875364007) (lf 127005875364007)) (lf 57729259987013) (lf 1843297)) (node (node (lf 2951695242168969052172) (lf 3277119) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12819243183) (lf 4058707078566841466894) (lf 62129454243881)) (node (node (lf 118209782145159) (lf 138548129792016) (lf 118209782145159) (lf 118209782145159)) (lf 1116992775226982552) (lf 51133264076821) (lf 9298226494919463764140)) (node (node (lf 8191075032088930599054) (lf 16107462768) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12685025441) (lf 8255135771) (lf 2056419)))) (node (node (node (node (lf 1106053) (lf 16577781943) (lf 1106053) (lf 1106053)) (node (lf 15100813471) (lf 13087703092) (lf 15100813471) (lf 15100813471)) (lf 55531042021381) (lf 68725718491165)) (node (node (lf 7379454313395251101828) (lf 3195139) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879653541) (lf 15301697636) (lf 11879653541) (lf 11879653541)) (lf 8560262142083443753096) (lf 1859683)) (node (node (lf 7748434236364146507923) (lf 3211601) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686383) (lf 53331750395921) (lf 128108608430249)) (node (node (lf 120409073885339) (lf 16644243576) (lf 120409073885339) (lf 120409073885339)) (lf 33538661785629) (lf 122610110881991) (lf 131407143362735))) (node (node (node (lf 4630814725) (lf 16846119099) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 15436529766) (lf 1351717) (lf 1351717)) (lf 8412634141899923931268) (lf 69825364451359)) (node (node (lf 918828892453732493) (lf 3326231) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1417261) (lf 17047576702) (lf 1417261) (lf 1417261)) (lf 1679437) (lf 9003056068993060733092)) (node (node (lf 117110136316053) (lf 3244397) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 132505178579145) (lf 2056427)) (node (node (lf 103914654638235) (lf 131951865233436) (lf 103914654638235) (lf 103914654638235)) (lf 69823216607263) (lf 53332287332425) (lf 132507192107217))) (node (node (node (lf 4764803079) (lf 1153060609606910140) (lf 4764803079) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 16107724912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 127007486189767) (lf 140202833862815)) (node (node (lf 927837190414786694) (lf 3309867) (lf 927837190414786694) (lf 927837190414786694)) (lf 8707709976289488437388) (lf 15906480269) (lf 9076870068535266394278)) (node (node (lf 87421443301511) (lf 10201726992) (lf 87421443301511) (lf 87421443301511)) (lf 16577388711) (lf 5839151123) (lf 132507057823949)) (node (node (lf 17044242358287) (lf 12080930868) (lf 17044242358287) (lf 17044242358287)) (lf 140200551866527) (lf 123709622395033) (lf 811059))) (node (node (node (lf 1122313) (lf 9445881518900173848766) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 136353669906516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 3837319128084159971396) (lf 53332555735073)) (node (node (lf 7674566190327676371080) (lf 3178821) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 14027448463) (lf 66528037642341)) (node (node (lf 14563877015) (lf 1245219) (lf 14563877015) (lf 14563877015)) (lf 8254890043) (lf 396363501956268052) (lf 62129856897071)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 1153025970829394080) (lf 16846119067) (lf 1859763)))) (node (node (node (node (lf 1204359) (lf 8523849851) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 126455917625396) (lf 10805813393) (lf 10805813393)) (lf 117111747322053) (lf 1826911)) (node (node (lf 1155085) (lf 3293443) (lf 1155085) (lf 1155085)) (node (lf 483373) (lf 138553766936676) (lf 483373) (lf 483373)) (lf 876635) (lf 8634112179769926238370)) (node (node (lf 29139004465157) (lf 3277149) (lf 29139004465157) (lf 29139004465157)) (lf 16174686381) (lf 62128917192721) (lf 128108474212521)) (node (node (lf 837756402579759250) (lf 10940022812) (lf 837756402579759250) (lf 837756402579759250)) (lf 11658617006051033448476) (lf 9076798002144061571270) (lf 9372026984762365821102))) (node (node (node (lf 11074084997) (lf 68727732019261) (lf 11074084997) (lf 11074084997)) (node (lf 55528894308389) (lf 16644489336) (lf 55528894308389) (lf 55528894308389)) (lf 47834058006599) (lf 69825364353055)) (node (node (lf 9961593105863934074886) (lf 3211553) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4094009381) (lf 139654889193596) (lf 4094009381) (lf 4094009381)) (lf 5436448781) (lf 61029942616135)) (node (node (lf 6641530511650192507012) (lf 3211631) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 32988906012708) (lf 132505178579089) (lf 62129722662957)) (node (node (lf 846764701413228692) (lf 92369580261406) (lf 846764701413228692) (lf 846764701413228692)) (lf 1432213954964602910) (lf 123709622509781) (lf 141303419314385))) (node (node (node (lf 4765048839) (lf 69827243663455) (lf 4765048839) (lf 4765048839)) (node (lf 56627600613383) (lf 116561655005256) (lf 56627600613383) (lf 56627600613383)) (lf 127007083520135) (lf 140202699579599)) (node (node (lf 26939175854089) (lf 3326257) (lf 26939175854089) (lf 26939175854089)) (lf 3288719375) (lf 6376005711) (lf 9076870067985174806694)) (node (node (lf 118207768879239) (lf 98965710602256) (lf 118207768879239) (lf 118207768879239)) (lf 1499305) (lf 14295916691) (lf 132507057627309)) (node (node (lf 3468267126628559306766) (lf 13423108168) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 140200551768223) (lf 9150593986187843141784) (lf 2056437))) (node (node (node (lf 40134926016521) (lf 17249067261) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 126458199326806) (lf 22542605918217) (lf 22542605918217)) (lf 114912455614661) (lf 436900847076114464)) (node (node (lf 7674638256168252833928) (lf 3293509) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 16040845519) (lf 66527500738601)) (node (node (lf 7969714099905612644488) (lf 1491096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8254873627) (lf 972894631594852500) (lf 69826438291503)) (node (node (lf 53328528777233) (lf 109962437656616) (lf 53328528777233) (lf 53328528777233)) (lf 811075) (lf 53332555816989) (lf 16712114389)))) (node (node (node (node (lf 1597587) (lf 8523833403) (lf 1597587) (lf 1597587)) (node (lf 15100813465) (lf 139650057355316) (lf 15100813465) (lf 15100813465)) (lf 117111478853765) (lf 53332690001999)) (node (node (lf 86321394720901) (lf 3211529) (lf 86321394720901) (lf 86321394720901)) (node (lf 10994736881380318609442) (lf 136354877866086) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1794253) (lf 486445941139456068)) (node (node (lf 10182981046450943836164) (lf 3342687) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1466419) (lf 101553901350691461298487312) (lf 9150666052578913616040)) (node (node (lf 33537319477275) (lf 13087506460) (lf 33537319477275) (lf 33537319477275)) (lf 139100906021021) (lf 9076798002144061472918) (lf 62129856716849))) (node (node (node (lf 13221601413) (lf 68727664902204) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 13423370312) (lf 125905692598437) (lf 125905692598437)) (lf 47833655336967) (lf 123710025195735)) (node (node (lf 113809185431687) (lf 3211559) (lf 113809185431687) (lf 113809185431687)) (lf 11879686309) (lf 7315628109) (lf 61029808136231)) (node (node (lf 7822230220957885309060) (lf 3342703) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12685058197) (lf 132506252353681) (lf 68726792429645)) (node (node (lf 1302559) (lf 117658348077086) (lf 1302559) (lf 1302559)) (lf 12819292335) (lf 136904298930391) (lf 8892402629997261095088))) (node (node (node (lf 13355786375) (lf 69826371108926) (lf 13355786375) (lf 13355786375)) (node (lf 127005338443943) (lf 13422649416) (lf 127005338443943) (lf 127005338443943)) (lf 8486430125394151096454) (lf 9371954918371161194702)) (node (node (lf 44532435656713) (lf 3326269) (lf 44532435656713) (lf 44532435656713)) (lf 7449468967) (lf 5302181903) (lf 57731273498697)) (node (node (lf 118209782145171) (lf 125353990062096) (lf 118209782145171) (lf 118209782145171)) (lf 1482921) (lf 1744981) (lf 139104127393965)) (node (node (lf 122606352326807) (lf 15302156388) (lf 122606352326807) (lf 122606352326807)) (lf 2105535) (lf 8255152219) (lf 2056439))) (node (node (node (lf 110511187370119) (lf 141304224686305) (lf 110511187370119) (lf 110511187370119)) (node (lf 468400752277372964) (lf 125359358771296) (lf 468400752277372964) (lf 468400752277372964)) (lf 128107132035271) (lf 123710025179297)) (node (node (lf 5570207763) (lf 3342663) (lf 5570207763) (lf 5570207763)) (lf 62125695688745) (lf 53331750412361) (lf 62129453998121)) (node (node (lf 50031738740763) (lf 14228324436) (lf 50031738740763) (lf 50031738740763)) (lf 12819325083) (lf 1098997070629994644) (lf 140203907735783)) (node (node (lf 88521357631633) (lf 126455112319016) (lf 88521357631633) (lf 88521357631633)) (lf 1859779) (lf 53332555767885) (lf 16443547861))))) (node (node (node (node (node (lf 155655) (lf 17114783959) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 139649252048936) (lf 123705863954585) (lf 123705863954585)) (lf 46734143692805) (lf 68725987057693)) (node (node (lf 110511187435657) (lf 9482770506747171700960) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342766245) (lf 138553498501216) (lf 11342766245) (lf 11342766245)) (lf 8560226109437932765320) (lf 1153045214564843680)) (node (node (lf 12013707411) (lf 3293515) (lf 12013707411) (lf 12013707411)) (lf 11216124826914795126800) (lf 53331750395977) (lf 128108608659625)) (node (node (lf 120407194837147) (lf 1245291) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504349) (lf 423386749323591702) (lf 132507191861423))) (node (node (node (lf 4630618117) (lf 16980598971) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 14362787926) (lf 1368227) (lf 1368227)) (lf 125908377182341) (lf 69825498701855)) (node (node (lf 112710479093893) (lf 3326229) (lf 112710479093893) (lf 112710479093893)) (node (lf 1532079) (lf 16643981419) (lf 1532079) (lf 1532079)) (lf 1794243) (lf 9003074085041039229124)) (node (node (lf 86321931657349) (lf 3342691) (lf 86321931657349) (lf 86321931657349)) (lf 12550824083) (lf 123709085573265) (lf 1941739)) (node (node (lf 51131384569877) (lf 125354795368476) (lf 51131384569877) (lf 51131384569877)) (lf 139100905906333) (lf 53332287348809) (lf 4169459615997977296944))) (node (node (node (lf 1105927) (lf 1153060609606975724) (lf 1105927) (lf 1105927)) (node (lf 125906229436549) (lf 15302418532) (lf 125906229436549) (lf 125906229436549)) (lf 98531217785703672605851654) (lf 123710025162911)) (node (node (lf 113810124955783) (lf 3195179) (lf 113810124955783) (lf 113810124955783)) (lf 12684992653) (lf 14027432077) (lf 128108608413863)) (node (node (lf 87421443301523) (lf 3277179) (lf 87421443301523) (lf 87421443301523)) (lf 12819292311) (lf 6107603027) (lf 110016824881924623630434348)) (node (node (lf 34636831121431) (lf 138549069316126) (lf 34636831121431) (lf 34636831121431)) (lf 17114325151) (lf 136903762026697) (lf 1007699))) (node (node (node (lf 13355901063) (lf 9445881521099734106302) (lf 13355901063) (lf 13355901063)) (node (lf 127005338427527) (lf 123159530176596) (lf 127005338427527) (lf 127005338427527)) (lf 40136939708425) (lf 53332690051153)) (node (node (lf 2951695242168969035784) (lf 3309887) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11879702671) (lf 14027448519) (lf 66527500755017)) (node (node (lf 7895918115861830975622) (lf 139647641436176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1531963) (lf 51132995510293) (lf 1957999)) (node (node (lf 8191210140627843104918) (lf 16644333688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1450145) (lf 4501428942933745877018) (lf 2056403)))) (node (node (node (node (lf 1204357) (lf 16577650871) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 109963242962996) (lf 88521223381137) (lf 88521223381137)) (lf 97926090784102505085681668) (lf 105180088500219139439820828)) (node (node (lf 7379454317793297612932) (lf 3227907) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11342749833) (lf 15772450916) (lf 11342749833) (lf 11342749833)) (lf 647245) (lf 6913040483)) (node (node (lf 1220629) (lf 3293521) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 62128917192777) (lf 132506789388489)) (node (node (lf 120407194820755) (lf 16912679036) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810925) (lf 122610110881943) (lf 140203773255855))) (node (node (node (lf 2508919334607006007301) (lf 9372081034554964132026) (lf 2508919334607006007301) (lf 2508919334607006007301)) (node (lf 29140078370853) (lf 1491051) (lf 29140078370853) (lf 29140078370853)) (lf 8412670170696942895236) (lf 69825364418639)) (node (node (lf 918828892453707908) (lf 3244315) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288703013) (lf 136355548954736) (lf 3288703013) (lf 3288703013)) (lf 5436448837) (lf 9003074083391570215076)) (node (node (lf 117108525670533) (lf 3309933) (lf 117108525670533) (lf 117108525670533)) (lf 33538661834773) (lf 114912724066449) (lf 1941613)) (node (node (lf 103914386186381) (lf 138548935098396) (lf 103914386186381) (lf 103914386186381)) (lf 1432179320012783646) (lf 66526963769429) (lf 132507192107185))) (node (node (node (lf 4764852231) (lf 1139548161054703804) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 16644595832) (lf 1368103) (lf 1368103)) (lf 113812943986823) (lf 140202699612375)) (node (node (lf 927837191354310790) (lf 3326251) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433647) (lf 1062963875027648652) (lf 8781695141208057757862)) (node (node (lf 100615985504407) (lf 85771570872336) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 6107586579) (lf 132507057823917)) (node (node (lf 34636696870935) (lf 1490979) (lf 34636696870935) (lf 34636696870935)) (lf 105015642808479) (lf 136903761928345) (lf 679987))) (node (node (node (lf 22541129293831) (lf 9408965512754617893054) (lf 22541129293831) (lf 22541129293831)) (node (lf 8486322024707295297670) (lf 138552693194836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 3837319124235667931144) (lf 436900847076180048)) (node (node (lf 7674638247921714299016) (lf 3195205) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 14966972615) (lf 62129454227529)) (node (node (lf 10805780629) (lf 1335448) (lf 10805780629) (lf 10805780629)) (lf 4228341811) (lf 414379549934518292) (lf 69826572574799)) (node (node (lf 18144022470673) (lf 12215189544) (lf 18144022470673) (lf 18144022470673)) (lf 565315) (lf 1126021967331868826) (lf 1728691)))) (node (node (node (node (lf 1335431) (lf 8389615707) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 12080472116) (lf 123705863938193) (lf 123705863938193)) (lf 125907840344261) (lf 53332690034775)) (node (node (lf 42333143965709) (lf 3326211) (lf 42333143965709) (lf 42333143965709)) (node (lf 483375) (lf 139653278580836) (lf 483375) (lf 483375)) (lf 12175328519692063703106) (lf 1876069)) (node (node (lf 46732801187861) (lf 3342685) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833297) (lf 101553901350691461298487368) (lf 9150666052579048063144)) (node (node (lf 981886983818403986) (lf 92369446043676) (lf 981886983818403986) (lf 981886983818403986)) (lf 11658900734477227884572) (lf 8191327264458147414166) (lf 9372022478413690945710))) (node (node (node (lf 13221568645) (lf 68727731888189) (lf 13221568645) (lf 13221568645)) (node (lf 55528088969221) (lf 16912924796) (lf 55528088969221) (lf 55528088969221)) (lf 56630151028807) (lf 105784551419033653416149022)) (node (node (lf 9961593105864873598982) (lf 3244321) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7315234853) (lf 6241755205) (lf 57731273252903)) (node (node (lf 7822230220957885309074) (lf 3244399) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 32988906012692) (lf 132506252353737) (lf 68727060930637)) (node (node (lf 846764701413228684) (lf 98966650126366) (lf 846764701413228684) (lf 846764701413228684)) (lf 12819325111) (lf 119311441764553) (lf 132506789224625))) (node (node (node (lf 9597689991) (lf 69827176546398) (lf 9597689991) (lf 9597689991)) (node (lf 10846892702916925472774) (lf 123158724870216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 127008023109831) (lf 122609976598687)) (node (node (lf 44531361898505) (lf 3178813) (lf 44531361898505) (lf 44531361898505)) (lf 7449485359) (lf 7449747535) (lf 1908841)) (node (node (lf 118209782161559) (lf 12214992912) (lf 118209782161559) (lf 118209782161559)) (lf 1499289) (lf 14698602707) (lf 139104127590605)) (node (node (lf 88521357615255) (lf 14228414548) (lf 88521357615255) (lf 88521357615255)) (lf 1564861) (lf 9150593986187708924056) (lf 2007267))) (node (node (node (lf 9740205138888510980100) (lf 141304358904033) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26940786663433) (lf 14362173526) (lf 26940786663433) (lf 26940786663433)) (lf 119310502125765) (lf 436900846807679008)) (node (node (lf 1204243) (lf 3342661) (lf 1204243) (lf 1204243)) (lf 8781505959783715618958) (lf 14966972559) (lf 57731139051561)) (node (node (lf 1269787) (lf 1245251) (lf 1269787) (lf 1269787)) (lf 4501284810151336230938) (lf 1098997070630109332) (lf 110620845065368920025317422)) (node (node (lf 1297054836638056464) (lf 117659019165736) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 1614019) (lf 68725718605909) (lf 16980549861)))) (node (node (node (node (lf 873787397950718084) (lf 8255135803) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15100813457) (lf 1491011) (lf 15100813457) (lf 15100813457)) (lf 125907571875973) (lf 69825498701911)) (node (node (lf 95117487743109) (lf 3244301) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433773) (lf 138553901154406) (lf 1433773) (lf 1433773)) (lf 1925325) (lf 486445941139456036)) (node (node (lf 86321931657363) (lf 3162467) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 123709085573321) (lf 893035)) (node (node (lf 33537319477269) (lf 109961632350236) (lf 33537319477269) (lf 33537319477269)) (lf 16980091061) (lf 9076798001593970114710) (lf 62129722695729))) (node (node (node (lf 11074183301) (lf 68727664771132) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 14228676692) (lf 125906229469349) (lf 125906229469349)) (lf 56629748359175) (lf 140202833862875)) (node (node (lf 96217938927759) (lf 3227943) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 6241755149) (lf 495453140528414790)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 12148056213) (lf 8855446076609906966728) (lf 68726792429613)) (node (node (lf 18144022454295) (lf 123155906297886) (lf 18144022454295) (lf 18144022454295)) (lf 12819292319) (lf 123709622509721) (lf 9445818464107209818288))) (node (node (node (lf 10134610055) (lf 141304358887647) (lf 10134610055) (lf 10134610055)) (node (lf 127005875314855) (lf 131954818023496) (lf 127005875314855) (lf 127005875314855)) (lf 8486466157489704943750) (lf 8265145767599913156766)) (node (node (lf 44533509398537) (lf 3162431) (lf 44533509398537) (lf 44533509398537)) (lf 7449600047) (lf 7449862223) (lf 57731273498665)) (node (node (lf 100615985488007) (lf 126453501706256) (lf 100615985488007) (lf 100615985488007)) (lf 1482905) (lf 51132995625029) (lf 9298240007368016167084)) (node (node (lf 122606218076311) (lf 15436374118) (lf 122606218076311) (lf 122606218076311)) (lf 1548465) (lf 6241869851) (lf 2023651))) (node (node (node (lf 110512261111943) (lf 17249050865) (lf 110512261111943) (lf 110512261111943)) (node (lf 468396903785332744) (lf 126458870415456) (lf 468396903785332744) (lf 468396903785332744)) (lf 114912455614601) (lf 123709622460577)) (node (node (lf 3422740499) (lf 3162443) (lf 3422740499) (lf 3422740499)) (lf 26941055115281) (lf 62127843434569) (lf 66527500509225)) (node (node (lf 10404368998033204142098) (lf 14362542166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824091) (lf 1761367) (lf 132507192058063)) (node (node (lf 10805829789) (lf 11275165736) (lf 10805829789) (lf 10805829789)) (lf 1613893) (lf 68725987057749) (lf 16443547829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2952410c7251041 0x161255bc5b30b5e 0x28a255cc43b0b4e 0x161255dca270b52) (w 0x2afe2208abd8c3a 0x2b0651686e11465 0x161a561c81510b5 0x1f1c2b44ac58a8a)) (q (w 0xf141554ac79076 0x1f1c42d43bb8776 0x2b2e43d868a9593 0x2132566c4cb0155) (w 0x1652426c8510faa 0xd42428c8070caa 0xaac1e8886705de 0x2b3e426839d074e))) (q (q (w 0x1aae35587d70d61 0x1b32358c2f50199 0x2162568c7e30fda 0x2f40774ad38ed2) (w 0x219256ac4ab015e 0x10b256bc7e10fce 0x15cc2bb874b0082 0x154c3fc8825108e)) (q (w 0x6ac082819495b3 0x2b6e3e785868357 0x15d62be87d90ae9 0x1fe442387e70aed) (w 0x1fe441188468afb 0x2b7e403859895bb 0x1f842ce4ae182a2 0x190c22585978b2e)))) (q (q (q (w 0x4cc20e85788b3b 0xbac1a2826e95c7 0x2b9e3ee884695cb 0x2ba61dc83c30555) (w 0x2952575c68f0d7d 0x29b22e5c5cb0b9e 0x172e2e58a610b92 0x26344bd85c712f9)) (q (w 0x21d442545cb8b96 0x4b42bb45cf9046 0x2bbe4a2890095db 0x405b84971142) (w 0x8144df4005800a 0x208c42540b7843a 0xe7c3fd85ce9143 0x2bce43d868495e3))) (q (q (w 0x1a9a57ac7cb0d41 0xd844f74af78e2a 0xd544b84af986ae 0x1b4257dcaf912ea) (w 0x11442cd4afd88a2 0x2c063e3885695ff 0xd744b84b038b0a 0x10542b94b0586be)) (q (w 0x2c264118848960f 0x165a576c80115d9 0x17245124b0b88a6 0x19145854b0d9446) (w 0x2c4643988a0961f 0x78a454c8a90289 0x10542ba4b1383f6 0x2c5e0fd81e4962b))))) (q (q (q (q (w 0x213258cc5370d15 0xd844f64b1b8e96 0x246c4834b1d86be 0x2c7e14e8497119a) (w 0x2c8639487850555 0x2c0a591c39b0746 0x7a271c4dd09c6 0x1e143dd4b0388a6)) (q (w 0x2c9e1cf884a964b 0x22644674b298ff6 0x1f3435048cf853a 0x2cb641382aa9657) (w 0x15da570c65915c1 0x130c2454b2f8ff2 0x22644564b318912 0x279c527801e915b))) (q (q (w 0x27fc1ad8a2e949f 0x2cd63a8884c9667 0x2cde20a81230ae9 0x2ce64c586ed1305) (w 0x260a1e5c3cb0555 0xfe45814b3b8e62 0x84c0fd89be9607 0x2cfe397884c967b)) (q (w 0x2d062d285450ad9 0x165a5a1c21302e9 0x206c42d4b458c8e 0x2d2641285ee968f) (w 0x15b25a5c74b0f75 0x233414e4b4d8f9e 0x2d3e3ed8846919b 0x62c2f74acf959e)))) (q (q (q (w 0x16a42c5418b8ab6 0x2d46303883e8ab7 0x25d25a9c09d01d5 0x2d5e1b18b5586b2) (w 0x13bc5acc5eb0cb9 0x1ab25adc1eb03c6 0x8d44c18b5d8836 0x1f3c19b4b5f845a)) (q (w 0x2d8e411886496c3 0x223a5b2c0751299 0x2c4648b67927e 0x1ab4162876296d3) (w 0x2d9c48147638d4e 0x19ba5b3c4970016 0x24fc4814b6b8c06 0x2dbe3e2869e96db))) (q (q (w 0x17ba5b8c61f0b09 0x1d5c3534b73830e 0xe741d382aa96eb 0xe9e44c8896873b) (w 0x15a444bc7cb0d39 0x2dde19187f09133 0xea45bcc81310b5 0x2df611a827c96f7)) (q (w 0x2dfe30081170ad5 0x2e0611a86f70d41 0x7b45c1c38507d9 0x28ac3988a32970b) (w 0x139c3aa84aa970f 0x2e261fc87c10f76 0x2e2e3e082bf0f71 0xaaa5c6c7b90eca)))))) (q (q (q (q (q (w 0x145433b4b8f9056 0x2e4e20285689723 0x223e448888f0015 0x224619c87cf0ad5) (w 0x2e5617582e307d9 0x1eec3e084c50ec9 0x2e660c281e6972f 0x297a5cdc385107d)) (q (w 0x288a5ceca590e62 0x20ea5cfca2b080a 0x9741554ba18972 0x143c37e84709747) (w 0x2e9e0c281b6974b 0x20ea5b4cb690539 0x143c2364ba98e5e 0x2326464829c9757))) (q (q (w 0x2eb62b587c71075 0x125a5d7c7c50d39 0x1f1c41f49039206 0xd025d9c5691763) (w 0x194c5b943418fd2 0x2d3419c4bb59052 0x2ee60f080ea976f 0x2eee287851512b1)) (q (w 0x1aa25dec09d0375 0x1f2442d4bbf8eb2 0x2f0e2fe85689783 0x222644588890015) (w 0x15aa445c18303cd 0x18043394bc58c02 0x2f261e08866978f 0x2e3a5e5c13f0b15)))) (q (q (q (w 0xffc2b44b8f8e5a 0x2f3e1918382979b 0x2dc25e8c82310cd 0x18044cd4bd38a8a) (w 0x2f5e21386ac97ab 0x6d25ecc3d310dd 0x1f2441f4bdb8306 0x15d25efc33717bb)) (q (w 0x43c2bd4be1884e 0x187c5034be3866e 0x60c0864be593ee 0x15541928be78246) (w 0x3cc052853e97d3 0x3b25f5c20f01d6 0x131c29f4bed8102 0x20ea5f7c0f301d6))) (q (q (w 0x15442cc4bf18e62 0xe041bf87f097e7 0x1ce41c7883c8703 0x125c577891897eb) (w 0x2fb231dc63b15df 0xbb40664bed813a 0x2fe63b8885697ef 0x12325fdc3ff0ae9)) (q (w 0x15442bc4bfd806a 0x30063e6869e97ff 0x13143dd4c038672 0xbb40674c058f82) (w 0x6c00b8166980f 0x302e3e586be9813 0x2fc0794c0d8b12 0x30463b48856981f))))) (q (q (q (q (w 0x1c5a609c60b0ad5 0x16ec24284890a6e 0x305e05181ba982b 0x1ea260cc6430b29) (w 0x18f42ca4c1b8ed2 0x15642cd4c1d8aae 0x3086407815d183f 0x203c1e0864510d1)) (q (w 0xe641d082aa9847 0x23be4a288ee984b 0x2c7a613c4f10f29 0x1b0a614c7730eea) (w 0x1a4c3664c2b8f96 0x30be3e286be985b 0x1a22618c52b0d15 0x190c3444c338a4a))) (q (q (w 0x18f43424c358a4a 0x30e6398883c986f 0x1d9c61dc4330da9 0x30fe2898472987b) (w 0x2fc17b4c4180ea 0x311640a883e9887 0x16ac623c43b0b15 0x312e21986c29893)) (q (w 0xe0a562c5a51589 0x16d45f94383830a 0x313e1ff86a0989b 0x308a628c7670d95) (w 0x22c2454c2390f6 0x31560c281b498a7 0x315e37f86e914b5 0xbac1a7806504d5)))) (q (q (q (w 0x31663a58848869f 0x1c6a62dc05d0da1 0x20143684c5d8daa 0x31861ff847298bf) (w 0x1f02631c4c50d15 0x2a632c70f0a6e 0x201436643a7874e 0x31a631e859698cf)) (q (w 0x1a4c381880b0da1 0x31b603a847298d7 0x2f263ea87d31791 0x31be37d86f51521) (w 0x7aa638c43b0d89 0x2e40794c73817e 0xf2e1e883ca98eb 0x122a1e8c68f0d81))) (q (q (w 0x191456f4c7788aa 0x31ee3b3886e98f3 0x1b0a63ec03b0375 0x320621d8c7f8d1e) (w 0x320e3978813109d 0x32164a683031315 0x122a643cb8f10cd 0x3aa644c5370e12)) (q (w 0x2572645c05b00c2 0x2532646ca910606 0xe6c1554c8f8a26 0x10cc6284c918746) (w 0x304e08b8c1298a3 0x1612649c6930d95 0x11546444c958876 0x21a43c28b8e9913))))))) (q (q (q (q (q (q (w 0x2db44784c9790da 0x32662088b6d892e 0x326e37f86fb14bd 0x211c64ec7e50d5d) (w 0x21ac3ee886c993f 0x298c2028a9490d7 0x32863198ac290db 0x93601d82c30499)) (q (w 0x2b32358c4f90d61 0x1846034acd807a 0x2fde0308bf6980f 0x9321a7c227069d) (w 0x8a4194424d844a 0x1cb6396882e8653 0x1e423cbc7290f2d 0xfe422f47918e52))) (q (q (w 0x1e4e394879288bf 0x1a5222ec3f908b9 0xfe422d469587fa 0x10a61fb842888b7) (w 0x10aa218c3f70861 0xfdc216442b87ee 0x10be1fb842e885b 0x9aa2cec5bb0b39)) (q (w 0x89c137426b844e 0x9b6113826c84df 0x1d823cac7290f29 0x1c9c3af47618e4e) (w 0x1c9e39387648ebf 0x92a124c2250491 0x89c572424b844a 0x1ca63948c268ecb)))) (q (q (q (w 0x1d223a1c71f0e85 0x1c7c3a347498e3e 0x1d1638f87448e8f 0x96212bc22104ad) (w 0xfbc20942218442 0x10461f7841084b3 0x1122209c3f10889 0xfc4223444587e2)) (q (w 0x11263908778888f 0x1dea207c3ef081d 0x1c843bb47798e42 0x1a4639186908eef) (w 0x2d723bdc5bb161d 0x1fdc5df482f8ffa 0x2c3e1078bec95cb 0x32025aec7fd17ad))) (q (q (w 0x1fdc64f4bbf8dba 0xa961528b8897af 0x138a56cc4a715b1 0x168c5e944e38c5e) (w 0x2f4e3908c289713 0x2b52567c823159d 0x22540054ad58032 0x2236446800a912b)) (q (w 0xa72005c8930015 0x231c14e4893918a 0xa76465829c918b 0x125a463c8ff092d) (w 0x241424b48cb9202 0x2406483849691ff 0x1a4224bc909092d 0x249c34849059246))))) (q (q (q (q (w 0x24264908690920f 0x1a42490c9250d21 0x251c4104691923e 0x248e4a58820923f) (w 0x2082492c9491041 0x250c46f48219282 0x249e4a1893291bf 0x231a449c9431125)) (q (w 0x250c34848c79286 0x20864a188208d23 0x2312446c9451119 0x251446548c5928a) (w 0x24264a289089197 0x23c245fc93f117d 0x24fc47d48f1927e 0x241649f890491f7))) (q (q (w 0x2a479c93911e5 0x24e414e400b9272 0x23fe49c88fe853b 0x23d245cc91b1171) (w 0x246c48748f59236 0x225648d8894921f 0x23a2480c91b1201 0x23ac45848e991d6)) (q (w 0x230e47588c29163 0x2372453c8eb114d 0x23ac45d48dd91d6 0x235647588d49177) (w 0x7a250c4a1003d 0xfdc00f43fb87f6 0xfe61fc801e87ef 0x7a1fec3fd003d)))) (q (q (q (w 0x129c00f449b8936 0x23ae4f9801e894f 0x7a48dca47003d 0x28fc00f4933947a) (w 0x24fe528801e9273 0x7a4a0ca53003d 0x288400f4943949a 0x251e524801e928b)) (q (w 0x7a4a4c979003d 0x283400f494b9486 0x7e4ce801e92f3 0x12aa00ec01d0955) (w 0x4c255499d93a6 0x6600c84aa8027 0x1a52255c9e31339 0x8ac1fe46958456))) (q (q (w 0x241e111890687fb 0x1a42490c2231241 0x88c48446918446 0x88e11189049213) (w 0x246a475c9cb11d5 0x2754499490593ba 0x24ce4eb89389237 0x250249cc9e9127d)) (q (w 0x27944a1493f93d6 0x250e4e889449283 0x25224a2c9df128d 0x276c4a5494792de) (w 0x252e4e689789293 0x2b6200fc995003d 0x1bf46204979893a 0x274e4048ace933b)))))) (q (q (q (q (q (w 0x300a4f1c00d15a9 0x8d435149e9846a 0x8d4595833493e7 0x155420e83fa941b) (w 0x28863fc85770aea 0x28f637f86f514b1 0x28fe190831f16d1 0x290e19d83370466)) (q (w 0x291e12f880d0da1 0x292631f86490031 0x1d84526c2c91095 0x15d426487e714a3) (w 0x15f62be87f90aee 0x294e2a183ff0af1 0x2b3e090812b11d5 0x2b56507843b1429))) (q (q (w 0x162c2a6843d111d 0x18ac4804ad98b0e 0x1da450a4b2b8c62 0x1be452c4bed9432) (w 0x1bcc5114c038dda 0x1bb454d4c279456 0x29444234c298db6 0x31062b984c914a3)) (q (w 0x320637c85130f55 0x15ea64fc2350669 0x1f2464f4ca387fe 0x23b42074ca59872) (w 0x1a7c3e2883a994f 0x15242a38b669953 0x32ae287847296cf 0x2cb2656cb4d066d)))) (q (q (q (w 0x2cb6426884b057e 0x2da6129825516d1 0x9f2657c82310d1 0xaaa658c22d049e) (w 0x2d1a659c3130616 0x142c24b4cb58c32 0x1f9c2cd4cb78a02 0x32ee30d86729973)) (q (w 0x2094328855716e5 0x15640ad810c997b 0x28c44e88cb2997f 0x8544cd4cc192ae) (w 0x24bc3a44cc392ae 0x151c2b54cc59202 0x33262f88568998f 0x17c4665c6190ce5))) (q (q (w 0x333e4038cae999b 0xece1d982970769 0xed651c83c71371 0xed41df83c11391) (w 0x33462f88cba876b 0x7aa669c06d0505 0xf1c6674cd58172 0x332a66bc8750cb2)) (q (w 0x132c0574ccb8bea 0x336e227848499b3 0x33763fd81310aed 0x215a66fc44b10a1) (w 0x33863d18c839906 0x257c4a2809d01e9 0x1144229847b0902 0x4c00c893e99c7))))) (q (q (q (q (w 0x20c07a4ce5955a 0x21d46574ce7813a 0x31d603d8c7499d3 0xeba675c3c707d9) (w 0x1afa676c8e9103a 0x33c63478cef8ed2 0x216a679c50b0cf1 0x1c843d14cf58756)) (q (w 0x11444d44cf78e3e 0x1da43d14cf9933e 0x8540ff895099f7 0x2c2e0b08b0a99fb) (w 0x1c7c392883d1551 0xe5646b839499ff 0x340639885ff1951 0x32da681c52f19cd))) (q (q (w 0xea41f64d05902e 0x132c01e842c9a0f 0x342e392883a9a13 0x20fa686c6570b2d) (w 0xe2e1c58d0f9032 0x2162571c80115c5 0x15a2688c2d305ae 0x2172689c3f307de)) (q (w 0x2c2268ac2d305ae 0x24ac3a34d1790ea 0x33aa68cc71f118e 0x224c4684ceb90f2) (w 0xac3514d1b860e 0x242e463890a9a3b 0x347e40584510b29 0x23da690c2b30e8d)))) (q (q (q (w 0xfbc015840f074e 0x15442db85989a47 0x310e1e78c429a4b 0x32ba693c87116c5) (w 0x1df45b14d2987a6 0x34b6391869e9a57 0x342a697c871199d 0xac44214d0b8e3e)) (q (w 0x1cf420588989a63 0x34d60ff8cea9a67 0xf4269bc0530d85 0x1a7a69cc2d705a2) (w 0x137c35f4d3b8d1e 0x34da69fc4d91a7b 0x19644e34d3780a2 0x350e257840e9a83))) (q (q (w 0x2ad26a2c4b31a41 0x1df43e04d419a82 0x3526347869c9a8f 0x34726a5c18103a9) (w 0x13f44814d1d846e 0x353e43f8a329a9b 0x12f43514d51946e 0xebc42c4d53896e)) (q (w 0x355e3f4884a9aab 0x1c7c69088cf1261 0x1c9439088569ab3 0x21d443f8ab29ab7) (w 0x2ac443c8ab49abb 0x12f434e4d5d9aba 0x35863be886a9abf 0x1c246b1c4510d95)))))))) (q (q (q (q (q (q (q (w 0x15442bd4d658efa 0x35a632c89b89acf 0x215a6b5c72f108d 0x188c33b8d6d89ae) (w 0x34b638f8d2c9adf 0x35c639f82b11079 0x28e26b9cbaf1079 0x13f42384d699ad2)) (q (w 0x35de02183f69aeb 0x1f426bcc8390d45 0xb546a54d7b8d1e 0x1cfc5b78d709a97) (w 0x35c6132835096df 0x24126bec02904fd 0x35fe009801d0032 0x359a698c2b31a61))) (q (q (w 0x16dc57f4d8187fe 0x21e41f64d838aa2 0x361e1d4885a9b0b 0xd426bbc2251aed) (w 0x1a42cf4d8982c6 0xc6c4ab4d8b86a2 0x24dc3bb4d8d9466 0x3646311885a9b1f)) (q (w 0xd426c9c81d10b1 0x741fc4d95849e 0x12bc2598ac69b2f 0x325c18a83ec9b33) (w 0x366e43c83c703fe 0x3676480892f0e89 0x24f43bb4d9f8572 0x368e40b883e9b43)))) (q (q (q (w 0x36963c082650d99 0x166a6d3c7e510dd 0x36a6407845302ca 0x15a26d5c5510b3d) (w 0x209c4274dad8a8e 0x21e41dd8c969b5f 0xc341dd8c869b63 0x20ea643c879062a)) (q (w 0x1df46024db38e7a 0x21e43be8c870e12 0x16dc2a88d1e9b6b 0x36de3b388569a3f) (w 0x36e638484510915 0x21226ddc8271091 0x646bb4dbd8ea6 0x36fe009842c9aef))) (q (q (w 0x167a6e0c0191285 0x18644804c4b9896 0x18644814dc38c46 0x151c6644dc58c46) (w 0x2ab400e8ce49993 0x299432c89ba955b 0x371e39887aa99cb 0xaaa286c50d0cf1)) (q (w 0x167a6e4c315061a 0x17fc51b4dcb8866 0x17fc39888989b9b 0x112c2298d969b9f) (w 0x7400c89409b2f 0x4941fc4941954a 0x374e2a88ae29ba3 0x12226eac8171075))))) (q (q (q (q (w 0x122a6ebcb310862 0x1a526ecc07b0a76 0xdc24146958e56 0x10c4241472b8916) (w 0x49609285789bb7 0x2d8c6eec2f30f25 0x1642424ddf999e 0x106429784849bc3)) (q (w 0x5942cb4de38106 0x15641fd4de588a6 0x37a640a88569bcf 0x219a6f5c0a50375) (w 0x1d4456e4ded8f0a 0x37c605f80f09bdf 0x15a25cdc8131735 0x10dc69e4df38d36))) (q (q (w 0x37d6264842c9a7b 0x104a69fcd3f0ced 0x23d44974df780aa 0xac6fcc7450822) (w 0x2b1a6fdc56b0572 0x1afa6fec73d0816 0x34fc6ffc4d709a6 0x3cc01880f09a7f)) (q (w 0x380e31286769c03 0x3592702c64f0b29 0x1d9c3604d65900e 0x20fc40987c510de) (w 0x3826278845c9c0f 0x19c277859308b5 0x383608481989c17 0x2ba707c5110ced)))) (q (q (q (w 0x384607880f30062 0x3d25e3c5af178d 0x1a22057c087015e 0x38563258e138a3e) (w 0x79c0f282f10199 0x385e277845e819b 0x211a70cc80917a1 0x18542c24e1b90fa)) (q (w 0x387e3a588469c3b 0x3886402877d190d 0x316a711c05d08b9 0x1d343e14c5b80b6) (w 0x389e0ab85989c4b 0x2802714c6070ce5 0x9b2715c9fb0dda 0x38b603482ef0d92))) (q (q (w 0x19da717c87517a1 0x2fc0f14e318a1e 0x38d628a87aa9c67 0x1afa71bc07d07f5) (w 0x217271cc76b086e 0x1b9c4fe4e3b8ed2 0x23b42084e3d93ea 0x1d644274e3f9112)) (q (w 0x30ae6158ab89c83 0x1aa2721c6f91401 0x15442cd4e458d26 0x39261d285ce9c8f) (w 0x215a725c2f90f49 0x138c2724e4d8ede 0x393e3b7843509c7 0x15ca728c5510ae5)))))) (q (q (q (q (q (w 0x9b2729c5c30836 0x14dc3e14e5585c6 0x16b4202856e9caf 0x1a3c36c869e9cb3) (w 0x7740ef81b29cb7 0x77e40a885883bb 0x16ec72ec5370d11 0x176c2f0856a9cbf)) (q (w 0x398634987f08bc3 0x1062b980410aed 0x21aa689c5ff1a25 0x7cc5c84e638f0a) (w 0x2bb62e28aec9ccb 0x399e29b85bb0d01 0x39a6097841d0ae9 0x21f4735c53d0d0d))) (q (q (w 0x39be22686ca9cdb 0x1a82738c8050f12 0x1df44324e738dea 0x202c6b14e75900a) (w 0x39e6324886a9cef 0x202c2cd4e7b8f06 0xfbc11a8e729cfb 0xb141244e7387ea)) (q (w 0x3a061d2884c9cff 0x212a57fc80b15fd 0x21d43fb8e83874a 0x3a1e20d85789d0b) (w 0x3a263c1865b10d5 0x376a745c7f9109d 0xe8c4244ddb8e56 0x3a363ac87f71046)))) (q (q (q (w 0x5d2747c757109d 0x3a4609381bb0062 0x3a4e2cc84ef0b35 0x1a1a74ac7670d7d) (w 0x82c3444e978432 0x165403385989d33 0x3a760b0859e9d37 0x1a0274fc74b0d51)) (q (w 0x21a2750c4fb0c2a 0x15d26eec8651bba 0x3a9619b8ea3821e 0x2c1a743c7fd1d0d) (w 0x15442db8ea78ff2 0x209c2f681969d53 0x1fe409485768bdb 0x3ab62a885b91d57))) (q (q (w 0x1232757c3eb02e9 0x13ec3374eb18a42 0x387e3fb8e1e9d67 0x1a12631cc631099) (w 0x3ade4408eb5843a 0x3ae60ba835f0275 0x1a1a75dc52b0d05 0x106c2ba4ebd8c9a)) (q (w 0x15da760c12d1d7f 0x1d2c6dd4ec38aaa 0xb9617287be9b77 0x1ab2762c5551d0d) (w 0x18f45a44ec78d26 0x2c9e4408b269693 0x392262cc7f718b1 0x13ac4354e498ff2))))) (q (q (q (q (w 0x3a6c1fc4ec989d2 0x15cc3f388469d97 0x1fe426184c51d9b 0x3b4604284849d9f) (w 0x3a62769c2070cc5 0x155c74d4e998c9a 0x3b5e2ac8afe9dab 0x1c6276cc0a501e9)) (q (w 0x13a4242471984e2 0x5542cb807d1db7 0x3b7e22e85949dbb 0x3942760c5c91d81) (w 0xea41a84e518836 0x3b8e1ab8a1e9dc3 0x308a772c5570b31 0x1f9c6114ee79046))) (q (q (w 0x1ab473f86a69dd3 0x123273fc7d90fd6 0x4847624eeb8a6e 0x3bb627d86869d8b) (w 0xd42777c87d1635 0x21c44234ef1901e 0x3bce3fb88230e96 0x2b7277ac7f90ae5)) (q (w 0x12743304ef790e6 0x2fce4078bf29df3 0x33be1fa83f119dd 0x2f6277dc2c30491) (w 0x3b8c4bb4bd99012 0x3b8e041848492ef 0x120c39584c90861 0x4c00e89329dfb)))) (q (q (q (w 0x379a499ca6b0032 0x202c2cb859908b2 0x1e0418487ba94d7 0x16226f3c84d073a) (w 0x17422f4eff8a8a 0x3c06241848d09e2 0x116a781c8050d95 0x3c1636686cf1016)) (q (w 0x3c1e25e85db092d 0x2dda6c1c80b1b05 0x20143694b77901a 0x10c1244f098efa) (w 0x3c363498a469e17 0x213271cc6e31c71 0x36ba787c3a510fe 0xe9a6d7c2ab073a))) (q (q (w 0x2eca788c1130232 0x744a34bb38bfe 0x26264c480130032 0x65a5a4c5571691) (w 0x14ac00c4f1386fa 0x1be454d4f158a3e 0xf2c70c4f178dce 0xde61bc82aa9c33)) (q (w 0x3c6642588470592 0x250655280131281 0x394251fca3f066d 0x155c7024aa58ffa) (w 0x3c4c0f24e05900e 0x2d461c88b509ca3 0xe3c41f4f13902a 0x14440f986769e37))))))) (q (q (q (q (q (q (w 0x3c363838f0c9e3b 0x1e4a78fc2b71085 0xcd2790c2f509f2 0x111a78fc38f1e3e) (w 0x1cc434f4f2389a6 0x3c9e0ab859a9e4b 0x30b26e9c5b71ba5 0x2c042c34c2d84ca)) (q (w 0x15442db8e869e53 0x1df44028bd09e57 0x22b64568cb69e5b 0x11b26b1c6931ac5) (w 0x18544354f2f8972 0x13242154f318ece 0x21bc3f3859e9e67 0x3cde30a8c109e6b))) (q (q (w 0x3ce640a861f10ad 0x3c1636784e71e09 0x116a79dc4630cdd 0x273a79ec6cd09e2) (w 0x1d9c3d149cf86ae 0x1ff420d857a9e7f 0x291e79e8a469e83 0x1a9a4b6c9cf12d9)) (q (w 0x173458c49cf898a 0x2cfe1c28b3e9633 0x3cf626682cb0ec1 0x236a7a1c5fd19e5) (w 0x3d161cb841111e6 0x2fea7a3c7e70af5 0x1e146484bfb821e 0x3d2e274868a9e93)))) (q (q (q (w 0x7aa7a6c4b10c25 0x170c3454f4f82be 0x20346164f518a6e 0x3d4e1918382985b) (w 0x3d5640483c11c5d 0x1e5a76bc14b1dad 0x3d5e3dd87c309d6 0x3d663a9877d1c31)) (q (w 0x1f0a7adc7531099 0x2bfa7aec7510a62 0x16d42bb4f5f8b82 0x19ca7b0c5510ff2) (w 0x2cd27b1c1a7033e 0x1ff46844b35874a 0x3d962bb81bb0aea 0x88a490c3f51241))) (q (q (w 0xfd4483422387ea 0x1a461fa8690920f 0x35121fac3f51211 0x21d474649098f42) (w 0x3a364388f2c9a8b 0x3b12552c5b71549 0x170476b4ec58b92 0x2cd643f8b349daf)) (q (w 0xf4263fc6db18fd 0x1ff47294f2d8db6 0x36ee3fb8dba9ca7 0x3c1a3fdc7fb164d) (w 0x170c5104b278e3e 0x33c636c8cf09443 0x37f2783c6db1a75 0x1c7c6624dfd8c12))))) (q (q (q (q (w 0x36d64028db4998b 0x377a6d9c4b11b65 0xabc5b74ddf900e 0x3d9e2d98e3096df) (w 0x379a727c62f1c9d 0x340494de78e16 0x3c09e40918122 0x1f7c3694093826e)) (q (w 0x127c6da41378d9e 0x1b3e3048d32827b 0x3662369c5a51dfd 0x13fc7274d338c12) (w 0x1ba437a8a8a9b33 0x307e0818c1e9b6b 0x393e2f885fd092d 0x3bfe34782350d41))) (q (q (w 0x38f26bbc01d1aed 0x2d944bd4e3d98ae 0x3da636d8efe96cb 0x3dae5068b3f13e5) (w 0x3cf40dd4f6d8de6 0x11227b7c84d1e7b 0x24dc39088c90e6a 0x8ec19c4f7192da)) (q (w 0x38fe4b68e3e9ee7 0x39aa7bac87316c5 0x13244264e6b90ee 0x3de629c868a9eef) (w 0x1a1434385370ba5 0x34a64048d289ef7 0x1a3c7bec43b0d7d 0x3e062a18ca29eff)))) (q (q (q (w 0x35fa7c1c58508da 0x20243f84a8f951e 0x170c3404d7f9046 0x1443624f858a6e) (w 0x248421e87690b12 0x366424b8901074e 0x1a2a7c3c96d0f96 0x14dc2e18f898432)) (q (w 0x7441bb4f8b910a 0x281a0bec81f02fa 0x3409d4f8d8dea 0x246431c413b802a) (w 0x37427c8c8cb1f1f 0x11dc2bb41338266 0x167a099c1330af6 0x1e9223bc8070aae))) (q (q (w 0x17dc2b44dd18ed2 0xe9c71f8f93892e 0x2e842b44f9592da 0x229408d4f978c12) (w 0x3d9a7ccc96d1112 0x188453d4f9b83e2 0x187c4e44a7b8c4e 0x297a4deca7b137a)) (q (w 0x29ee6018a910de6 0x4da601c1f11c51 0x16a42c34f9d8f16 0x25440fa89929f3f) (w 0x7c40f9894e92a3 0x144452f495192a2 0x3d2c3424fa18a2a 0x201c322859e9e97)))))) (q (q (q (q (q (w 0x3e9629886869f47 0x3bd27d3c7c71c99 0xacc6624fa98b6a 0xde27d5c7a30f52) (w 0x6cc0da82f1058e 0x2c7a178c1e7162e 0x1a8434f84b90e6a 0x114460e437992da)) (q (w 0x10747714b179016 0x206c31488569dc7 0x3ebe47e84469f5b 0x25b4314862f163d) (w 0x14cc29380129f63 0x3ed64398d289f67 0x3ede5288759108d 0x3ee63eb87eb0af5))) (q (q (w 0x3eee33b84b10ce5 0x290a5e9c96d17a5 0x25b45b44a4392da 0x22264b6888896d3) (w 0x2232005c96d0015 0x25b45b3488d92da 0xe9e4b683a696cf 0x2252447c96d111d)) (q (w 0x25b4466489592da 0x233e4b688ce919b 0x224a464c96d1191 0x25b4462489392da) (w 0xa764b6829c918b 0x2c7a56cc96d15b1 0x25b468d4b1f92da 0x348e4b68d229a37)))) (q (q (q (w 0x28fa6acc96d1ab1 0x25b47884a3f92da 0x3c4627e8b1e92db 0x3ef64c7835b146d) (w 0x3d347dfc8ff1229 0x358e3828d629e9b 0x7527e0c43f0d85 0x50c2c34fc3816a)) (q (w 0x97c38386cc9f8b 0x12e43a34fc78d26 0x8d43478eff0d3e 0xb1415e87bc9f93) (w 0x3f36444889a9f97 0x223c46688af1a95 0x22fc12b4d4b912a 0x18bc42e42579192))) (q (q (w 0x3f4628787a89f9f 0x1f4448f861f10b9 0x4c00c8948923f 0x125a541ca83003a) (w 0x16a45b84fd3874e 0x3f5e40489749fab 0x25a27ecc21507d9 0xf044ba4fdb9c92)) (q (w 0x203c0ae85989fbb 0x7640dd4fdf8ab2 0x8d419c41b98372 0x2d565aa898c9fc3) (w 0x16127a4cf491c5d 0x1fa45a74fe38b56 0x262c647897a969f 0x8742df868a991f))))) (q (q (q (q (w 0xb2c16481ba9fcb 0x2e8e1138ba29fcf 0x3aa5f9c15717e5 0x3fa60408cb3013e) (w 0xafe16482bf07d9 0x1dbc42b84d50f45 0x18bc21a8fe29fd7 0x10f44b689069fdb)) (q (w 0x22344544fef8876 0x187430b89029153 0x182c08b8bde9fe3 0x3fd61e5886e9fe7) (w 0x15d27fbc4011fa5 0x10740958ff98b92 0x15d401984849ff7 0x93c61d4ffd883a))) (q (q (w 0x40064068fc69fff 0x1b32801c05d08b5 0x23ec22350058e06 0x116474e50079206) (w 0x2b4e40a8ad29d3b 0x28c4804c3571311 0x127e24f84a9094a 0x2332252c739163d)) (q (w 0x10ec23644a98712 0x402e10f868a9463 0x7aa806c80510cd 0xe9c7d7500f841a) (w 0x404640a883a9f5f 0x2f2e1a884331795 0x1a9a809c80d0daa 0x1f4280ac6a91e16)))) (q (q (q (w 0x201471750178a9a 0x49c08f83f89c5f 0x3ea280cc20f02ea 0x15440204fa98aa2) (w 0x313c2bd501b8ff2 0xad415c869e989f 0x407e16f8b1ea03b 0x40860db80390369)) (q (w 0x408e18f832116d1 0x23f2812ce9b1dbd 0x101477f5027874e 0x40ae1198282a053) (w 0x1da615c43b1855 0x17dc41d4fcd9f9a 0x5442cb502d902e 0x166c7118174a05f))) (q (q (w 0x16c144826c9c47 0x40c6467893c8513 0x2c7a819c06908b9 0x205441e50358eda) (w 0x40e644a88c0a06f 0xcea81dc5f317a5 0x9cc360503d845a 0x410630f866ea07f)) (q (w 0x1172821c50f0b4e 0x8d4792504580c6 0xfc1244f258d1e 0x41262f9866ea08f) (w 0x215a825c31f0669 0x24aa826c6230ee6 0x242c28e504f9126 0xc940ac8be69217))))))))) (q (q (q (q (q (q (q (q (w 0x110c63f41598aaa 0xb641404be784aa 0x414e1d2884ea0a3 0x415640b85db1075) (w 0x415e40c83891079 0x2c7a82cc7711191 0x2054608505b8562 0x1ea415987a2a0bb)) (q (w 0xdda830ccb720bf 0xc7c1bb417f82fe 0x41962fe8678a0c7 0x1e8a833c4b10f55) (w 0x41a639b883b0962 0x3e5a835c7690d89 0x16947cb506d8a8a 0xdc2ba506f8a8a))) (q (q (w 0x41ce4408e80a0e3 0x1b1283ac12f17c1 0xf40dd5077849e 0x41ee29e87bea0f3) (w 0x1b0283ec4051419 0x1da4608907f8f8a 0x420e03a8470a103 0x3ca842c5f3163d)) (q (w 0x180c2865087810e 0xb6416f86c08a1b 0x9f418e8d94a113 0xae43d54d95866a) (w 0x4236287866ea117 0x121257ac40515e9 0x464447508f88a6 0x424e26d87a8a123)))) (q (q (q (w 0x111c02680550501 0x137c26a87a8a12b 0x3ed63268fb4a12f 0x23f484a8f232125) (w 0x2b142c28053074e 0x1622849c5a50a8a 0x357c2b4509589b2 0x136c2244d5f8816)) (q (w 0x3c1c13983d118fe 0x34e4498893d1a42 0x23dc2088f9298ff 0x3e4e26d8de89a43) (w 0x184284cc62f0b0a 0x174284dc8ff122a 0x174624484870a6e 0x42763be880516c5))) (q (q (w 0x1842695c80d1a55 0x3c8c2c2509f8926 0x428e3268e6aa143 0x15a2852c5f71b45) (w 0xd4c51c50a78816 0xa0c1688220a153 0x15413f50ab84fe 0x213c4098856a15b)) (q (w 0x42c646190aaa15f 0x26fa859c7a31545 0x1f4285ac1ff0432 0x119c71f4925924a) (w 0x6140f150b7804a 0x42ee6088faea173 0x236e1cb829d11b5 0x37a46ad84db163d))))) (q (q (q (q (w 0xe8464b50bd87e2 0x41b424b4d9b9b36 0x41b6314862f102a 0x147c29c80130155) (w 0xb2c3ab88250ba6 0x212c34381bb0d0a 0x220483983a50fee 0x41b285fc49f0432)) (q (w 0x1afc855506d8b4a 0x2c7c46284df117a 0x430613f828305a2 0xd422e8c7090ba1) (w 0xfb43ee8b2d172a 0x127c3fb88811096 0x2b0c16f90bc972b 0xa4c1cb50bd9bd2))) (q (q (w 0x1c2429b8482a187 0x431e1a98974a18b 0xd5c4a150c992e6 0x433631f8988a197) (w 0x241a867c8231c3d 0x42c613f86bb2162 0x29fc54287051e11 0x434653e8a571512)) (q (w 0x434e20384351fa5 0x282228cc3030a31 0x435e1af90d586ae 0x317e382869318bd) (w 0x2c7a86cd0d72191 0x1f4286dc44104a6 0x317c54d50dd86da 0x264262fca9114be)))) (q (q (q (w 0x437e4b9898f15e2 0x1b42742c8231d09 0x1cbc3d150e184d2 0x35f60118d7ca1c7) (w 0x439601180290505 0x253c4d682072145 0x428a873c9a51326 0x25344c5896b042e)) (q (w 0x43a64c0899112d2 0x428e4dd90a312b1 0x43ae39287230fa1 0x428e43b8b192145) (w 0x43b61a9835f12e9 0x1e8a877c8bd2155 0x2322878c4d309b6 0xac419d50f385f6))) (q (q (w 0x207467a50f5845e 0x43d468a88c899eb 0x136c40d8496a1ef 0x42da87cc85d10b6) (w 0xcec14187cd203a 0xeb4464822f0672 0x43de67a90f721f2 0x326287dc2b30505)) (q (w 0x10ec22087691f5a 0x43fe60890aaa1fb 0x1a8c50682b9072d 0xcd41d68bc0a203) (w 0x440e46c83971192 0x434c7f7881b0fa1 0x44c2a284050802 0x24264848282a20b)))))) (q (q (q (q (q (w 0x120a883d0d512e5 0x44262e685370e1e 0x27a419d82b90e8d 0x43dc454510b846a) (w 0x14c4bb83a7111e 0x12dc4c38ac50b0a 0x15142d2856b0ada 0x2e543fb8d56a21b)) (q (w 0xefc10689831aaf 0xcdc4b58235070a 0x4fc19081410672 0x43fa887c96f1102) (w 0x3bbc462898b117a 0xc7c1c282b105a2 0xa0c13f89830f92 0x103401283390676))) (q (q (w 0x25d4887910d0466 0x261c562858500a6 0x43fe2a285a50ada 0x2614855806d0ba1) (w 0x2e4c7838f6f12f6 0x15744088697046a 0x204c6c38b948ba3 0x22043fb884b0fd2)) (q (w 0x159c2e84b9592de 0x260c11a86a307fe 0x43c4408975172a 0x223445e83a50432) (w 0x1cbc4bb81130232 0x43fc08b896920e6 0x14c219813f0afe 0x2b142a285a50b0a)))) (q (q (q (w 0x15b425b90f68ba3 0x14c1d3888f0ad6 0x2b142a285a50b0a 0x43de1ab8a2e972b) (w 0x14c4bb8b951151 0x2b142a285a50b0a 0x43fe1ab8a2a972b 0x3bbc886c3571465)) (q (w 0xda4464510fa1fe 0x1f445fc885b0446 0x43fc3fb884b1026 0x8bc1c2910f21fa) (w 0xc8419c8337046a 0x22042c28977172a 0x16942b5856d096e 0x8825fcd0f70a8a))) (q (q (w 0x231488788bd1822 0xc7c1c282b105a2 0xcec141827f0f92 0x8cc20680250672) (w 0x161402990f717f2 0x15142d2856d158a 0xd5c2e68b9e97f3 0x125a87ec21d02ea)) (q (w 0x9fc22086bd1f5a 0x102c87e806d2156 0x220411a8f6b0d2e 0x267c88489aca223) (w 0x44241d2910ea213 0x3ebc67d9109a1fe 0x104424784af0972 0x45c21983ff220a))))) (q (q (q (q (w 0x25b447b81130232 0x444e1ab899aa20b 0x2172887d10f074a 0x33d446483ad0ee2) (w 0x223c08b822f221e 0x223445e90f72222 0x43c4b681130232 0x15142d2858500a6)) (q (w 0x42aa88acac5027e 0x42ea88bc4670876 0x445c2089109091e 0x10cc1ff91050f92) (w 0x43dc88888f7022e 0x44c08c888d117a 0x1614029810f12da 0x2b1409f85450b4a))) (q (q (w 0x3eb425e8610a177 0x9f411086bd1ba2 0x33d488182930602 0x445485d8569221e) (w 0x4fc87b88a92222 0x223c08b810f1062 0x223445e896d122e 0x16942c280530232)) (q (w 0x2fe40898ac50a8a 0x3947e64bf992ee 0x43645fc85d0a177 0xce41908b948ba3) (w 0x15142b68235081a 0xd5c5144bf98b4a 0x1744882c9812207 0x17dc1c490bc8ba3)))) (q (q (q (w 0x44261ab8a36a17b 0xcdc85e9111931e 0x15b425b85850642 0x42f62a285a50ad6) (w 0x44563908de91551 0x436c6f485f9072d 0x22fc46b90ab0d7a 0xb4487a88c91126)) (q (w 0xcec13f8283063e 0x14c11980250672 0x15b425b8ac50b0a 0x44662a285a50ad6) (w 0xc8419c822f2179 0x44544bb9119172a 0x240c2fb85e6a17b 0x37a47cb81cf09b6))) (q (q (w 0x22a488888151586 0x42f408c8113111e 0x16942c2805312ee 0x42f688a8ac50a8a) (w 0x4362035c0b900d5 0x42aa2e8c5d1217a 0x9fc46490db117e 0x134c0e38676a17b)) (q (w 0x2ae464c5115a1f2 0xda442d511b957e 0x23741cb511d903a 0x44742ff8d5b1c9e) (w 0x447c21a8f44a23f 0x2e541908337223a 0x16144bb8233045e 0x2fe42fe856d16fe))))))) (q (q (q (q (q (q (w 0x356c2a2856b0bfe 0x44645ca4bf98b4a 0x25dc5fc83390642 0x44547274b959ab6) (w 0x43e25fccd5b0bfa 0x19cc33781c7095e 0x25b44548bf90ad2 0x25dc5ca81190226)) (q (w 0x16942c280531ab6 0x174486c8ac50a8a 0x2e7c8678a328ba3 0x3d644e94b959472) (w 0x27744d38a8b1522 0x2a124e9c49f152e 0x27944d6839d1622 0x1fdc5eb874b1566))) (q (q (w 0x127c1ff8b9513a6 0xa0416e87a693a7 0x1a4c78147a785fa 0x2702588c7030efa) (w 0x28ac53e8a971f6a 0x2fe687b8986972b 0x44427a2c357131d 0xb3c3d38d5d13a6)) (q (w 0x1f443a4831f1192 0x24842ee85f90bee 0x118421d90d308c6 0x225485b8e3f1262) (w 0x8d411783a7111e 0x25dc2a2822d0466 0x436c84947a7896e 0xe5c17e85f904fa)))) (q (q (q (w 0x407441c87471192 0x22f488b8e3f13d2 0x223c446893111b2 0x15ac2b684b7074e) (w 0x15142d2858500a6 0xc7c3e6833b158a 0x17dc1cb49d38672 0x224c85e88d70bf2)) (q (w 0x9fc14190f505a2 0xcec18f89d3004a 0x4fc4bb87a70672 0x14c2b5856d096e) (w 0x2b142a285a50b0a 0x23cc21a84108f4f 0x18444898915118e 0x240449048f3896e))) (q (q (w 0x274e21a843b122b 0x326447684410d21 0x20dc3e889d30822 0x392479c4b711e6) (w 0xa043d280770a2e 0x3ed61ab8a389eb3 0x1fdc2e790cf9322 0x23cc2fb9111172a)) (q (w 0x2e561c289770a8a 0x10d44e989011249 0x208449087d0924b 0x326447688f50882) (w 0x17e41c389250822 0xcdc11a8b951826 0xc19081410672 0x15b425b89770f4e))))) (q (q (q (q (w 0x15142d285850ad6 0x174486c8bf9158a 0x1e9e1098b188bf3 0x266a410c80906a1) (w 0xf045e84b95874a 0xbf446450f79012 0x12f43a451158602 0x18242fb8902a233)) (q (w 0x44861e08820a23f 0x28ac891c3571305 0x36561e08d94a24b 0x1aaa17fc2ff21e5) (w 0x288a879c74b0e1e 0x44a64bd912786ae 0x2602895d10d1315 0x7e47e1512d86ae))) (q (q (w 0x25d487e8a28a25f 0x2b1409f8d94a1fb 0x3f3413f4d959012 0x223c46482ff05a2) (w 0xe24825513192ee 0xdb46bd8220a097 0x3f348554d7b852e 0xd4c1ab8972a267)) (q (w 0x427e247909ea26b 0x12c42398075225d 0xdd4308829706e6 0x44de48b85dd1246) (w 0x44e616c82db03a9 0x9f416a82d303a9 0xec47e1513ba272 0x177c0c04fc3a276)))) (q (q (q (w 0x42ac03a81f91f86 0x44dc3e8831f0662 0x10d421d8fef223e 0x238c4b685450b0a) (w 0x223c45b88af1146 0x25dc08c888d117a 0x44de2b3811717f2 0x2c47ac81c705c1)) (q (w 0x223444e82811f9a 0x7e40ea513d92ee 0xb5617f82d505a6 0x26c45b88c9227a) (w 0x44f64bb888f113e 0x145e28b80e1060d 0x9e428b85190f45 0x5f41bb81c71eb2))) (q (q (w 0x1aec35c913d052e 0x26c2ee85df0fa2 0x234c44f86110e92 0x3ebc446889d111e) (w 0x5f64bb8053213e 0x2c417081c701c9 0x2c64bb82811f9a 0x6043e886b905aa)) (q (w 0x22bc4918b691192 0x25dc029888f116e 0x6fc85d82808a2f 0x1f441bb86bb039a) (w 0x38a28cc05312ee 0x2d20e2c1f9038a 0x9d40e281d501ce 0x14643e283750d82)))))) (q (q (q (q (q (w 0x3ebc44788b71146 0x2d614b897700a6 0x1f447e686bb0501 0x71c0e8837301ca) (w 0x3ebc3d58449016a 0x2d614b897700a6 0xdcc2248303225d 0xa5c3e886c106ea)) (q (w 0x71c0df837681cf 0x7440e683768893 0x1e8c183844901c2 0x9e407387c50d72) (w 0x145c14b80b504e6 0x12fc25e84b1016b 0xcc4199817d0922 0x24f44988911045e))) (q (q (w 0x223c46988b71146 0x14c48b909f1f5e 0x9f2070c0f912ee 0x39e4bb8b692262) (w 0x5f63d487430575 0x5f206cc0dd01b2 0x3640ea80d301ae 0xa0c13e8fcd0d7a)) (q (w 0x7e47e140d392ee 0xec406980d985fe 0xc7c19780e70526 0x223c45b88a311c6) (w 0x34e4bb8faf17f2 0x35417f836903a9 0x1aec7e6827d01b6 0x34c19a87d12162)))) (q (q (q (w 0x223c30885dd0bbe 0x25dc84f8faf17f2 0x39c06c82ba81a7 0x238c18f832f0302) (w 0x223c45b88af1146 0x9f206ccbf912ee 0x248c15887d10d76 0x3540ea40dd872e)) (q (w 0x3f3413e80d581b6 0xdac3e890b10d76 0x37406dc36d06d2 0x12fc25e80d9066a) (w 0x3ebc07080d30922 0x24c448b88a9213e 0x14c07c888f11b2 0x44e2069cbf912ee))) (q (q (w 0x2c413a80e1838a 0x2c64bb888f116e 0xbfc16981f91a95 0x20640c088c90162) (w 0x8bc198809b0fa2 0x223c45b88af113e 0x2612058c97701f2 0x44a458c870f1e12)) (q (w 0x434462f81ed10ee 0x424c12782212272 0x10cc0c082ff04fa 0x2fe444788af1152) (w 0x42ac7e690cf224a 0x1614029888d117a 0x25dc56285450b4a 0x110449080b12096))))) (q (q (q (q (w 0x17dc88f84d309b6 0x25b489b80d30c12 0x46444a888f1152 0x2fe4029897701f2) (w 0x2b142a285a50b0a 0x38414040b1822e 0x179440f88c905aa 0x8bc198809b0fa2)) (q (w 0x3fbc200911721a6 0x45c2a2846708c6 0x223c45b889f1152 0x14c08c888d117a) (w 0x2d204dc97701f2 0x8bc19883331086 0x234c45b88a3127a 0x25dc0298faf111e))) (q (q (w 0xe3c06e40b581f2 0x25dc44788d901ce 0x36419a80db01a7 0x12e425d8faf016a) (w 0x38fc2478491095e 0x25b405885690136 0x3e402981191152 0x16942c28bf912ee)) (q (w 0x26e08b8ac50a8a 0x177c14b8369225d 0x354c308910100ea 0x2e4c83e911f2156) (w 0x151421a843b080a 0x236445b88a312ee 0x20e484f40b1846a 0x27cc77f8a0d1f5e)))) (q (q (q (w 0x245c08c81170ace 0x430c11040b592da 0x43f417f827d1b2a 0x2364855806d1f9a) (w 0x4fc86782350d2e 0x2c405a8569021e 0x245c44688bd17f2 0x464454888f12da)) (q (w 0x14c2e8809b022e 0x17e456280f90b0a 0x3662d2854512ee 0xa0c6ca806d21f9) (w 0x3c1c07382b90566 0x4fc86782350d2e 0x2c405a8569021e 0x245c44688bd17f2))) (q (q (w 0x464454888f12da 0x14c2e8809b022e 0x17e456280f90b0a 0x36e2d2854512ee) (w 0x365419788350fa1 0x32a487e82ff0d32 0x42ac06c806d1f9a 0x433c11a869701b6)) (q (w 0x2d42b4810f027e 0x223445e8bf90162 0x22a4447896d122e 0x174404d81170232) (w 0x2b1407c858500a6 0x16942a289770bf2 0x9fc06a8fcc816b 0x35ec1b4836b16fa)))))))) (q (q (q (q (q (q (q (w 0x2c405a831f066a 0x22f45fc809b046a 0x22a4447888d122e 0x25dc08b811912da) (w 0x14c2fc80f90ba2 0x2b142a285a50b0a 0x2c63d183068137 0x2d685583031f99)) (q (w 0x10ec24b88c30441 0x26c86c40d5886a 0x3663fb85ce8137 0x127c4b7898f1922) (w 0x3761d289b081b7 0x15a4070c4b91085 0x5f6447911f1f2a 0x2aa20e2c87b1d79))) (q (q (w 0x2aac4d58a8d1d0a 0x74679d8568839b 0xc8449290dd066d 0xaee2a289d321a6) (w 0x17f4727896d0ada 0x74421a85450be2 0x1614029897717f2 0xb562a28ac50b4a)) (q (w 0x161416a85ff03a1 0x40aa0e8c5450b4a 0x248216ace3f216e 0xdb487587d12236) (w 0x23d411788dd072e 0x104419b833911ee 0x28ba001c0030642 0xb4485e8aab2242)))) (q (q (q (w 0x9fc18e831f049e 0xb5411990f50672 0x159c0018e3f216e 0x14c5bf813f12ee) (w 0x2b142a285a50b0a 0xe2fe85f103a2 0x60413e913b0441 0x75216ac31f0662)) (q (w 0x1f44491837506e6 0xa5c48f42d585aa 0xa0414182210662 0xb540e381f31f9a) (w 0x223c457800b1152 0x25dc07c888d117a 0x2afc26d84dd1242 0x161402980f9112a))) (q (q (w 0xbfc89942d592ee 0x22f4447831f0662 0x2c21b5c977111a 0xa5c0ea911903e6) (w 0x248c1ba8373052a 0x24c4454836b0fa2 0x2254490888f11a6 0x137416a897701f2)) (q (w 0x393c55f84d309b6 0x15b408c896d039a 0x2dfc4bb85f10006 0x15142d2858500a6) (w 0x19ba001c1d1158a 0x3e408c8e3f095e 0x25dc001856b0ad2 0x15142d2858500a6))))) (q (q (q (q (w 0x174404d81d1158a 0x134c2578d208007 0x342c337811912da 0xc2ff856b0ad2) (w 0x2b142c2805303a2 0x17444bb85a50a8a 0x2872001d0d90136 0x23641cb40b1a152)) (q (w 0xae4190831f111e 0xce419d85ff081a 0x25dc2b5856d13d2 0x1ea20e6c23516fe) (w 0x10d415c8747016a 0x3bfc50684d309b6 0x17f42b38e4f13e6 0x223445e896d1262))) (q (q (w 0x73408c811312ee 0x16942c28ac500a6 0x2d611a8d2d0a8a 0x7461418c7f2155) (w 0x4c1dd878310cd 0x212405587d30022 0x2e5410881b1166a 0x44844ba899b1466)) (q (w 0x448451b849f1046 0x75418e8177219e 0xae412783b1066a 0x1cbc15682950526) (w 0x3c1c7e48b7d0bb2 0x3c8c06f80d7092e 0x3440f9867109a6 0x4fc45481d11f9a)))) (q (q (q (w 0x24c447e82351a5a 0x223445e888f11c6 0x17446ae897700a6 0x25dc4b6810f16fe) (w 0x14c0e681190226 0x102c5c98585158a 0x151404d80b50ad2 0x3c1a06bc0030b4a)) (q (w 0x14547918fcd1212 0x2d45c980d70cde 0x23f40898119046a 0xc0e6896d1262) (w 0x161402989770136 0x2d656285450b4a 0x39c24b83892149 0x19bc39f84d31e46))) (q (q (w 0x17fc6fe8ca91726 0x25b408988fd016a 0x161402981cd0232 0x151411a8ac51a5a) (w 0xc04d89770b4a 0xf2c6574003a1b2 0x279451987591012 0x1fdc4118e1f108e)) (q (w 0x21c4542409b893e 0x13ec84140b590e6 0x2c64343896514c6 0xaea06bc8771cd6) (w 0x6c653180df887a 0x2a444e088711a51 0xe7474741cd9456 0x13e4790878b1282)))))) (q (q (q (q (q (w 0x79c0f5886f030e 0x26b440483d303f6 0x262c4f28a33138a 0x7343fb809b10e2) (w 0x9b20e8c49f1046 0x1e143be882100c2 0x2024434886b0fd2 0x28cc0a789c483ab)) (q (w 0x74404d88711316 0x40f45eb41cd839a 0x7463a58b1b070a 0x1e143d6839d1099) (w 0x20241098f750d0e 0x27745158a91134e 0x127c05a8a7d1306 0x100421e90d2852f))) (q (q (w 0x26ec6948a228577 0x16240a1896c85ab 0x151420082bb092e 0x173472e436b8226) (w 0x18c4315836a86db 0xf4c0ea81ea86d7 0x13ec63641d5829e 0xdac735868712ca)) (q (w 0xdb453181d5138e 0x2aa430a88770426 0x26fa109c117135e 0x264a1baca291a52) (w 0xdb43d383b1840e 0x42b216ac2d506ea 0x50c2c48375809a 0x18c4315849712da)))) (q (q (q (w 0x34a44b544498a8a 0x102c22482d512ea 0x8d430a8977080a 0x34a44e242d5822e) (w 0x102c16a84491466 0x18544bb80b51ed6 0x270a05ac2351a5a 0xb5643889b91a56)) (q (w 0xb54694909d1459 0x102c7f8888f17ce 0x34b430a88711ed6 0x6ea16ac621046a) (w 0xe7415589410152 0x614790878b09f2 0x79c0f5886f030e 0x20240a783d303f6))) (q (q (w 0x279451989ad138a 0x2d431082d51316 0x18544bb85a51046 0x44c08c8117021e) (w 0x12413f40b5893e 0xb561ba858900a2 0xdd624b8d53214d 0x35a231c1d12249)) (q (w 0x2a1c10e836d0362 0x118c55a8aa9131e 0x35e1ff8d5d12ee 0x2ac4548809b1565) (w 0x7440e68a968363 0x271c10281d486db 0xdb455a898f146e 0x6c406b862116fe))))) (q (q (q (q (w 0x15b42f083ff096e 0x357430a85450ad6 0x28dc1098a8681af 0x26c14b41b1931e) (w 0x18544bb912b0362 0x26e6ae8117219e 0x7520d8c6150399 0x2ac44d789c70422)) (q (w 0x18840d8898f146e 0x35c08b90cf0136 0x118a04dc6151aba 0xffc888912b10fe) (w 0x1d2c78740d78ada 0x73653e89a50363 0xa5e4b490bf1305 0x15fc2ae81cd221e))) (q (q (w 0x2a120e6c117021e 0x45c0e6898b221e 0x26c30f80d72222 0x24b204dc6150a8a) (w 0x1034190910b111e 0x15ac2b683391aa6 0x18844e340d7846a 0x84c1088a8703aa)) (q (w 0x263c51b8ab1135e 0x18546ae90cf016a 0x8d416a80d7022e 0x25dc40880030136) (w 0xdd205ac5450b4a 0x25b405a86290c5e 0x8d469682d501ae 0x16942a288110136)))) (q (q (q (w 0x419a04dc00312ee 0x3bea05ad09b097a 0x73635780d78076 0x2d684b85db0169) (w 0x75640483c119d1 0x50c2c442139456 0xc8464c83a701be 0x151419d83370466)) (q (w 0x1fdc42540df892e 0x433c1b6c8230426 0x18c406f83852222 0x37e25b861512ee) (w 0xc8418f8b690d81 0x28b4119822f0f9a 0x20143b3833b066e 0x33a443583851012))) (q (q (w 0x25dc1da90cf06da 0x37e06f91110c2a 0xdd643a88811511 0xdd455a887b150d) (w 0x15ac2b685e101be 0x32ba06fcbf90a8a 0xdb2231c8090782 0xdd48678463172a)) (q (w 0x185406f81172222 0xdb643a90ce81bf 0x345c1f6872f1c95 0x25d44dc8b95040a) (w 0x33a443588090ece 0x84c3fb8875076a 0x119e036828088c7 0x444430a8463219d))))))) (q (q (q (q (q (q (w 0x151406f862116fe 0x37e04d80030b4a 0xa6439088df1aa9 0x426c48987250536) (w 0x1c4238429b8c22 0x1f4419083a70576 0x3eac42a87690446 0x140714463880e)) (q (w 0x32143b88025004e 0x14e47d58c99129a 0x1a1c2e984fb08c2 0x26044b5820d0d0a) (w 0x25dc2bf855d06ae 0x18cc30f87990c2a 0x3bb2002c62f0c52 0x261c54087a3016e))) (q (q (w 0x288a013c71f0e42 0x1a1c2e684fb08c6 0x25d451480b71d6e 0x9c24b8903000a) (w 0x187c30a89770a8a 0x1631786290c66 0x38e117838d0675 0x12dc00288812209)) (q (w 0x1514408856b0ada 0x37c001861f0b4a 0x20747d840058136 0xcc414087d105fa) (w 0xb540388051045e 0x125c15d896d0b12 0x18a42a28c991f0e 0x118e08981190c5e)))) (q (q (q (w 0x9e5408881004d 0x3ada14bc2971301 0xd5c5148a230b9a 0x187c30a84630802) (w 0x60c04e8dc088c7 0x6d40dd8527030e 0x266c4ab88810d0e 0xd5c51489b9172a)) (q (w 0xa6c05a84ad0606 0xa5c05b84630ad2 0x140878117004e 0x15142bf855d1022) (w 0x187c30a89770b4a 0xc31786290c66 0x444424f809b01be 0x2c9c19083a6800b))) (q (q (w 0x15b44f48339081a 0x1622013c2350ad6 0x136405ac6311152 0xce4013840d0642) (w 0x8d44bb85450ada 0x37e18f80e6804f 0x3c1c2f187d10e6a 0x13647d784970d1e)) (q (w 0x102c22488a90b12 0x44c08c8d2d080a 0xb544bb802712da 0xa5e2a285a5046a) (w 0x354c2ed8ff10c21 0x223c48b82970ad2 0x45c08c811312da 0x8d469682d5004e))))) (q (q (q (q (w 0x16942a2809b000a 0x4032002c00312ee 0x2d424b409b8efa 0x38fc1d38bf921a6) (w 0x25dc2d285450642 0x18e45e986c4816b 0x88c48c814104a6 0x240c4658b1f074e)) (q (w 0x9d42384297892e 0x23dc48384110d8a 0x9e413a82e08537 0xb8612986c484eb) (w 0x11c420888ed0d22 0x23a446783b304ea 0x137c31786310536 0x162414b84d509c2))) (q (q (w 0xe2441b88f30fa2 0x43ac19c8337045e 0x18242ff8c13016a 0x25dc2b685e10ad6) (w 0x147205ac5450b4a 0x11c414082fd05f6 0x10f4038890d04a2 0x94664c88cb163e)) (q (w 0x439c10890a32205 0xbfc89590e9219e 0xa0420888f1222a 0x1624024805108e2) (w 0x136426a862f0c62 0x25dc18f8bf904a2 0x248213ac2d5045e 0x11c4362841111ea)))) (q (q (q (w 0x135426f804900a2 0x23cc12887d10b12 0x43ac19b8389106e 0x2d416a822f04ea) (w 0x15ac30485ff1826 0x16944bb856d0bc2 0x42f486040b58a8a 0xc7c1c782d117f2)) (q (w 0xcec13f82830f9a 0x411980250672 0x15b42f08609016a 0x15142d289770ad6) (w 0x22a488b8588816b 0x1c7c25c84491c7e 0xcbc3e485671082 0xcc416a888d117a))) (q (q (w 0x25dc08981190a8a 0x447c454909484a3 0x151416a888f0892 0x18244bb81130232) (w 0x9442b48bf904eb 0x2d42a285a50662 0x3fbc2f187d084a3 0xdac45485890576)) (q (w 0x43ac089811912ee 0x1df480242978a8a 0x28b214dc8050d26 0xbfe4c282bb86ae) (w 0xcc640483c110d1 0x392205c3331085 0x1dc2c482db0392 0x44c4855844704fa)))))) (q (q (q (q (q (w 0xe241c788cd01ce 0x225431c840b066a 0x223445e88891136 0x34c7d7407792ee) (w 0x5f42c483330712 0x12ec03b86211152 0x123c24884af0972 0x247483682970822)) (q (w 0x25dc4b688f711fa 0x44c08c85a51826 0x159c2a2825121d6 0xdac7c74077816a) (w 0x34e08c8c991196 0xcc443488051459 0x1d1442140e5876a 0x24bc3e88819222a))) (q (q (w 0x23b447a88f10d22 0x11c414086c50822 0x137c2c4804900a2 0x25dc06984d909aa) (w 0x8bc2b390eb0232 0x3842a282d50666 0xb541998c45214a 0x9442b380770b4a)) (q (w 0xc00280b50a8a 0x24bc5d2874481a7 0x3264480843d00e2 0x187430b88430972) (w 0xb54117833301a6 0x25dc2d2856700ee 0x94487580b50232 0x1de2a28003000a)))) (q (q (q (w 0x136431881450b11 0x25b400584971156 0x44c08c89770a8a 0x10f4038846e8017) (w 0x1d14111892c81a7 0xb4c0fc81d282fb 0x206458f818105f6 0x13c14082230fa2)) (q (w 0x162402680550886 0x125c45d88b10286 0x41aa027d0eb12ee 0x88c3a282550886) (w 0x18e440a87d1107a 0x232c4978919009e 0x25dc2d2911f1202 0x176c2ff854521d6))) (q (q (w 0x5f441e404f8c12 0x21e4198417d8fa2 0x21dc07241819452 0x44ac0be88130302) (w 0x23241d9817e81cb 0x1f4411188e3115e 0x3943d182fd1066 0x14486782810d8a)) (q (w 0x18bc31885890092 0x13c26c84d509be 0x9d411783330016 0x15a42ff85db0c12) (w 0x44c12890eb00ee 0x304c0018615016a 0x13e2a285a5000a 0x3c1c3e8873f01bd))))) (q (q (q (q (w 0x178c2c48faf0d1e 0x2c4548b930926 0x464089844904ea 0x1b3c69682d5004e) (w 0x16942a2804f046a 0xe002800312ee 0x160bc81410201 0x4362005c7e50d4d)) (q (w 0x1c0c35340038006 0x13e3ac8248804f 0xeea013c693004d 0x127c1554077893e) (w 0x37e24f89e2816b 0x2e5a072c49f15d1 0x127c1ce4179893e 0x5fe24f876282fb))) (q (q (w 0x2e320c0c49f1849 0x127c1e541d3893e 0x94624f8c9083f3 0x2cb2009c49f0025) (w 0x127c6594275893e 0x6624f8018852f 0x292200ec49f0039 0x127c64342ab893e)) (q (w 0xb6e24f8db085a7 0x37221b5c49f1b7d 0x127c710439d893e 0xeee24f8d968767) (w 0x38621e5c49f1e31 0x127c6f3440b893e 0x112624f8f14888f 0x3eca231c49f1b5d)))) (q (q (q (w 0x127c17844bb893e 0x12fe24f8d7685e3 0x3fa226ec49f1fe9 0x127c5d144e1893e) (w 0x127e24f8f488a2f 0x22a2001c2710005 0x277a28cc97701f2 0x27744f589e50536)) (q (w 0xbf43d5451d844e 0x25aa29cc7a30ef2 0x2de05b8981041a 0xe522e8c0131295) (w 0x744a143959126 0x644a245d38026 0x2bea2eec013003a 0x7fc4a740038006))) (q (q (w 0x135423645df8412 0xd5c4f745e189b2 0x269410689928bc7 0x642e845e5a16a) (w 0x1d3c35545d1803a 0x432a2fcc711047a 0x184600d8011002e 0x18e640483c1192d)) (q (w 0x19c6009801d11d5 0x7aa348c3d51cc5 0x31e0a680c71ca2 0xcd234cc09d0089) (w 0x1c1c76346b98f92 0x1ae635c883e8d7b 0x1a82367c43d0b11 0x45c4b947078d1e)))))))))) (q (q (q (q (q (w 0x2943b0472592d2 0x1d0e0dd884f0146 0x1d8e3d1876710d5 0xec659e83b11349) (w 0x1af23d3c7310d45 0x3aa35ec7ff047e 0xc4405a481f817e 0x61405a48418612)) (q (w 0x6ec0da80a310ab 0xd544ba487382fa 0x22760ea898e9137 0x27ba44fc1430d9d) (w 0x2d2451ca0503aa 0x2822455c3cf0792 0x46428c48af86aa 0x7400c801e9163))) (q (q (w 0xb04426401f8026 0xbc60c182f091a7 0x19c246cc8170bcd 0x642e946718032) (w 0x23761db80b48ba7 0x2d2471c76d0f51 0x1a7a479c17d18aa 0x51c17849098e5e)) (q (w 0x23761de88dc85e3 0x2162486c4071fed 0x6c17849118ee2 0x1624024846e85e3) (w 0x1ca47e34917887a 0xcd2394c80d1e1a 0x14943434919856e 0x2e6405a491d90fa)))) (q (q (q (w 0x1dc43d2491f9156 0x249616c8cec9247 0xfb2258c4b108d9 0x185463d4945873a) (w 0x264e3c086cc9297 0x1efa4d8c64b1239 0x21f470f49d38f0e 0x29263b48c2e93c7)) (q (w 0x2a263a587110d51 0x2fc2574c7590169 0x51c4e04b27975e 0x3ccc3544b2d920a) (w 0x1a2c7698680967b 0x211c24c849d098a 0x34444914b8d94a2 0x129639b84a49247))) (q (q (w 0x26621bcc7c506f1 0xd745044b93874a 0x1e141848c6486bb 0x1d3420b86aa972f) (w 0x2ebe22780189747 0x4da609c4330b09 0x10ec6784c258ece 0x7ac790886e98bf)) (q (w 0x31ee21e8fd298cb 0x1ab263fc02d1959 0x1212643c7d30fbe 0x17dc58f4c9189e6) (w 0x32dc3374cb38c12 0x33b6827874499d3 0x19ba1e6c3cd1731 0xf3c1a84b99a142))))) (q (q (q (q (w 0x1ca612f87291a43 0x1f0a694c5310d15 0xe641c14d2b8a5a 0x355611c8b1e9a97) (w 0x110e22184411fa5 0x1ea2612c4331849 0x20343944d778a2a 0x35ee27d846c8e53)) (q (w 0x6ea6cac45b0da9 0x2c4234d97870a 0x2e3fb8757082e 0xda46d7c2b511b5) (w 0x194c32d85d29b63 0x89454489e49b7f 0x213439789f29b83 0x379e2888c6c9b93))) (q (q (w 0x21a46a2cd4500ed 0x388603a8ba49c33 0x208c43384f5195d 0x2dc47d68442995f) (w 0x24361f7890c9c97 0x27a2728c0e31485 0x1da59fc33b167e 0x3a345848e5d8ea6)) (q (w 0x3a163bf87c09cd7 0x2d6a747c3571469 0xe8c7bb4ebd85ea 0x1aa40218f0b0856) (w 0x1fdc3a587030d4e 0x3a3c4c64ec78d26 0x3bb65ab80031da7 0xde277dc13f0b0d)))) (q (q (w 0x217442d87710ede 0x13c356437999ea 0x2d5c769404f8d4e 0x13e3fb804e9da7) (w 0x39ae74683d71cd5 0x1df47468e5d0f75 0x91c3564e5d8766 0x3ddc2154e8d883e)) (q (w 0x12fa78ac2471e13 0x31643dd88250efe 0x105c78583a3062a 0x1a4c3a586a90d4e) (w 0x1bec4c1898b0fee 0x3c2e36b89710dea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,26297162067843298661400595),(5,9445872504003733594313),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,981897982155915292),(19,9003096605238333579460),(32,1098997070630109317),(39,626467786025566774630070681732),(53,59847953106111429574983815),(59,140200551743650),(72,900812294652559497),(73,954862087519273109),(77,9445881521099398504638),(87,34564065999672052511452006068327161988),(88,17046683700),(90,102266259734690),(91,10805313566),(99,4503234736435614099234905578946695),(102,549707643026093256057979797638),(105,31435318328790635742830599),(106,17614096576439003086086871210206224390),(107,98967322140813),(108,140204712960188),(109,1148543810739044476),(110,1144053406257627164),(111,4422080338314117699579800034803847),(112,563000536124137532),(113,238715522013962260),(114,105014904504479),(115,144297005627689582487645614026992335765508),(146,73752444949314404689027219),(153,604179122219697897050993868934),(155,1071984270166769830),(157,954862087519248519),(158,9408924972109419585698),(172,959367336615452819),(188,633901471333153050184327233708),(190,1139514621251829917),(191,623995533130310267332200071364),(192,103915527094429),(197,1126021967331434643),(213,837758051981418645),(216,139104396026013),(220,8228094621026117386380),(226,1148541613997555871),(230,604186074244249544311061151885),(232,77380587593330981645754388),(233,633901471333153050184327495884),(234,140204712902839),(238,8227964015537009361036),(239,69827377872958),(252,1148522920622260386),(265,1148557008503029860),(272,1324114368627269638),(273,218259904036963),(292,810742502202318980),(293,1026919682631073957),(294,125355601207437),(296,139100905914530),(299,32038674249289998237229062),(300,11953940565911115702276),(309,819750800968704134),(310,1035923583082487942),(311,1035927981531652230),(314,77380587606819239265419426),(324,1035925232752582793),(331,102266460979345),(333,1148550411634647206),(334,1806001728584532012),(338,633898146676441616215547707565),(341,1148541615004549255),(349,15436292198),(351,1153051809486839968),(361,9408947495607328972962),(362,31435318328795581733175303),(365,9408947495606255190178),(368,4058752127206894723113),(370,77380144857966262831538351),(376,67101286662874168936267923),(383,1884262),(404,837769598330101906),(408,1153061709118423223),(416,9261364506677514371220),(423,105014636109975),(430,12215197748),(437,8412697195593711812805),(438,17249050750),(442,141304223744096),(444,172882219891470141420192829401150930583583),(448,9076897086833086128283),(449,75564874335441879278280861),(453,68725651234845),(458,32038784983802034472189980),(462,132503634845858),(467,1842008532686258180),(472,725163659088871452),(473,1148550411634221218),(474,12818825246),(477,65894390187793823386845316),(485,77380587633871624294744226),(486,77077212197062438848536726),(488,495453140528439334),(506,216060880781411),(507,887298196832829572),(508,896305396087570564),(509,950348591616016516),(510,124804368744580),(517,77380661434355418943291554),(519,11953868503918762827780),(520,11953940561512800755716),(521,12027664488512367419398),(532,1026937276964864197),(533,954875284611965060),(534,1026932878649892996),(535,1026937276696404100),(536,1026937276964839556),(545,2150190460839210870385628521054212),(546,12027736550504854511622),(547,633901773564598946088650817693),(548,1013429776953188487),(557,963883583378350214),(558,1035941177416278150),(559,1035945575865442438),(561,76473561164678446676459677),(563,617050326775963686),(571,9408839397120100843670),(587,15053020595190753755202),(589,923326993851793540),(591,77078356160951919157158050),(592,932334193106534532),(594,2535581007852476998544656895000622),(595,986377388634980484),(596,122106119944511073196294188),(597,119860593524899),(600,31435502800737171824754756),(605,1013429776952729733),(607,981897982156251301),(622,631424986976139917556459077794),(624,460565986633325534918925729925),(625,314470018906910242585411444806),(646,4612122915974922108945),(651,1040433780048076967),(652,135120634614169604),(654,734156016010969188),(668,7423673909982550660257605707481129),(685,4464548966684451979286),(698,118761551593620),(702,77380587588826833606058132),(715,999917878962077846),(718,1013428127551529110),(741,119305065365576),(743,140204713083068),(744,981897982156111924),(745,119860593524918),(750,1035947774888738918),(751,88521356574736),(752,3837350657680000753732),(753,11275542568),(754,88517128732700),(758,1139548704904274066),(764,1085493417432424617),(776,1335449),(796,77380661380303427321823394),(797,2555846082063747991168796903096350),(824,981897982156013608),(840,9445881516150320652447),(842,15436906723),(844,59243416400319521383055493),(853,1062977070777794724),(856,131401304367238),(860,563000534983155748),(862,1040457421158785193),(871,3247018815225338183687),(873,544983389372465174),(899,468430992873914404),(908,9150634525732254580777),(914,810733705034899477),(915,1135037413527748780),(916,5152326320370296786001746906570902),(917,8560262142083443769477),(918,1144052860663316666),(929,42041906573286160531193399308411109521),(930,13429734148748914294828),(931,13429788193594314162220),(932,13429788191944442740780),(943,1135039063399366828),(944,1080994217999302828),(945,633902377326325248144136011856),(946,126456656355462),(955,13503521126143398363182),(956,13503584176538181550126),(957,9408852905719019782279),(968,1144046262788341966),(969,1080995317645164718),(970,1144046262788145326),(971,1144045712428351662),(979,4612194982366663966756),(1021,139104999973045),(1039,53199193144132843315757192),(1040,9408695262138332397718),(1047,8560320698775009566884),(1056,1085469776657326242),(1062,140754468831420),(1064,9408812373322977894598),(1066,6420241645857945133211),(1077,1153061708313116862),(1078,9298185943824139460677),(1081,626450254129021398712042291345),(1092,1751936540138848260),(1093,67102393472023290916814995),(1094,1769950938648330244),(1095,1787965337157812228),(1096,3394597273062567346196),(1097,1751958533056086060),(1098,1823994134176776196),(1099,486445941139333188),(1100,32644834507276465109377092),(1101,1384600),(1102,1148539963052327036),(1103,3247018815225338257415),(1104,1153061709319930044),(1105,1148539962045464616),(1107,3350805),(1108,2435105338364073656324),(1109,860288145685758111),(1110,84326745359715936150102082),(1111,12080980020),(1112,3136185199805092503558),(1116,3318049),(1117,3350817),(1119,3252519),(1121,3350823),(1122,1769972931565568044),(1123,14352044320389790793794),(1124,1783483730447679532),(1125,14499618272979467206722),(1126,1819512527466643500),(1127,1842030525603495980),(1129,1153060608666869925),(1130,3350833),(1132,4612109407376003186714),(1133,37480611392548597035008028),(1134,105015642783906),(1135,3187007),(1137,4169432591649823129647),(1140,3350847),(1141,756685010740740136),(1143,3219781),(1144,3252549),(1145,626450254497965287935378170004),(1146,3318085),(1149,3252551),(1151,14794766178158820032578),(1152,14942340130748496445506),(1153,14610298737421724516418),(1154,1026900988382969956),(1155,224307217989731),(1156,1067410293070250020),(1157,2271892347914856037619194541916176),(1158,262470492295739760873408970758),(1159,3318097),(1160,572024230469156911),(1162,262474119626695511910847709250),(1163,31435318328795583880921095),(1164,490925348289396781),(1165,900800198816596040),(1166,9335137992517187395744),(1167,4503148070659668846165739286274198),(1168,222108194734179),(1169,4686022496006420889647),(1170,15090008677071282561054),(1171,3187055),(1177,981901280825409620),(1180,1134987379439861884),(1183,1143994578694602878),(1184,1080983771162443888),(1185,100065357119620),(1186,77380144641767090962055328),(1187,83572682702980),(1188,1008886589873487968),(1189,9408965512751395758175),(1192,711654512695975969),(1206,15089819494550180372486),(1211,67),(1212,77380587593325485431103688),(1220,119860593524888),(1225,74357830281905344559308966),(1230,4169360517562305421329),(1240,9335137992516180377759),(1246,1144031963700273247),(1255,73753035317191154398240964),(1257,77380144848943670346776751),(1265,1139548160853319905),(1268,3984965149811403989012),(1273,3984965149812410720297),(1286,3837377668281373466665),(1296,76472860084835697019748486),(1304,31435871735624144043712580),(1310,1026930674324283433),(1311,2150098844208105591415719610859524),(1313,2150098844208105591415721020260358),(1315,40878466961410820634091620507504132230),(1316,4686026999605779816518),(1318,9445872513900345139373),(1319,1116972980930379896),(1320,77380587633871627583520972),(1321,9002984002597694365765),(1333,69823657410009289765077124),(1341,1080989268317249641),(1345,1008926177124515936),(1348,76473561187226685007012004),(1351,1026940575633997924),(1362,125908511531209),(1366,1144034165945630846),(1371,954873080286290009),(1372,3800466180030908219465),(1373,1008923976489967705),(1374,3579064714901120999494),(1375,3800466176732373336143),(1376,1080990366620917865),(1377,69827377741886),(1378,544987237797502998),(1379,4612172457770585071684),(1380,69825297276990),(1381,1148541614534820000),(1382,108313439240333),(1383,7859069664260307075112),(1384,1071984270166614182),(1385,572025879736934462),(1386,8486403092793753395252),(1387,1153061708313116883),(1388,982952804196371692332576325636),(1389,423386749323337750),(1390,1153061709319864533),(1391,9408839395470833500310),(1392,9408812373322977501337),(1393,7969952822025367494789),(1394,9335097462319832473764),(1395,1153060609405649132),(1396,9335119980315284979874),(1397,495453140528439366),(1398,1013427028241064089),(1399,12950091770787864870978),(1400,17114833077),(1401,1148541614937538720),(1402,3837377677628765970468),(1403,73753182891143743537709225),(1404,1253416),(1405,40),(1406,74357498236005668642955430),(1407,8523368657784919367830),(1408,69826371108947),(1409,7933005284632488460420),(1410,1482792),(1411,9002984002601856114889),(1412,9445881522748867313852),(1413,8191327264457543114887),(1414,977381184965869640),(1415,7674552683927042113669),(1416,1148550411634647238),(1417,57429843203460139597349006),(1418,972894631259349140),(1419,8523409192380991725769),(1420,9445818456958035034265),(1421,1153060609002873020),(1422,10268082216),(1423,262470492037476332793191841836),(1424,9408924976506190790818),(1425,9408979020804787773602),(1426,77380661380311127191584943),(1427,37783101313563761207640132),(1428,140754468946101),(1429,122407650373614628820762655),(1430,68914417101837637952241694),(1431,1139529467276443796),(1432,8560262140434176327816),(1433,10268532776),(1434,139104395829405),(1435,7969952819276588228755),(1436,1080989265096024169),(1437,1026904286313717869),(1438,4949482416688578056022604863799428),(1439,633901768509582986077412818964),(1440,544983389372448788),(1441,68010047053911997807755400),(1442,8302007728899599098006),(1443,69825297342526),(1444,1139534415481462938),(1445,77380587593335931865440432),(1446,396363501016604692),(1447,140754468831411),(1448,563017030140600349),(1449,53198639728292136364343429),(1450,1245304),(1451,249),(1452,9371954918370892693659),(1453,5152286701149998147341654684778638),(1454,8560320698775009263749),(1455,4949482415781404026399722689601573),(1456,45633759518740),(1457,9445881522749001547998),(1458,900803498021822473),(1459,262468981064678267941168398340),(1460,2150190453584585897409895756611588),(1461,4612122919274195583053),(1462,11990861078954968186946),(1463,563007134804353069),(1464,4685909892270431813702),(1465,9224371956382669463709),(1466,76473561146694288360972484),(1467,75566866777478066511241399),(1468,137997232881726),(1469,138001528119390),(1470,3837377660034230853670),(1471,3579064713801609158685),(1472,3726683695789549985833),(1473,1153025970023956541),(1474,1153025970023145505),(1475,1080989267109322861),(1476,572010484829167686),(1477,9445818464106941382829),(1478,348491351847975831162306061872583524663449),(1479,1148555905367113890),(1480,4169401061505165950993),(1481,1139514621653581852),(1482,139100905979932),(1483,633902378027477224909459284137),(1484,54168109874203675063935371606116335622),(1485,138001393885276),(1486,8855464086055177527368),(1487,1026930678417760325),(1488,563017029805252677),(1489,8892375604549394178212),(1490,34155733468820477919436808),(1491,6936818032816711508108),(1492,130300517498972),(1493,34155991763778153038266436),(1494,4612172457770585071636),(1495,981896882443313287),(1496,68725651431484),(1497,4612122915975459274812),(1498,1148538315596882077),(1499,3247009800328159985684),(1500,552174456161016907438387986568),(1501,900799097895395409),(1502,6936696433976766767237),(1503,463926292795432998),(1504,69825297104947),(1505,3579064713801609355332),(1506,3579064713801608962068),(1507,4464548966684317450269),(1508,1153061708783009975),(1509,4989965520064675247398296608243799),(1510,887259710033141842),(1511,9224227824150620070042),(1512,9445881522749001547966),(1513,314470321470415540720478142508),(1514,819740900598718549),(1515,9445872506202756776100),(1516,9408965508355497320607),(1517,6936696435076882399379),(1518,68725651243059),(1519,563000534983155732),(1520,1031443076219043973),(1521,73752334255331457840357426),(1522,9371909852130196578344),(1523,4464575992130506661895),(1524,7859137221553789517971),(1525,39881383643390443131807643919503704200),(1526,8855473082259450224692),(1527,4868332964281059952614886513688712),(1528,563017031214735452),(1529,8191327264458348617881),(1530,563017031214342189),(1531,113260906021007),(1532,107),(1533,118761550553109),(1534,70125667467947571225600133),(1535,9002984003701568995476),(1536,486445941139071012),(1537,4612122919274195181597),(1538,9445818464106941358256),(1539,113260906135695),(1540,963859941059395735),(1541,495453140528291910),(1542,33249297426088779860983830),(1543,62870636662092569238446216),(1544,572024230469492830),(1545,896268008799526994),(1546,41210733388109899868707539066578862216),(1547,6936754982421794029713),(1548,74357239914028594649227462),(1549,4685981958661636489264),(1550,9076811514592278274246),(1551,9076770979995400183955),(1552,972895730301067411),(1553,1148555359034204343),(1554,1044962118283944007),(1555,1026930678418055273),(1556,1080990362527146085),(1557,31435871776160389450506278),(1558,8781695141208258961583),(1559,554003234286264390),(1560,9445746394416463552672),(1561,77380144799411771631329440),(1562,77380144799408473029337248),(1563,9445746396066469306528),(1564,563017031214735420),(1565,9076870067985174544455),(1566,9076838540034976899143),(1567,34155991723237509718745096),(1568,42540427933790804778730348263859986642),(1569,71937838568131166416920721),(1570,69827377725500),(1571,3800452665933491150870),(1572,4464575988282216226838),(1573,4990022472863264745527480802885670),(1574,9076811516241478590614),(1575,604179122219459154038571679780),(1576,9076843046387409870919),(1577,38551993393280761245843148327401603204),(1578,6936818032816711508116),(1579,1035937873579024425),(1580,9445872513900143747260),(1581,9076843046387410083975),(1582,41211057936378048911392574108870181030),(1583,4685981958111746515017),(1584,7268485587786690797576),(1585,77380587521266241387331744),(1586,42374213577184149730500987348122329238),(1587,9408911461862038323366),(1588,8302021240249378193558),(1589,8892371100950437871782),(1590,31435318297265438351237137),(1591,1080989263015518249),(1592,4058752127208035786790),(1593,67102393539577835217404049),(1594,62871559003799854343397511),(1595,70126220906302428157116551),(1596,9408852906269715611798),(1597,17614096576439607659686152916426702852),(1598,6936718953624775065733),(1599,26599504248259489650868229),(1600,4464621031974131597329),(1601,76473560948479821878239326),(1602,1080947483116707881),(1603,1112516666678870180),(1604,72846304040972138493051015),(1605,6494006103054195196039),(1606,8855464055267173736489),(1607,1080973871933423697),(1608,65289669037080275546398856),(1609,9076870068535266418886),(1610,3800452665933491224649),(1611,633902378211998707192077582498),(1612,2150183033198643116711202311913476),(1613,1080973869852729385),(1614,9261364533069014925476),(1615,454896551270432809),(1616,572025877991768095),(1617,1098995421160833093),(1618,4612194980714644938793),(1619,14315051745353585434628),(1620,4612172464368527310884),(1621,34155991763778153038249992),(1622,3247009800328629886996),(1623,9445881522749001294014),(1624,752191854459879465),(1625,2535563671855448907461402672087084),(1626,69825498669118),(1627,123314603042287727034376258),(1628,9261373529272213880982),(1629,3579082731499056005151),(1630,1139531116677685405),(1631,7932901679850289528979),(1632,102266796646416),(1633,100066362884112),(1634,307042076661112988414421516332),(1635,414381199403425812),(1636,436899197540278340),(1637,4685909893919765954589),(1638,4685909893919766388768),(1639,9445881522747390746814),(1640,3579078226249959866399),(1641,617050326775963684),(1642,67102393472023290447011975),(1643,140204712845471),(1644,887303695062114436),(1645,65289669037080275546341511),(1646,9335025395928627847325),(1647,9408812373322977894601),(1648,5132053801287243386682336797769808),(1649,36059670601442674507880189687623368720),(1650,8228216240753963761694),(1651,62871559003799854209179781),(1652,8275502924778873340439527057719362),(1653,9408924948467973095583),(1654,277331515939669825596911108140),(1655,572019282063188035),(1656,572019281996062790),(1657,4169401060405654691872),(1658,69825297080351),(1659,62129588469840),(1660,7932996253789706584092),(1661,4685981960860727042128),(1662,88521222373392),(1663,16912310332),(1664,37783101295547713162223652),(1665,61964864639088882328150149),(1666,1010196855527141268650463993922),(1667,1153024870512328767),(1668,125357748953229),(1669,8389484636),(1670,7969961827575153287318),(1671,68725651243067),(1672,69827176046639),(1673,563003285641535555),(1674,69825296998447),(1675,1148557009576886460),(1676,307042983687519092713074475052),(1677,33853833920188962826453008),(1678,3984965149810598518789),(1679,1040453574143418569),(1680,74355690216367624021074070),(1681,25390246441303524251942918),(1682,9076798001594171465878),(1683,9408979023553701462238),(1684,9445818456959042035872),(1685,77380144848956864352297136),(1686,58830852235300),(1687,9408979020803647135934),(1688,68725651152941),(1689,562998337637851213),(1690,9408924948467973087389),(1691,468430992672219143),(1692,468430992873758767),(1693,486445941273698340),(1694,3837386691975651647561),(1695,31435871780665638412476448),(1696,9298163434072474353694),(1697,11953868506667541897220),(1698,1148557008569884834),(1699,77380661380308928101482672),(1700,486445941273698372),(1701,9224227823600260079773),(1702,980480551227314684194674253890),(1703,141304224202864),(1704,141299458998384),(1705,468429892825489444),(1706,17614319690372888063741565640496234533),(1707,42540427881791578886206098734184661142),(1708,307042983687456031321362907180),(1709,8523702366),(1710,141295700902000),(1711,31435797993684395570643021),(1712,9445881516150925017278),(1713,9076870067985376272585),(1714,9408924972110828986569),(1715,1098996520874180756),(1716,1004420926618451998),(1717,1153060609606975597),(1718,572024229194244175),(1719,4686022487208985485344),(1720,74357461157846294518423702),(1721,4612172464368527114300),(1722,31435650374690861012795400),(1723,4169459613798484017169),(1724,37782769240639187515318308),(1725,7711207445555250249796),(1726,468396903785209861),(1727,77078356151936474907336882),(1728,1098996520873787461),(1729,1040449725718405270),(1730,9408924949568290160800),(1731,105011884277854),(1732,74356870862035935812698271),(1733,4990022472863264925714901640593543),(1734,100067437314064),(1735,14610325770565971460142),(1736,572024229395554366),(1737,69826370846779),(1738,4990062091780815740251610734182534),(1739,720662261975318589),(1740,4685981949864469717065),(1741,5192928282312693409317498884710557),(1742,2271899778577775274351287710793772),(1743,2271899778577775274351287710793789),(1744,15053047628335000698926),(1745,68725651497020),(1746,74357830281905344559374511),(1747,9408947493957323702462),(1748,7969961829224622252167),(1749,9076798001594171441302),(1750,414381199403425860),(1751,37480611392548597034950684),(1752,37480611401557445557133340),(1753,563017030409265229),(1754,1035953266741813289),(1755,131400163344478),(1756,72846304000439192561197192),(1757,9445872508951535780027),(1758,77380587633871627650302125),(1759,1148540514217672863),(1760,76473561133181836385869936),(1761,122408425186410819356295234),(1762,119688342092277903713206338),(1763,4612194982366664065072),(1764,633901771608649527649590747177),(1765,9076798001593969721415),(1766,1135007168165814357),(1767,309519165813126866225137885252),(1768,4685981960860727042096),(1769,968391031363379333),(1770,68726725247067),(1771,574473094970082794893887996036),(1772,72846340893919642727358599),(1773,574473094970082798742581878982),(1774,633902378359595187678180262094),(1775,633902378470248625024578281678),(1776,65289669010057028514799751),(1777,7969916788280344584325),(1778,8191327264457543311495),(1779,31435650374687562142130193),(1780,69827377872990),(1781,7564011834922329342097),(1782,77380661420849022000152751),(1783,9445881522748665798861),(1784,62870636662092569238446220),(1785,32947102855668269822156882),(1786,1067478469435760772),(1787,12027664488512367419431),(1788,277331515718200808123054522372),(1789,152464613140491769042260038217263231836221),(1790,563005484664791117),(1791,468430992672694351),(1792,7674638256168252850309),(1793,3579064711052628590623),(1794,1148538315999994054),(1795,42374132388109497791028127430919815206),(1796,1076486768202145926),(1797,122608969900183),(1798,981886983952621719),(1799,3579091737048036671505),(1800,515044718053547161499015979150),(1801,77379554490087314904653984),(1802,77379554463060768935116959),(1803,1035950524204638342),(1804,633902378470293669817414828194),(1805,9335178535360469500129),(1806,1004351101254385734),(1807,1153060609606951141),(1808,34155733468820477919436817),(1809,334876068736615116461166612390952561721492),(1810,77380144830940816776732848),(1811,74357129233564152391721113),(1812,4612122919274195189789),(1813,8855464068462723014696),(1814,131404995559591),(1815,1148557009174192318),(1816,4169401061505166286880),(1817,57430433512784046031290513),(1818,4169450606599229276177),(1819,63778253305456582278062212),(1820,508963389319012425),(1821,572019281996005438),(1822,1035937876733272169),(1823,247610980104290664207699984388),(1824,9335178535359663800493),(1825,8855193826645483528232),(1826,9003074085041173471396),(1827,9076770979996407218326),(1828,140204712829085),(1829,1416247061962500054937720632667652002291007492),(1830,572024230469419087),(1831,123314344747336099095494722),(1832,2150098844208105591414070947512326),(1833,1031448024021876937),(1834,1035925232349929606),(1835,77380144848956865694474416),(1836,3726679202636424093716),(1837,508966138433806372),(1838,77380661434357071499550882),(1839,77380144799411771564171424),(1840,75566940623003906559590578),(1841,9445881516150320775343),(1842,4169401061505165942801),(1843,9445818456959444771017),(1844,972894630990553221),(1845,77380661434358721370972322),(1846,9335137992517187010705),(1847,74357719601440902302261449),(1848,9408884439714182586569),(1849,544991084745760809),(1850,9445881521099398504670),(1851,8781695141208057897161),(1852,9445881514501254799550),(1853,9445881516150522241214),(1854,8523368657784919343254),(1855,70126147096801536703266948),(1856,140754468831389),(1857,1153060609606975645),(1858,77380144830941916288377008),(1859,8449581680390569533588),(1860,9445881516149314142367),(1861,1139548160517644476),(1862,73753035317191153861173381),(1863,16644251768),(1864,65288930955623952536486021),(1865,9076770979996205965462),(1866,1076417492459208774),(1867,1153045214564843677),(1868,77380661308242536426627217),(1869,9076798002144061571207),(1870,74357461301979076927676551),(1871,76473561187228334476247204),(1872,1153045214161264721),(1873,118761551593493),(1874,7969952814319322701874),(1875,9335025395928628043977),(1876,1139528917520589001),(1877,9335025395928627650713),(1878,1139528917520195737),(1879,9482599315528928624776),(1880,72846340893922941463986312),(1881,941305654743367768),(1882,1153045214564909209),(1883,1139534415682797721),(1884,4381525409328206670678544033579140),(1885,8302034751047589240992),(1886,42207836916728174187786864856220819606),(1887,1031443076219478164),(1888,1031441426146566297),(1889,1098997070629601427),(1890,1031441426146336915),(1891,5192923329041010089933933198606504),(1892,1153061706366836926),(1893,4990022473165680938140083596443780),(1894,77380587606845630162051268),(1895,9445872495206566863053),(1896,65289669010057028514816133),(1897,120),(1898,9076798003793396162695),(1899,1040449724912705683),(1900,62871706577752443885592712),(1901,67405584369311056089612424),(1902,534855084371945943980223701127),(1903,4990042282019735149658621567631494),(1904,9076622340864584368191),(1905,65289853509024612403519621),(1906,9076798003793396162710),(1907,1148557008301646007),(1908,1148541614467735735),(1909,72846340934460285912645768),(1910,6980034645),(1911,1139543212245655740),(1912,7932955736241568268438),(1913,140204713058533),(1914,1139529467276443844),(1915,1148557009039925461),(1916,9371954918370355814558),(1917,680095226685743186),(1918,586853704731496090487578239174),(1919,3837386693623106936873),(1920,591805464962424588981524570308),(1921,9408911461862038323398),(1922,589329584920792349826102902918),(1923,544994935452770340),(1924,77380587462710649601622148),(1925,5192923326017588515552363470069865),(1926,1040457421293019305),(1927,139104396083357),(1928,17614238560735380151456110419145769004),(1929,572025878662783005),(1930,5192923325413531524202608375275685),(1931,1080990362527146057),(1933,563017029805056045),(1934,3579091737048036663313),(1935,563000534513369133),(1936,131957436235919),(1938,37783101295548812942024745),(1939,74356907868128918665355417),(1940,4685968442364189663254),(1941,1031442526463664276),(1942,544996034964398118),(1943,32947065903626729439174726),(1944,1153061705090981983),(1946,631423777755100336306609701014),(1947,1004372544080191591),(1948,572025879535558743),(1950,72544293960492768682025108),(1951,1076422440597127248),(1952,1031441426750709908),(1953,4169401058206430109728),(1954,16912932988),(1955,1130537661184376980),(1957,1153045214162182304),(1958,20605184100368234344513846969725632540),(1959,67102393575606632236302471),(1960,9445818456958840676512),(1961,75564874335441879613825181),(1962,140204713033911),(1963,633902075796053850299794063534),(1965,1153060609002537133),(1966,77380587593332632860598448),(1967,8523364151435908554902),(1968,1139534415213011092),(1969,3579091737047231340565),(1970,534854480019712092008292262036),(1971,4464621025928227135520),(1972,4464575992129231691817),(1974,633901769136772295580465930281),(1975,633901773527669405504108732564),(1976,980486596373007170792585642030),(1977,454892702778163205),(1979,1153060606586691772),(1980,9445746394416194781329),(1981,5192910949640395843678202617921688),(1982,4058752127208774099017),(1983,4058752127208975425609),(1984,1098995416999551045),(1985,40545774391147199097533208290486984774),(1986,9445818456959444754633),(1988,1153045214162190493),(1989,1085491219550249117),(1990,9371702663459204046949),(1992,2555846082366163931527589801771038),(1993,572025878461669447),(1995,4612235505966143651917),(1996,19949194611137382822494212),(1997,36574175444404036694171677),(1998,9408884439712303276198),(1999,4464548966684452077590),(2000,1080973868241920017),(2001,9408852905719624155286),(2002,9445818456959444689056),(2003,572019281391935567),(2004,1139534415213011140),(2005,20605326119329653072614739004164243522),(2006,69826371084375),(2007,252563344724350999821138575364),(2008,2576128491667288936085707345477676),(2010,17046904958),(2011,77380587633871627583324333),(2012,124808865546388),(2013,436900846807654432),(2014,16912818300),(2015,12876304794493026664514),(2016,3837386691974174916615),(2018,3468384250458863296519),(2021,8892402627796626940069),(2022,21763099804354644795244548),(2023,572017631654699070),(2024,4169459613798484222000),(2025,262470492037476332790507159556),(2026,4686017983609291030598),(2027,17114783896),(2028,9445588753034396278929),(2029,1148557007495823388),(2030,17114325144),(2031,999917878961954963),(2032,454892702778335252),(2033,4464535452036943650886),(2034,1153045214095081625),(2035,1067448230181314708),(2037,4686022496006420889679),(2038,4686017978111397322825),(2040,119687567288493311217205314),(2041,562996686692458525),(2044,959377234703098004),(2045,117111478493317),(2046,7969952820925856006277),(2047,9076870067985173766183),(2048,1071983720276615337),(2049,963883583378350217),(2051,2150187984958800258232302042628102),(2052,119860593524919),(2053,1153045214162190481),(2054,9445881521099197178046),(2055,8302034736750850654350),(2056,69827377856604),(2057,39549218670826019240489833975731912791),(2058,604186074354943536044875022504),(2059,549493036447842323),(2060,4381493223491685054086858595696774),(2061,1139529467410686085),(2062,468429893160902701),(2063,2251609936497372893390938420232236),(2064,846764701413228677),(2065,2150190453584401461496005454520324),(2066,609136020754362200886062203080),(2067,1472713363241877508),(2068,31435871794169839217975337),(2070,68726725238869),(2071,8191327264457341788313),(2072,1652879341253935148),(2073,1035941177416278183),(2074,18777597050402363529304283675741339692),(2075,69827377856572),(2076,1328598175166021636),(2077,21104030009139818081447655068085469228),(2079,33249297426094274868748325),(2080,4685909894469522219088),(2081,4685981954812607651913),(2082,1035941177416278159),(2083,810742502202318997),(2084,4612122919274396975184),(2085,68723436593188),(2086,572024229798355023),(2088,3837206520499544596488),(2089,1139548161054703773),(2090,68726725271643),(2091,68726724976693),(2092,119688342123810798424244268),(2093,2150158270771006118243477641109550),(2094,572025879736934494),(2095,508967238012370989),(2096,8275502925988131246486228056948781),(2097,4501284810151336255514),(2098,3579064713801475137568),(2100,4612235519711716900941),(2103,4612235524108219752525),(2104,972894627433619589),(2105,139104060448925),(2106,1031443076219117701),(2107,752161617890566214),(2108,7268863929742976516229),(2109,77380144857966263972266129),(2111,554003234286264358),(2112,4685981958661636603942),(2114,20771337609745775615891122542405337132),(2115,62871559003799853940744334),(2116,468430992672546863),(2117,4169432579004164341805),(2118,4169401061505434845257),(2119,65289927296000907107434631),(2120,119989023840511190087385094),(2123,508963938873499696),(2124,4686035993059998187599),(2130,68725584339004),(2133,88859885123832280323784710),(2135,76473561164686140237529182),(2137,8854932610720404930640),(2139,247610980067397176060280905734),(2140,57430876234641815261855886),(2146,72846304040972138493558980),(2147,1482904),(2148,1245236),(2150,9408852910117402280088),(2151,2080894),(2154,12080848948),(2155,1253428),(2156,52),(2157,144296839210555928168030771995941166981159),(2159,83571340443700),(2160,74357498236005667501957255),(2161,1067415241476603984),(2162,468400752277233669),(2165,7181320242),(2166,181),(2167,118478567704390695104086022),(2168,508966138500735047),(2169,9335137994714801275044),(2171,1153061709319880887),(2172,1010197459362776192571587182654),(2173,4021858607171692167176),(2175,15302074468),(2177,15033639008),(2178,1835104),(2179,1474612),(2180,16912687228),(2181,7383104138712711135507270292807700),(2182,16107380848),(2184,2064508),(2185,10470236188),(2186,14610330271413866733609),(2190,69825297096763),(2191,119688268305299409180672066),(2192,1148518522240155798),(2193,15302320228),(2194,1867876),(2195,13423026248),(2196,1638472),(2197,1966192),(2198,15033884768),(2202,1499188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570154,get4 s2570154 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570154 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bea78cc25107d9 0xcac7858f2384e2 0x3bb4769898512f6 0x2e644b688fc9e17) (w 0x1b2a47ec5450ad6 0x212c3d787d30fae 0xea440981ed07da 0x134c7e788570cee)) (q (w 0x17c4426900709b6 0x10cc02988fd0bfa 0x151430f8b71158a 0x12fc29087c291fb) (w 0x1a9c412839d082e 0x87458c44bf8d52 0x3cce1ab8a291733 0x3cee4fa8ec71479))) (q (q (w 0x1b5c4bb88fd1e65 0x3b4c1958f3b1e16 0x2d2a47ec55d1dda 0x1bd412889a70f02) (w 0xe9436b8997132a 0x27e437a8a7c9697 0x1eec29b874b1e67 0x276a7a4c6d70f82)) (q (w 0x3d243c082511632 0xf841ef8b4b16fe 0x3cec785854511fa 0x15747768ed30656) (w 0x27743fb8e9e91fb 0x89411589cb0dea 0x31bc71549db8dae 0x31be37d8af89697)))) (q (q (q (w 0x326c4fa4e2b9466 0x38ae1ab8e2a9d3f 0x3bb476988fd1e16 0x12fa47ecf0b06c2) (w 0x1fdc62c8dbb0fca 0x2dfc53f44bf8e96 0xe941ce89a91cae 0x2a6c3a584bf0736)) (q (w 0x1b5c4fe8db50df6 0x23f452d836113be 0x3c2c7698eed0a8a 0x3d267c68a9691fb) (w 0x3cec4ed84bf1cba 0x1bec5594f3b8dae 0x1bec28e4f59940e 0x173c7ac451d9396))) (q (q (w 0x3cee79d8b4b0fee 0x1bd43dd874b152d 0x39741288a070f02 0xe6c36b89db073a) (w 0x38be3c58e2e9cbb 0x1a5c28e8d4504a2 0x3cec72e8b4b1eb2 0x39763c586cc8a3b)) (q (w 0xcac2ae83610a39 0x9441ce8b248a3b 0x2a6c3a58c590736 0x277c36b8db50df6) (w 0xd844fe4b259046 0x23f428e8aa1164a 0x14767698eed1e16 0x12fc47ec6f51305))))) (q (q (q (q (w 0x276c36b897b12e2 0x2c7437a8a12964b 0x1bd44f64b1d86be 0x3c545074f0b9426) (w 0x1d2c25f86a90d4e 0x2c9458e87f70d26 0x3bb436b855d13b6 0x262a58ec51d1da6)) (q (w 0x27b2592c9710df6 0xd7c79dca190df6 0x3b4c7768b1d164a 0x1e043dd4b1d8a3a) (w 0x9443a58f59873a 0xe7c4e68f0b1e76 0x3bb436b8b1d0736 0x22ba58ec51d1da6))) (q (q (w 0x2c74138851d160a 0x2c161b0896e915f 0x22bc4c2835f1429 0xe7c78a451d8a3a) (w 0x1d2c76386a90d4e 0x28044fd87f70d26 0x1a9a457c6d71c7a 0x2a243a582411e12)) (q (w 0x260a544c7f70d26 0x15745448b1d86c2 0xd844c54ec78dae 0x2612763cec71e13) (w 0x22bc7638f0b86c2 0x118437f86f90de6 0x1d2c58e4ec78aba 0x2c1412887810f76)))) (q (q (q (w 0x3c2c58ecf090632 0x1be437988af1d8e 0x157428e84610dfe 0x14767698eed0dae) (w 0x22be1ab8c6f1a9d 0x31be4fe86fb1535 0x3b4c77688af1649 0x1476791851d10fe)) (q (w 0x1bec54684bf1545 0x2ccc36b89e10dea 0x2d5c5538003130e 0x2cca457c51d14ba) (w 0x22bc43f8aa30df6 0x2d5c5538003130e 0x21fc7ac48af8a3a 0x1bec5468aa30e96))) (q (q (w 0x9441b089ff0dea 0x261c4f088af0736 0x2a9c00186d71532 0x2a22457cb570a3a) (w 0x2a8c546887f163a 0x1bfc37c86f313fe 0xc36b88af08c2 0x157428e8aa71532)) (q (w 0x1ba457d451d96ae 0x147476988af8006 0xe8c03b8e2e8a3b 0x3af436849e184a2) (w 0xc8c1a18ad1016a 0x12fe38784be9513 0x279254cc06d0909 0x276e37d827113b6)))))) (q (q (q (q (q (w 0x246a553c0e51289 0x2c7600e80130032 0x2a2a599c35313dd 0x9426a7ca910dc2) (w 0xe72717c7bb0f02 0x145c72e4dbb9b76 0x2dd272ec805016a 0x14847424b75882e)) (q (w 0x3af63a980b49d0b 0x209c6d28ec7909a 0x303a776c84b0fca 0x1dfc7374c0f861e) (w 0x34ee36f8d3a9cdf 0x3c263b3824f026d 0x1f944138da50169 0x39163818e449e17))) (q (q (w 0x139278ac79317a1 0x1fb454440b38166 0x209c57444e59156 0x2ba63ab88469513) (w 0x3cee42387e52029 0x8827acc0530a31 0x13145284f6ba072 0x212c544884c9eeb)) (q (w 0x32bc78a4a8982fa 0x3dd67ba88469e2b 0x2b92690c2651a41 0x3802469c75911a6) (w 0x1c45d24ae58976 0x3e3621e85189f0f 0x40d2616c78b1859 0x8bc19a4f8f8ed6)))) (q (q (q (w 0x2ef60938bbc9f2b 0x107c0ba803f0d59 0x20346904fb3810a 0x3f0e03882809a43) (w 0x32406282f51b29 0x336601e8cd885eb 0x2c5a144c2e30511 0x193c23b4b178b76)) (q (w 0x358e4058d6288ef 0x406a5f9c5b917e5 0x1c3c5d14d958b6a 0x3bfe36f8efe9747) (w 0x37027aec87d1eb9 0x1ffc7464dc18456 0x36964068da49d1b 0x2ba2737c7091cdd))) (q (q (w 0xfcc5b34ae98fee 0x35661598d5896cf 0x37427ccc9771f31 0xfbc71f4dd18dc2) (w 0x137640484dc9c7f 0x3f327e3c6f72051 0x25dc4544fc992ee 0x3ebe1f88fae9153)) (q (w 0x3c927e6c3f1216d 0x153400246d98db2 0x2e5e43b8b96800b 0x2a22792c6271cc9) (w 0x20040994a898fee 0x138600884e08267 0x401a64cc3ef1931 0x540634fcf87e2))))) (q (q (q (q (w 0x129638f84a4818f 0x3e3a221c3f10885 0xbb417a4f8f8e42 0x366e1e38d9a85eb) (w 0x43e206ac43d01a9 0xfc486d4fe987e2 0x37063fb8dc09fdf 0x3f3236ec6dd1efd)) (q (w 0x86c2704f7f809a 0x3f361c88ff289c3 0xbc2063c4a3018d 0x21e46cd42f1823e) (w 0x3561f880d49b37 0x3db27f4cd5b1fd1 0x10142b64f6d880a 0x3fd632989889fe7))) (q (q (w 0x3fde28480731fa5 0x212c42688271d79 0x1ee20bec17d1d7b 0x20945c64f019e02) (w 0x401e1b18b54a00b 0x406e3ee87e906a1 0x40a63b787691f5d 0x247a815c2b90f49)) (q (w 0x11ba455c8ab18e6 0x31ce37e846d1fee 0x26327fbc18703cd 0x401e803903586ae) (w 0xa6a81cc50f1359 0x45c4cd503d85d6 0x283a833ca09209f 0x2a62835c99f022e)))) (q (q (q (w 0x28f44fa4a998866 0x26d437a89c0a0db 0x27ec36d89fca0fb 0x23f44b850839b6a) (w 0x1b843748a0091fb 0x41b437989faa127 0x390c74f506d947a 0x276c4e54e439936)) (q (w 0x1bcc37f89fa93b7 0x11d4261842a9d3f 0x426e3208684a12b 0x147676985a50a39) (w 0x1a4c72282c12029 0x21041528e5c8583 0xd441d4885c9cbb 0x1b4409b87ed0ece))) (q (q (w 0x2dc42c38433027e 0x111a84ec61f101a 0x21f43cc8dc10e96 0x370635a8584888f) (w 0x427e4c186db1309 0x1b6e37986db14b5 0x1b6c52c86e71515 0x27ac3be8c668db7)) (q (w 0x353a633c2270456 0x1f5c4254c299852 0x1b8452d4d4f8fca 0x8d459f50a194be) (w 0x428e0258220967f 0x15d2853c825108d 0x170c02790a9807e 0x1a4c382841b105e))))))) (q (q (q (q (q (q (w 0x1d2c1608eeea15b 0x149c34150b18e06 0x48c2aa8b2ea16b 0x42ee1e08caea16f) (w 0x185430f81d51321 0x42fe4f085cea17b 0x20bc027803f18f9 0x31f634987050836)) (q (w 0x2d7621390a916b9 0x9d61f6830b04e9 0x3bb473787510955 0x21346a7880d0e12) (w 0x2b72776c84b104a 0x29363fc8823149a 0xfcc2a583a7196d 0x19dc2808faf1faa))) (q (q (w 0x3ebe2d4861f1ab6 0xe940be830d07d9 0x28644f48a90a153 0x35bc3e38fd4a183) (w 0xc741a84d6f89a6 0x156c8148f28a187 0x260a865c5a90c3e 0x3a7c4f450d1846a)) (q (w 0x2c6c397897b1306 0x3a7e4b8884d1dda 0xcdc46e82652185 0x20341c283a304a2) (w 0x436e13280b4a1a7 0xea44c183510eb2 0x1cbc592885b13d2 0x3a7c3f48813104e)))) (q (q (q (w 0x25bc4b8884b109a 0x1e6c85750dd901a 0xb547d750e78e5e 0xce401087cf0642) (w 0x106c3828b5f009e 0x439c4f489830d26 0x2c944c58f6712f6 0x42fc4c890dd10fe)) (q (w 0x42f44be87f90cee 0x1acc2d4897121a6 0x43a64b9896f0a3a 0x437287ac7f91d3d) (w 0x25bc86990bd0ff2 0x264286ec51d12fa 0x25f43fc90dd0b9e 0x43764b790d30a3a))) (q (q (w 0x42bc46b82df1125 0x1cd488e83971782 0x27a419d83390e5e 0x13921cbc831046a) (w 0x3a2c2b987590d4a 0x9a41a8901b0fde 0x25bc1df8be9128e 0x139683a87f9101a)) (q (w 0x2b2442e8c3d16e1 0x251c4b58269038e 0x175483a84e5216e 0xe5c4c1869318fa) (w 0x25c4332857f0336 0x25f43fc880d130e 0x4fc86990bd0a3a 0x26440f6897312de))))) (q (q (q (q (w 0x439c0d2866e872f 0x139611a89e90676 0x1f3c19082d51151 0x2d7c02783390042) (w 0x25c44b9841b0e0a 0x1a4c28e897d0ff2 0x2f0416f88ce91af 0xcdc7d58497063e)) (q (w 0x36640d285f50c0a 0x235c4bd850f2086 0x7c407184e51306 0x262c4c8839712d2) (w 0x437443f8875164a 0x20c409f90d321d2 0x25cc4c3896f12ee 0x16a44b8897d0ff2))) (q (q (w 0x2d5485e851d1022 0x447480f439792ea 0x42fc4c88f291592 0x25dc7dd867709a6) (w 0x25f43fc898712de 0x13962c3854b0a3a 0x1d9c17c8fd112f5 0x1b4436a83ed0e0a)) (q (w 0xd2c1a38b251316 0x14744be90f521ba 0x235e0f68693101a 0x23243828ad912f5) (w 0x44743b382df0d96 0x21d44c88f291592 0x260c34984e511ae 0x8bc1198235070a)))) (q (q (q (w 0x2b6c2198339066e 0x42f41cb85870ab6 0x25c44ba8987101a 0x2d542d4897712e6) (w 0x139637a89e8872f 0x3de246bc2332155 0x4bc0dd4b5f8b86 0x3040f54be9813a)) (q (w 0x1a4c382882e987b 0x7ac27480f29ef3 0x1084357501f8182 0x15da857c7f90eae) (w 0x2dc34350bd826a 0x404c27784e70c66 0x16ac132878d0daa 0x25ec46e80b51312))) (q (q (w 0x260c85687590eae 0x209c4128b2513d2 0x212c74f872f0fd2 0x25c44b9884d1a9e) (w 0x42fc4c88881101a 0x25f44c0896f0ff2 0x16ac367478d8a3a 0x39444c190ad12f6)) (q (w 0x4fc16787cf046a 0x94419b833b12d2 0x1e341c283a521a6 0x25bc4c3897d1302) (w 0x25dc4b9897112ea 0xe5e28e8b55072e 0x1b3e12f880d148d 0x1d9c09b8ad11795)))))) (q (q (q (q (q (w 0x1f1c56488570752 0x1e36406861f213a 0x1302523c321066d 0x2d5639984030a12) (w 0x18a42a5881b0bcd 0xe1c1c688cc9797 0x274485f8a389d3f 0xc8c1a8509d8ff2)) (q (w 0x437618f8336a1a7 0x2f6a1cbc89b072d 0x21540f4489b8246 0x215627584e905ee) (w 0x385484d8c311311 0x2204332896b016e 0x1a2c767898897b7 0x25ac05b909b1e96))) (q (q (w 0x234c79d4e158cca 0xa448018136a1d3 0x1a1c48e87b30f5a 0x21047ae47b38e16) (w 0x1dfc22d836b002e 0x209436686d10af6 0x1f743f287e7104e 0x1e8a420c70b0ff2)) (q (w 0x170c75f50038df2 0x204c6db90129d7f 0x204c6c387e50fd2 0x1d9c5808fe29b0f) (w 0x2c0678690010866 0x1f9c42085c3165d 0x36de10b8e6c9083 0x2d3e5a787b115a1)))) (q (q (q (w 0x12ac00c801d07ed 0x15ea87ac4270842 0x4c1b5801d07f6 0x28321b5c4ab0032) (w 0x97c3c650f987fe 0x31ea880c70b21fb 0x31ee23984710806 0x28ea237cf8108dd)) (q (w 0x28ee1f883f31fc6 0x3ca456c84db1b1d 0xea47f44d8f8b16 0x3fa644690ee9f03) (w 0x3f9c56688dd04e9 0x962566c3a50376 0x2b347a350ef91da 0x220410c90731096))) (q (q (w 0x9946c34acd874a 0x28c79e874308c6 0x118e10a81bb18fa 0x3ca42c382df1591) (w 0x97442047439b1e 0xe940be84471096 0xfcc5b8417d90fe 0x5f41b2425d87e2)) (q (w 0x127432f417d959a 0x11bc2c244478932 0xe9c56c8049087a 0x262425684971206) (w 0x25dc30a864b0c82 0xadc662446f930e 0x320463d82830972 0x25346428b65133a))))) (q (q (q (q (w 0x1be4230898712ee 0x152c2c3465f9316 0x211a6c7c6291083 0x310c412876721c6) (w 0xf7c128898904ca 0x197c13a85270a66 0x20c4237868709f6 0x1be428e897d0ff2)) (q (w 0x2204106898b1b32 0x25bc1aa8971077e 0x16147c685868cbf 0x44432f86290a96) (w 0x43c5668969022a 0x14744be87f912de 0x25cc1cb8975037a 0x197e4c0898d1322))) (q (q (w 0x197c4bd85c317b5 0x6f428e897d1302 0x1d0c7ac85848cbf 0x2f6e4bb86290a96) (w 0x3fb47c187c71ad9 0x31ea621c62f086a 0x39b43438b6509f6 0x1fe44c3897708de)) (q (w 0x118443e851d12fa 0x1bfc4c18bdb1886 0x25c485881150222 0x1acc566835512d2) (w 0x25bc4b98397021e 0x6f428e897d0ff2 0x1eca237c20d0f32 0x37d402183650a2e)))) (q (q (q (w 0x278c2bd81910746 0x154c2f7884b108e 0x1a1c2988989104a 0x8344d8887d0ff2) (w 0xe743c087be8a2f 0x386c426882704a2 0x190433d89890ea2 0x38544d8846f0a2e)) (q (w 0x43c2bf8461041a 0x25f43fc896f072e 0x21f44c681bd0a3a 0x1f843f58c5a88df) (w 0x288438485771912 0x11bc28bc97b0b86 0x25bc1cb810f0cbe 0x25f44c089910ff2))) (q (q (w 0x229408e446f8a3a 0x416208ec9771112 0x14243d587a90e76 0x2b6232fc903222a) (w 0x294233dc88f0286 0x25c412f8b011b0e 0x25dc481865f095a 0x14744be87f9130e)) (q (w 0x1cee4c58d990df2 0x2bec88a822f04f9 0x223446488bd0442 0x152c7d6889f0ee2) (w 0x454088867b0e76 0x25d44408acd12d2 0x43c35986f919ea 0x261c4b78977072e)))))))) (q (q (q (q (q (q (q (w 0x14744be89730ff2 0x15f239dc98b0c66 0x170c75f87b39102 0xe5c087873b12f6) (w 0x5f239dc51d12fa 0x1d4c66c417d8ff2 0x20942a98e1b0af6 0x3d407984f70cc6)) (q (w 0x14f410f831b0d0e 0x21f43fc806d16ca 0x1d0c0a18fe8914b 0x23f44c18235114a) (w 0x15fc1aa89712162 0x1fe44bb810f0d66 0x1e64319851d12fa 0x4544c8896b0e76))) (q (q (w 0x25cc1cb89690222 0x5f428b897508c2 0x2604237896b0e76 0x25bc1cb810f0afe) (w 0x264428e897d0ff2 0x8c08e417d931a 0xffc7cf8cab01f2 0x15dc2ba843d0a86)) (q (w 0x175482181a11f06 0x118437c850f1ece 0x26344be810f0afe 0x251a237c61f0cca) (w 0x361c2bd8269083a 0x31f479e8e8b0fce 0x7fc1d283551136 0x25f43fc8397021e)))) (q (q (q (w 0x1c3487e45178a3a 0x229628c90ca8e77 0x1347a090d104fd 0x3e7c2ad854300aa) (w 0x8d47bc89829363 0x3d8c19a4a21845a 0x229451082d50f9e 0x187c39d8971164a)) (q (w 0x44408a897b1316 0x187c4c6851712d2 0x5f44c5846f12f6 0x25cc4be87f91322) (w 0x25d40de851d072e 0x43c1d284628a2f 0x25f43fc896f072e 0x50c4d844638a3a))) (q (q (w 0x45408881f11f5e 0x3c944a6846312d2 0x1acc39d8971164a 0x14744be8397021e) (w 0x25ec4c5861f12e6 0x5f44c5846f131a 0xe5c4be87f91322 0x25d428b896b0a3a)) (q (w 0x118e0fe88728287 0x379c09f894d1a42 0x1fbc2a183ff0b0e 0x25f44b78b2f0aea) (w 0x294c7ea446f8a3a 0x1d0c454805301a6 0x11bc4b481150222 0x25dc08786b3037a))))) (q (q (q (q (w 0x187c28e897d0ff2 0x3e041a8446f8dfe 0x42ac12785071186 0xa40118d7d08e6) (w 0x161c09f80f9023a 0x150c1ff8b71113e 0x43c59785750fde 0x145e30f851d12fa)) (q (w 0x3eec33b8ccb1a99 0x4440f8867b0e77 0x11bc4b58517022a 0x15fc23086ff0baa) (w 0x19944c389770d66 0x11be4c6880d0c3e 0x25bc43f82511dd9 0x1c243c682650ff2))) (q (q (w 0x44044b8846f12f6 0x25cc28e897d072e 0x50c4ba846f8f32 0x1eca0a1c99102fa) (w 0x154c20a89891cde 0x15d475f87e10fd6 0x16a44bd8981165e 0x26340a185a10b56)) (q (w 0x14744be8397021e 0x42fa0a1c97506b2 0x14744be87f912de 0x2c7a28bc14302fb) (w 0xd5c28b47438c0a 0x152c56c865e8f1b 0x2e407647b38b0e 0x227e1b0851690e7)))) (q (q (q (w 0x150405dc0bb01d5 0x42b412883df19b2 0x40144258fb71dea 0x3b3c00c88250aa6) (w 0x227c440868b1e96 0x5c40b78943002e 0x4842e287f90afe 0x1e3428b81290256)) (q (w 0x15f47a590f482df 0x2cbc2a985751102 0x145c0b7821d0b8a 0x28320b7c78d1452) (w 0xfdc77a489f870a 0x4c00e84ab07f6 0x3d2c4bc85310032 0x21f42e28b190d16))) (q (q (w 0x145c461c21d114b 0x300464f416f82de 0x1cbc529c2351363 0x2b3670f884714fa) (w 0x2834580c10f1945 0x3f4a58cc7f9167e 0x100c5ed8fed05aa 0xcec3e783210056)) (q (w 0x25dc11a8c9f141a 0x8d434f4bdb8dfe 0x28345fd833a9803 0x310e4678da097f7) (w 0x21344138753154d 0x45444a4aa79096 0x1e345144c7b8222 0x10b477a416f82de)))))) (q (q (q (q (q (w 0x31ee63d8e9e8f1b 0x391263ec3571449 0x4a47b74c898fee 0x35362a98d7e9947) (w 0x29426bec8092175 0x208c3fc81d5088e 0xcec1908d22888f 0x361e2a985729aff)) (q (w 0x2c8c4354da18ff2 0x1fe433886530b9e 0x2c8e1e38e891bde 0xe8c03b8fd7093d) (w 0x274460491209bcf 0x173a604c229044e 0x15fc60487f91bce 0x379e24f85ce9813))) (q (q (w 0x28ac39783ff1a91 0x1fe47798add0ae6 0xe8c03b849f0fc2 0x1cbc11a8f069beb) (w 0x37d462c8d171456 0xd5c1b089ef0dd2 0x208c3fc8c090c22 0x20241e08de69beb)) (q (w 0x1fe46fa8a2d13be 0x1a444048dbe9bcf 0x173c1e38251093e 0x12aa348cdef0ff2) (w 0x8a411589d11a9a 0xf1c6a6ce890d22 0x36fe6f787f91bce 0x1c246f3c4ef08b5)))) (q (q (q (w 0x89c1158c670daa 0x1df473a8e6b002e 0x78c27b865c98cf 0x1c0c1604df583ce) (w 0x7fc55342c18e96 0xd844c84e6b8ff2 0x3d661ab89909ddb 0x262a7b1c10f167d)) (q (w 0x3da45154c099812 0x15ec1ff8a2d15f2 0x127c3f08ef302e6 0x1fe41ab83a300ee) (w 0x443430887f90b9e 0x214c63346119812 0x28ca604c8051046 0x27944f080d9088e))) (q (q (w 0x1fe42bf86111812 0x37bc6a644478cca 0x27ca308c3c70ff2 0x1f2c6274b019602) (w 0x2d640f54c4f8a86 0x2d6605f901f03c6 0x2d43c2840b1411 0xe7c1d1839b139a)) (q (w 0x319e8768a088817 0x35361e089d100ed 0x102e3fc840b0b9d 0x127e1d18077093d) (w 0x641fd81350af5 0x43d4255801d0026 0xca27c0c7f90eae 0xca63f8857b020e))))) (q (q (q (q (w 0x21227c6c2d11a35 0x1fe47414faf870a 0x3f4e00e81349d07 0x1fe458c87e71599) (w 0x3f5e1ff89f2959b 0x21343f3872f0af6 0x2b347f4c3851096 0x2b363fc8b3f021e)) (q (w 0x386a52bc5ab14ad 0x327c3f387cd1212 0x3fa411a87f91632 0x3fa63fc8b3f021e) (w 0x14c41b580131fa5 0x3d443458f4b12f2 0x230c3fc83a507c2 0x3f4e3f3857286d7))) (q (q (w 0x1fe42bd810f03a1 0x1abc823857aa03f 0x1e1c4b78250a08f 0xe723c3c5250f7e) (w 0x1e1e1cd878712de 0xe6c128839d13a5 0x411c3c390f493a7 0xe8c3f287e7104a)) (q (w 0x39d23c3c84d1c36 0x10243504e1b8c7e 0x3af211bc6f7046e 0xf1c7444ebd84a2) (w 0x41661e28e789d13 0x1e32855c5ab12f5 0x3a9a3c6c7f90082 0x1f2c7be4ea78b92)))) (q (q (q (w 0x18543b390ad992a 0x432e7988c0ca177 0x42fc11a8f071535 0x2a6e50089e51522) (w 0x2b2e2e2821d1595 0x25c44c182351cb5 0x438c0be8984a1c7 0x1fe477b872f1536)) (q (w 0x2b2c429883121be 0x5f63fc88231eea 0x2a6e5008a531521 0x4c00e83fb1de9) (w 0x18fc15590f50956 0x3bdc3ab85c51d6e 0x18fc0ea8364a1c7 0x392457890e31f02))) (q (q (w 0xfdc2b94ef79dee 0x48476784ab0032 0x1a2c80287e70256 0x171410e8b8d0afa) (w 0x1e405d4b8d8ff2 0x15040908297094e 0x15dc66c839b04a2 0x3a0c7db8e530082)) (q (w 0x20942a98da11096 0x3b3c3fc89e51282 0x2ee2e2821d0d16 0x33662e2821d1e95) (w 0x1e3c82c50059316 0x36e4188cd901b6 0x7ac0f48109032d 0x2b2c8718f74832f))))))) (q (q (q (q (q (q (w 0x428282cc8230ff2 0x147c3404f179e2e 0x438e0818134a143 0x1a0287eccd91719) (w 0x119a880c5c30a56 0x1f9c3c6446785f2 0xdac426884b0ea2 0xf84345436b8ff2)) (q (w 0x445e4258f75221f 0x15cc767910f1eed 0xdac88b87e70f1a 0x1e5c3df436b8ff2) (w 0x43d47c08ecc8f1b 0x12ac1fd4ecd8ff2 0x1f9c5748019221f 0x3b3477a90b720ea))) (q (q (w 0x407468c4ecda1ea 0x3bfc64f8f070806 0x42de34786f3046a 0x36fa88bc35712f9) (w 0x27e44e58b23088e 0x15fc3fc8c090f32 0x36fc34884469647 0x1e6453f89df0d23)) (q (w 0x44662bf87f91812 0x325416e8d3d1ee1 0x223c2d586dd177e 0x3ec18f802b1a46) (w 0xe1464f833b0f9e 0x1a7c25c872f1a2e 0x1a3c11a8be71dfe 0x3ee429851d1ce6)))) (q (q (q (w 0x3ec53e89dd0d21 0x38f43cc8b232232 0x102c2bf87f91812 0x1a462d48a5681f7) (w 0x25c252bc3a51cd5 0x42da591c9ef06ae 0x1b743e7854b0ee6 0xd5c4bd46dd992a)) (q (w 0x187c36e9128977f 0x39cc3cc8831219e 0xd5c2374d179646 0x27f44f78a0708df) (w 0x39ae1ab81429a7b 0x2612739caa11472 0x45433d4f7186ae 0x7c439d8b3f0222))) (q (q (w 0xfb45bd8e82a16f 0x255c10d8b951336 0x3c7485b83571b1a 0xd5c4dc4b7b8f32) (w 0xbfc0a18b7b1d07 0xcac739857f137a 0x34b42bf89bd1476 0x288a51dc6f5046a)) (q (w 0x28ec5bdca5b1cd6 0xcac4088d3d0656 0x39ac4f74a3b9a2e 0xe145534d3d93fa) (w 0xbfc0a1820517b6 0x34b40de87990ff2 0x39cc69e86f5046a 0x345c1958b7b0656))))) (q (q (q (q (w 0x11bc4ef4a3b9476 0x345c51d89eb13a2 0x2b32237c32b1022 0x3ec23789f91e66) (w 0x27b207dd1250d22 0x7c44b4446f9666 0xd4c50746918ce6 0x3ec86c4a3b9446)) (q (w 0x141c302867881f7 0x5d42aa8e36954f 0x348c6e44acd8aee 0x26c2599c51d1f76) (w 0x212c56e83850e5e 0x26c641182350ff2 0x36fc223c611088d 0x1e643fc857f1812))) (q (q (w 0x2ccc691889e8c23 0x313c7cf82d501f2 0x14747dd8b3f021e 0x227e11a86f50ff2) (w 0x34ea308c611219d 0x102c0584b338e5e 0x2dea308c61116f7 0x3fec5664b7b8656)) (q (w 0x42a44b44acd8b92 0x25d44b583bd03e2 0x7b43fc8ebd159a 0x345e1ab896e9813) (w 0x4fc6048d2393a2 0x2cfc0878c4f1f3e 0x302611a86f50ff2 0x227a348c69112d5)))) (q (q (q (w 0x3026230861f1812 0x21c07980bf1d79 0x7d46c689570a76 0x1e643fc83571336) (w 0x3d1a627ca5703da 0x1fe459f8847021e 0x3da469d83ff0e5e 0x214c6278143130a)) (q (w 0x227c11a832b0dea 0x302469184610c3e 0x3ec3088b2321b2 0x3cb207dd105224a) (w 0x3a12308cd3b04e6 0x16a4882489f8e12 0x1e6422340fb81f6 0x1fe458482c11b7e))) (q (q (w 0x2872223d0cf0e96 0x102e5bd84470816 0x2542223c3df0f7d 0x13a433b81ed032e) (w 0x111c27d84ed0a52 0x1d2c80f90f51d02 0x2c6c41288270fce 0x216c1d488570ece)) (q (w 0x187c2d48e1f1026 0x2b546bd41978816 0x1c3c1ff87bf141e 0x273479d9047073a) (w 0x1fe41cf83a30582 0x1f9c3f28b1b0e96 0x1d9c0cb8e1f104e 0x187c70f881310ae)))))) (q (q (q (q (q (w 0x251a0cbc5a90816 0x4c00e82c186ae 0x111e80485d28817 0xb1e07882c71c21) (w 0x1f941d1839f2029 0x14a63a58e1f1636 0x3ec3fc81970dae 0xc3c05a40fba20a)) (q (w 0x350c2fa8b6c832f 0x18547b386730cee 0x34fc34e823b1146 0x265c4fe868f1e0e) (w 0x281c4f683a5217e 0x27ec4e589ff1402 0x1fe428e883113e2 0x12b43978b4b0b52))) (q (q (w 0x28aa11dc2c90ec2 0x3ba187c9b121ee 0x143c6468a59010e 0xba44c187a30f4a) (w 0x94485f87671e42 0x294c4ee8a97061e 0x2d2c1c287f91536 0x1d8426684c50e5e)) (q (w 0x43dc50440ef8592 0x1e924d8ca1d061f 0x28544d887670c22 0x284c4e68a1d217e) (w 0x1fe411d80ef1432 0x37c211dc72f1696 0x254c4da89b1852e 0x9444cb81f503e2)))) (q (q (q (w 0x7b44e583a50736 0x25544d889b693f7 0x9444cc81f503e2 0x26c64e683a50736) (w 0x8ec0f689fb01de 0xb243b084cd098a 0x2fc10480f081df 0xe1452991248477)) (q (w 0x9f256acb4b1537 0x396c584c2832146 0x33d446782310602 0x8ec4db42319ab6) (w 0x240424b88c10462 0x266416782971996 0xe941cd825112aa 0x286450989cd1722))) (q (q (w 0x19dc6b78afb15aa 0x133426284ad0e5e 0x356c12e82c90ec2 0x3bc30f8b4b0b52) (w 0x27ec54d89b081df 0x131426680ef03da 0x2d2c39782c90ec2 0x281c58c8a1c81df)) (q (w 0x99c22d4231952e 0x3a9c38e86cd0d96 0x9444fe823b8286 0x272c50086711822) (w 0x1e6c54842c98afe 0x19dc1c28ad51632 0x26c65a585a90c3e 0x27ee1c28b192249))))) (q (q (q (q (w 0x27345f6823b04a1 0x1d9c16489fb0ba2 0x2094118861f10ae 0x1f743f287e71026) (w 0x15fc0778add108e 0x2d2c1c288110ff2 0x37443b4861081df 0x3ec1cf80ee8477)) (q (w 0x30c10d8e1081df 0x254c27d82c9852e 0x272c24c8b910cee 0x148c38e86ca8c23) (w 0xa5c0618e1109ce 0x7b40fa89531427 0x27f44cb81430c22 0x304474083a304a2))) (q (q (w 0x187c24c89cb1402 0x50c16489548c23 0x145474083a304a2 0x28644e68bed09f6) (w 0x1d9c30889b10cee 0x1f9c118861f10ae 0x209c4118845070a 0x29443ee87e51026)) (q (w 0x16a45a587f90932 0x284c4aa42c99022 0xe8c128899903ea 0x27ec4e68bed1d02) (w 0x1d9c30882c903da 0x2044118861f10ae 0x1f745a585a9070a 0x209c40987e70fca)))) (q (q (q (w 0x126452888451046 0x3ec077839f0ff2 0xa5c0618e1081df 0xb540e388a88463) (w 0x2f041908adb0056 0x8d464f833b0f9e 0x8c412842c9941a 0x173a118c3a30736)) (q (w 0x86c13a46118ff2 0x7d46518996908b 0x21144a98b9103da 0x25c450089cb0ff2) (w 0x212c409885b0752 0x2f9450385a90ff2 0x2cfa308c57f0c22 0x2c4454c7f91602))) (q (q (w 0x212c54b872f0fce 0x2c63fc85cf109a 0xe9c6a181112071 0x3fc424b82d511e2) (w 0x1a7c68e84af0f96 0x8d427289f31a5a 0x173e30b861d0b52 0x2c65a580b10c21)) (q (w 0x67c33985cf0cf1 0x173e2d48a5309ca 0x2a2c4ae88450285 0x27745488c111722) (w 0x212c409861f10a6 0x50c422895492bb 0x28644e68bed1722 0x1cbc429895d1152))))))))) (q (q (q (q (q (q (q (q (w 0xea442b87e7109a 0x187c5a585a910b6 0x25763fc884b1026 0x22a48608c111515) (w 0x43c0b9839717da 0x1d847bb857b0ae6 0xea44ae81ed057e 0x187c5a5885b10ae)) (q (w 0x204c3f3884d0e5e 0x184487687f91096 0x2c607d80ef0162 0x262a077c2bf0ec1) (w 0x5ce28b89850ed2 0xe5e4b481f51299 0x21c2a18c130909 0x27ba308cea70b92))) (q (q (w 0x43c19d48a9a1ee 0x154c157895d8af6 0x1e3c3d28671060a 0x106c46a88a90ece) (w 0x17d428a89f5196e 0x1fe433986771c62 0x1cbc16789ff13e2 0x228a182cadd0eae)) (q (w 0x27f484983050c2a 0xe7c4f0899713da 0x28045038251074a 0xe142d488311396) (w 0x1e3e07d912a860b 0x1f842b985c912e9 0x288c03b841b17a2 0x1e943b390f713a2)))) (q (q (q (w 0x1cbc5268e310ff2 0x228e37d85a915ba 0x288c10d8ffb015d 0x29341ab80af92ae) (w 0x22a617c8add0eae 0xcdc46ac10f1e81 0x261c58f831f12f6 0x25d46be8f810aa6)) (q (w 0x66c56e83851152 0xfc41f985849153 0xbf418088a887e3 0x13ec7188fbb1146) (w 0xfc433b85150a02 0xfce2d486730bea 0x3c84163821b21bd 0xe6c4f08297061e))) (q (q (w 0x66c1f989cd12aa 0x19dc28a84fb1062 0xc3e56e87570b52 0x7a1f9c3a51355) (w 0x35f45ca48a39c92 0xfcc7a685d91146 0x19cc28e8831061e 0xfc433b85011f76)) (q (w 0xe7c56e87570b52 0x26cc6a2430fa19e 0x1e8c3b3886b078e 0x82416343f38df6) (w 0xe6c4358f21052e 0x42744e889571372 0xfcc27d8515076a 0x208c198819b0c42))))) (q (q (q (q (w 0x2b7439787570c2a 0xe7c5c942c7a19e 0x208c1988b9487e7 0xc3c30a82c701ba) (w 0x3ec05883050f1e 0x290c029858481bb 0x1c8416b87cf15b6 0x1e8c3d5833701c6)) (q (w 0xb1e1f8866d0342 0x2be66080af12e9 0x35f41ab8ff50d21 0x13ec28780af0662) (w 0x208c0fa82c70cde 0xc1656e872f149a 0x1e8c329866d0d21 0x35f41ab87671146))) (q (q (w 0xc145ca833121ee 0x2b743978823070a 0x1d8a182c39b074a 0x1854310866b076a) (w 0x16a456e872f060a 0xc1656e87570df6 0x174420d85c91b0d 0x2fc7088ec90a7e)) (q (w 0x26dc6a28251052e 0xe6c1cf89cd12aa 0x2b743ab8a4d0ff2 0x66c0fa81f121be) (w 0x7b4418830507e6 0x37405880fb219e 0x228206ecb230f1e 0x318206ec0dd0ff2)))) (q (q (q (w 0x37486743058a1e 0x1724043848c81bb 0x1f3c7e2888e861f 0x38c19a81150222) (w 0xb3c4818b1f045e 0x27944d682511996 0x3eec12e83a5070a 0x12c7e4466b8c3e)) (q (w 0x9f408a81110cdb 0x8bc18080e30506 0x356c12e8ccb163e 0x33d433b8d6f1f76) (w 0x187c5c88e310df6 0x8c400f46918b52 0x106c4b486110436 0x253c7a6899f0bb2))) (q (q (w 0x20c412882cf0d22 0x356c12e83a50a3a 0x35bc27d8fbb0ce6 0x187c5c88e310cee) (w 0xeb471d401f8b52 0x27547bc869113be 0x38c400f8225132a 0x356c1d28cf50cd6)) (q (w 0x16a430f86771ade 0x8c61ab896a803f 0x255c51184210c21 0xeba057c357015e) (w 0xdce71d8c1106e6 0x23a40578143130a 0x356c4298ccb092e 0x35bc27d8fbb04ba)))))) (q (q (q (q (q (w 0x187c5c88e310cee 0x26a2057c2cf0b52 0xd5c40d81431822 0x20c40578b951e9a) (w 0xe6c1d288530a3a 0x9746ad839f0746 0x19dc6b78fbb0ce6 0x3042057c5a90c3e)) (q (w 0x125c71d9081124a 0x3de466589df0cd7 0x944112899513aa 0x44ac37d8e31015e) (w 0x19dc7dd8d6f003e 0x187c2d4825d1ab6 0xe7c57d9107074a 0x2be1ab8968803f))) (q (q (w 0x1a461d281f1172a 0xcdc66287c91c99 0x68416385f501c6 0x97612e861f0c0a) (w 0x19bc51184fb210d 0x330405f825d2086 0x7b430f81f512ae 0x20c47418357172a)) (q (w 0x1a44128839b070a 0xcd41198518858f 0x1f243e28d37066e 0x50c4c288571e52) (w 0x214c34882c702e6 0x44ac1cf83850c3e 0x16a489586fb1a46 0xb1e4098d6a82e7)))) (q (q (q (w 0x2bec34b8173220d 0x2c406e801f073e 0x150c77d401f81f6 0x30443e38c9482e7) (w 0x106c2e48572873f 0x21144b18fa10d23 0x1f9c409885b0752 0x27943fc86771096)) (q (w 0x1e3e1af8a188ec7 0x187c2d487631315 0x3ec05880dd003e 0x275442289588ec7) (w 0x1fe442587e70d22 0x145a450c985108b 0x211445088a3a1da 0x204c608885b0752))) (q (q (w 0x1d8c7188b911096 0x187c05885a90ff2 0x212a3b1c01f01ba 0x3f52422c7f91fa6) (w 0x341a450ce870a86 0x204c3d5885b05f2 0x143c426884b0e5e 0x106c42248a98c3e)) (q (w 0xd5c28e8b0d1446 0x1fe42f186fb1152 0x30444c245e383da 0x1fe40a1884b1026) (w 0x178c876861f10a6 0x37405880fb2256 0x19c200fc763003e 0x36844758485089e))))) (q (q (q (q (w 0x3b147fd80870c22 0x27d427d841b0b92 0x2c62d48e310cee 0x374206ec29d11c9) (w 0x4412163cc11058e 0x9541d3401f803e 0x38c13e8111022a 0x12cc24b8cc5045e)) (q (w 0x1da46e88fad0f52 0x1d8e1f480f28bc7 0x3aac2bd85c91a11 0x3cf40dd8e8b0fce) (w 0xe943fc81290422 0x9341a08e8a9153 0x4c41f581bb1e7a 0xc160368304849b))) (q (q (w 0x44408a867b17b5 0x240c37a910b0dba 0x19dc6b78901125e 0x16a4665861f1f76) (w 0x2b640a0867a8683 0x19ee08a8d4287d7 0x346236ed10b141a 0x13943e484b31ada)) (q (w 0x184a474c38d1fc2 0x21fc00f46139f7e 0x1b72492c66511d7 0x442c0d389770682) (w 0x240c49788f10f1e 0x2a446ae8d6f1202 0x16a428e88311546 0xcea1a0c5f512ee)))) (q (q (q (w 0x19ee11a8a0d0cf6 0x17242bb81731599 0x1b7605c876282e7 0xe140d390e709c9) (w 0x240c47890d70cf6 0x1fe428e8fb51ab6 0x43fc43a89771696 0x7c1a08e310a02)) (q (w 0x17d47dd8b230cca 0x24945a586770ce6 0x2f2c47441a78b52 0x6940cf819d0cde) (w 0x35743c785a90592 0x199400f88311522 0x25dc4928b4b1646 0x68419d42c9834e))) (q (q (w 0x35fc50641a1834a 0x22b21a0c235193e 0xc8456d81450bce 0x6747f087c90f9e) (w 0xa0c0258341033e 0x142c28787a116fa 0x34b40d0866f0b9e 0x66c4bb85a9046a)) (q (w 0x4b486a404b83e2 0xb2402590d6828b 0x2d2c28e8b23034e 0x3ed20ced0ff124a) (w 0x6740d3c61f10ea 0x444a0cec665003e 0x9947ce42c99152 0x67449282c88b9f))))))) (q (q (q (q (q (q (w 0xd041b48fee833b 0x2f9c8408e3b0e6a 0x38c4665823b19e2 0x34b402589851f76) (w 0x262c4c885a9046a 0x12e28e832b0286 0xb2628586050cdd 0x2d2c43a804b2191)) (q (w 0x21d44c8404b9306 0x12c33dc61f0c0b 0x21d40ce89908097 0x19da3c7c665003e) (w 0x262a454c5a91ade 0x932456c925033a 0x8ea126c3a50ff2 0x50c4c287691906))) (q (q (w 0x1fe44b483a5049a 0x12c3c788ad10ea 0x199400f8b23033a 0x12e0ce8983124a) (w 0x19ea126c0b91e9d 0x199400f804b033a 0x6766ad8aaa8097 0x420471d82d906e5)) (q (w 0x254c058897086e7 0x21d45f2804b1722 0x21fc50085a90afe 0x13a058c665003e) (w 0x13e20d8ec11ff6 0x1e3e42b82df0eed 0x20c4456c3571aa1 0x24fc5d7848491d3)))) (q (q (q (w 0x3b1404386111b42 0x259c20d85c91ff6 0xae40d4461194ca 0xc0404c8dd121ca) (w 0x5040e78e4b119a 0x3ca412987c7103a 0x420471d8c1106e6 0x23fc47289010ed2)) (q (w 0x19cc2fa86770a02 0x14c7e740998b52 0x449a0d4c5850b0e 0x150c34885a91c62) (w 0x67430880990352 0x38c428a850110ea 0x19dc2fa84fb11d2 0x25dc2d487f90ce6))) (q (q (w 0x11b40398258839f 0x331247fc50f174a 0x10ec29c87790526 0x232c476893511fe) (w 0x143c7d58721118e 0x69e0d381ce8ef3 0x117c27983e91c01 0x21c36e8485127e)) (q (w 0x81420d85c91d8a 0x21d44de8a6512ce 0x1c1420d830e839f 0x21d40e78a6512ce) (w 0xc3e27d8515039f 0x145a47fc8751555 0x26147a08f79067e 0x2640d4854312f6))))) (q (q (q (q (w 0x143c28086051ab6 0x19cc33b898b0bea 0x2660d385a907e2 0xcfe2d489770ef1) (w 0x2660d3867b0131 0x145430288750c21 0x16a44188d5d1c62 0x22b44c541a789f6)) (q (w 0x7c49286770a1e 0x18462d488310cca 0x262c09482111599 0x1fe44d689e514be) (w 0x4a44d44779827e 0x172424185750e0a 0x121a456d1270836 0x3de4382822d19a6))) (q (q (w 0x22b44bd89850836 0x18443bc8c110f3a 0x3eb42c285870866 0x22a47a6854b1036) (w 0x19dc27d81a71ab6 0x147441883f10ce6 0x2c449280990b52 0x69e332801f0096)) (q (w 0x25dc309830f0cf1 0x185c30e851d0afe 0x187c47f88311aba 0x185c6ae833f0cf6) (w 0x2640d3861f0c3a 0x7c28e8831124a 0x2c402586970cca 0x187c1b640998b52)))) (q (q (q (w 0x4a42ba41a79f76 0x16a40d38098861f 0x13a04cc665003e 0x1b5c7218c6f0d26) (w 0x1ba443f804f964a 0x199400f80b10132 0x16a412e40998096 0x20c486b80b1834a)) (q (w 0x69e2d4850f0cde 0x223c67a88b703ed 0x11b403985830f66 0x12dc0698cab133a) (w 0x25dc2a5854d0c26 0xdbc3e8425d8a1e 0x22cc1fa88df075e 0xcfe0e381f7116a))) (q (q (w 0x1abc35586930e35 0xa0c1ff872f045a 0xc0c03a8c6d0f56 0xfac32f436d88c2) (w 0xcec86b436f99ea 0x146445a88c5223a 0x9e4039836f03ee 0x1eac65587710602)) (q (w 0x184c25e84b70f46 0x161c7f1843d12ee 0x143c3378d9904ba 0x20c428e8875033a) (w 0xb7c19f436f8b52 0xdbc40d8cb51f5a 0x69c12e858706da 0x19bc7da8d99073e)))))) (q (q (q (q (q (w 0x20c40ce88e90a1e 0x1a5c40887f90a3a 0x2bec2d480990096 0x199400f887f10ea) (w 0x69c30f8fb4834f 0x69e332801f10ea 0x199400f887f1316 0x410c05890c8867f)) (q (w 0x1a94745436f9322 0x1f843f385750d96 0x338466e81310ece 0x26141d286930a2e) (w 0x3f8c21987f912d2 0x26446cc839f04ba 0x1474418819d0cde 0x7c43a89710a1e))) (q (q (w 0x19942bf88110baa 0x264212ec5a908c2 0xdbc12e83f58c3e 0x20c443a833f12e2) (w 0x2640258697003e 0x5ca0d3c665034e 0x23a400f41738252 0x148c338425d8cca)) (q (w 0x2b3c450433f8a5e 0xcfc24286dd0866 0x7c44a989b5010e 0x172420d81ed03ea) (w 0xcfc0b98996867f 0x17245038be51b42 0x272c4fa88750836 0x7c2d487f90afe)))) (q (q (q (w 0x2ab20b9c1ed0cca 0x3aba19fc52f0a46 0xfe42c5812b027e 0xcfc24286dd0866) (w 0x172476280871b42 0x27ac4b389c90836 0x37d21b7c87514ca 0x32d45e583a902ee)) (q (w 0x19bc28081a90bb2 0x4fc0ce86650afe 0x150c348443d8b0e 0x3eb433545838ff2) (w 0x10f22c3c769157e 0x1c144e18a150162 0x3fec3488ec11cfe 0xb240f881ed0d2e))) (q (q (w 0x160c2c3841b0b52 0x674164836f224e 0x25dc0f687f91062 0x16a40d3817304ba) (w 0x199400f88750096 0x2c604c81f103ea 0x106c2e48da1067d 0x187c0e78a6512ce)) (q (w 0x12c2bf81f50162 0x7c43a81a70132 0x172418740b18cca 0x15d4094911282e7) (w 0x2c489385c90836 0x161a058c04b034e 0x73e30f8c110f8e 0xb240e788a31309))))) (q (q (q (q (w 0x262c4c389910c3e 0x21fc43a81f112ee 0x73c2858ce084bb 0x262a0e7c61f0ed2) (w 0xb26332801f10fe 0xc3e3328605003d 0x1da471d81c71e51 0x25d41a98143130a)) (q (w 0x99c3f086d08287 0x251c479857b08aa 0x145c12382430262 0x226c3498f790e0a) (w 0x1fe44b7896b130a 0x25a41d281cf0836 0x6741f881ed0ff2 0x25ec164830f0286))) (q (q (w 0x21d402581a704ba 0x2640588665003e 0x7c43a83f50b52 0x13a04cc0b10cca) (w 0x199400f887f2126 0x3fe2025c04b0132 0xeb442e404f8836 0x22438a848c8133)) (q (w 0x42ca044c41b0b92 0x962058c71f0e42 0x50e238846d004a 0x69e0a188f11fe1) (w 0x12a0e7c4bd0c25 0x106c243404b9e46 0x145c4c242438e2a 0x99e37c8a6484bb)))) (q (q (q (w 0xb2651986f91445 0x14fc26284c30d4d 0x2614370898a861f 0x99e1338ab2867f) (w 0xd421b7c01307f5 0xfd63f687df050e 0xce221ec15f07f9 0x160e18e87ef11aa)) (q (w 0x25c44c18fe912e5 0x43b42c3c87f1186 0x3ee841887f01f6 0x1fe42c3874b0f0d) (w 0x38f447588c310fa 0x1c3c7804587a1da 0x14dc07d874b0836 0x23ac43e85870b86))) (q (q (w 0x12c88240fb8afe 0x43a439790028b0f 0x1816343868d09f6 0x26444c58c5f1305) (w 0x18462bf817d21fa 0x18440be90fd12f5 0x43f412e46118afe 0x3ec2bf861102fa)) (q (w 0x150c77a46118b0e 0x18542368c9507fe 0x1714345868509f6 0x3bda335c43b043a) (w 0x181206dc81101b6 0x18543198f7d016e 0x262c4c8839f0ed2 0x12c3fc85ab0cd6)))))))) (q (q (q (q (q (q (w 0x1cbc853460581b6 0x13ec76787a3163a 0x87466c85c50d16 0x299452f897b0ed2) (w 0x36c72187f90c0a 0x207418080dc8c0b 0x3044163837304a6 0xaec12e40dda102)) (q (w 0x3ec38d86110c0a 0x161c44085871022 0x1f9c57690c68577 0xaee15d85870ff6) (w 0x4b609685c50af9 0x39fa1b9c5c50d05 0x3d8c50a46058256 0x1714545812d0afa))) (q (q (w 0x15f601d8248825b 0x3682308c3ff17ad 0x41643388b8d0836 0x220410e8cd91862) (w 0x27e407d857f0b86 0x19ae4b882bb0096 0x28446c983690681 0x1cd439983531fde)) (q (w 0x33c451483d11f5a 0x14741ba87690476 0x2f9c5428a8108c2 0x424c02582bb003e) (w 0x12c53e866b01f6 0x37fc3e28c108477 0x1da42f187a90c5e 0x1e8c27d80de8bc7)))) (q (q (q (w 0x213c39787570eb2 0xbf44ad8e51070a 0x1da42f182f90606 0x1a5c5408a411062) (w 0x1f41ba8047134a 0x2524508810f0fce 0x3b04027869102e6 0x3b1402587f91ff6)) (q (w 0x8ec2e4841b1b42 0x19ac84982bb1302 0x12c07d8a85003e 0x37e2a98bb4803f) (w 0x262c440817d21f9 0x18cc163423b8afe 0x5f487e89911c2a 0x2d7a1bac7f90afe))) (q (q (w 0xdd487e8c85043e 0x8ec2e1857f02fa 0xaec00f866b1102 0x3a843d4417d81f6) (w 0x120a11dc769058e 0x2ea02ec48d00ba 0x2ee4c58881200a 0xb1e4c88cd91559)) (q (w 0xcdc3e6903f0475 0xba1bac7690676 0x2c7c07384b5095e 0x1f1440e80051bfe) (w 0x95413982770f92 0x6748408c1101ba 0x1e8c27d86810c2a 0xc043b489771f5a))))) (q (q (q (q (w 0xdd41f9823b05fa 0x1cbc3ab80db058e 0x1fe44228847070a 0x106c6d0909308c2) (w 0x43c72987e70b86 0x1644080bb1d7e 0x5f205dc15f06a1 0x3ec335801f000a)) (q (w 0x4b44c240058576 0x3ec63789fd1102 0x7e025800514fe 0x1d5c2ee8cd91309) (w 0x36843fc8881108e 0x394c3f385c30836 0x12c0028a7f003e 0x416487e40058576))) (q (q (w 0x1200fc88119b2 0x33bc52540059e46 0x3ee30a8c9481bb 0x7a096c3b7179d) (w 0x1428b857f1186 0x2ea00fd0ed0b0e 0x3e408e40bb84d2 0x5bc43a80da82fb)) (q (w 0x43b400f80050096 0x40d4002cf230b0e 0x7e0028363146a 0x7c5ab80051319) (w 0x12e5a38378803f 0xbbc36484f10f25 0x21ac3f3901b0b3e 0x165206dc80910d2)))) (q (q (q (w 0x2d20b7c6450b76 0x20ac6d286cb054a 0xecc80687e51052 0x8ee1e088790efa) (w 0x203c61187e702dd 0xaee6008a8c854b 0xb1e551850f0161 0x8d437b84050d41)) (q (w 0x15442da859486eb 0xfce37486be86f3 0x3a5a257c77f1925 0x2d842b544b5910a) (w 0x14b43cb8fca8b0f 0x9222f1c29f0932 0x17ec08e466b8e9e 0x25dc4478903223e))) (q (q (w 0x15d430285728cf7 0x1a9632590b48c0b 0x1aa236ec6fd1fa1 0x12e43a247338d1a) (w 0x13543e585848ef3 0x1bc43d2477f9bfe 0x1a413546f18e62 0x6523c3c6cd0d96)) (q (w 0x75c084837b035a 0xb140d58044835b 0x11fc1fc82a30596 0x165474d876108ea) (w 0x212c42687d30fee 0x6ae08481d7035a 0x127425189790a81 0x14dc7298f7483af)))))) (q (q (q (q (w 0x1fe42a9882503ae 0xb2e106868483af 0x6ac23fc2a90329 0x14744bf41ab8212) (w 0x8b419d89728f67 0x212c7ba86ad070a 0x1f4c3ef847508fa 0x2ca42cc85970e4a)) (q (w 0x1a0429b86850356 0x1ecc2ab8b490432 0x1a14412849d1d6e 0x5422e41ab8596) (w 0xdec0d681950b2e 0x212c3e99024835b 0x16c44bd41ad835a 0x1654219846c88eb))) (q (q (w 0x1bcc20281ad1016 0x25fc4c185571692 0x1a0427d84a312f6 0x6ac23a851d0596) (w 0x1a1410c882513c6 0x87c2a041ad9d6e 0x127425181ab035a 0x212a0d5c6850d02)) (q (w 0x20944c687f307c2 0x6ae75b81ab0d0a 0x3adc10f81d712f9 0x6ae0d586850d02) (w 0x25f20d6c0cf01d5 0xb2e4bf81d7800a 0x25f21f0cd212065 0xb2e0d582cb0b6a)))) (q (w 0x6ac16585c518f9 0x21343fb80ee8597 0x9447bd87f39096 0x12744ec820d077e) (w 0x14742ae8811104a 0x3fdc3570596 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,139102516093015),(5,9445872504003733594313),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,16980287575),(19,9003096605238333579460),(32,1098997070630109317),(37,21103786607845476247582119300849500191),(39,1031441426146336916),(46,8560262142083443753095),(53,59847953106111429574983815),(59,140200551743650),(68,8449568166842304110745),(72,900812294652559497),(73,954862087519273109),(76,572017632124198943),(77,9445881521099398504638),(87,12282200092),(88,131948576833616),(89,33248928387619565296934929),(90,102266259734690),(91,10805313566),(93,74357461157846294518292615),(99,67103020661321796974485639),(102,549707643026093256057979797638),(105,31435318328790635742830599),(106,262470492369517729969126883367),(107,98967322140813),(108,140204712960188),(109,633902377990552206066352316566),(110,1080933736537448515),(111,1148538315798208669),(112,563000536124137532),(113,238715522013962260),(114,105014904504479),(115,144297005627689582487645614026992335765508),(119,77380107959970117470109856),(125,8227711776020429946953),(142,3099179116718851145732),(146,73752444949314404689027219),(150,1126003273486491802),(153,64383048432322900221247622),(155,1071984270166769830),(157,954862087519248519),(158,9408924972109419585698),(161,6571758233337705072125144948351046),(162,117108257234996),(172,959367336615452819),(183,77078097811945002739769542),(185,959377234703130777),(188,633901471333153050184327233708),(190,3099179117818564100100),(191,623995533130310267332200071364),(192,103915527094429),(197,1126021967331434643),(203,8892168410377017901201),(206,17046528094),(208,418863904819781661),(211,9683608122196621010373865455463261509027451420738),(212,17614339982689639249970322231486152776),(213,9445872500154973249752),(214,4178612185840249384178319526789254),(216,139104396026013),(220,8228094621026117386380),(226,1148541613997555871),(230,604186074244249544311061151885),(231,2515288693821337065024921461604380),(232,77380587593330981645754388),(233,633901471333153050184327495884),(234,140204712902839),(235,1139494276729331796),(238,8227964015537009361036),(239,69827377872958),(252,1148522920622260386),(265,1148557008503029860),(272,1324114368627269638),(273,218259904036963),(280,12282216478),(283,454917443333464069),(285,77078097884011944035672226),(289,69218862422772157221511304),(292,810742502202318980),(293,1026919682631073957),(294,67102393575606632236327047),(296,139100905914530),(299,32038674249289998237229062),(300,11953940565911115702276),(302,1139509671972618327),(307,9372026963314640625769),(309,819750800968704134),(310,1035923583082487942),(311,1035927981531652230),(314,633901773675072221308079308945),(324,126455716831369),(331,102266460979345),(333,1148550411634647206),(334,1806001728584532012),(338,9408852905719020175543),(341,1148541615004549255),(349,68912756696696125531791401),(351,1153051809486839968),(352,100615112933508),(355,1080922741421121609),(356,1080973873946501225),(357,77380587521269540861190228),(361,9408947495607328972962),(362,31435318328795581733175303),(365,9408947495606255190178),(368,4058752127206894723113),(370,77380144857966262831538351),(376,8191075032089131950227),(378,609136323133382041685091147919),(383,1884262),(386,59544651532860622279213129),(391,4949502224636011730346007116497096),(404,41543364945224170678500901443360702644),(408,1153061709118423223),(415,1080990364607651945),(416,2109620688057955812204622354128902),(423,105014636109975),(430,12215197748),(437,633901773084934052332917293236),(438,2765624560089397066819490930677559685921710097),(439,65894242622850079749456006),(441,8302034749398522790041),(442,3726683702386955296809),(444,9076811516241478590662),(448,9076897086833086128283),(449,75564874335441879278280861),(453,68725651234845),(458,32038784983802034472189980),(459,702645114417979425),(462,132503634845858),(463,38387564200847579227545673),(467,1842008532686258180),(472,725163659088871452),(473,1148550411634221218),(474,12818825246),(477,65894390187793823386845316),(485,77380587633871624294744226),(486,77077212197062438848536726),(488,495453140528439334),(496,4178671614518770095338824699994262),(501,982952804196371692332576399364),(504,51682952798275),(505,4464607518428148318249),(506,8375677594009993519254),(507,887298196832829572),(508,896305396087570564),(509,950348591616016516),(510,124804368744580),(517,981897982156136582),(519,11953868503918762827780),(520,11953940561512800755716),(521,12027664488512367419398),(532,1026937276964864197),(533,954875284611965060),(534,1026932878649892996),(535,1026937276696404100),(536,1026937276964839556),(542,8375646055617254277252),(545,262474421489161483201370275844),(546,12027736550504854511622),(547,14631420108),(548,1013429776953188487),(557,963883583378350214),(558,1035941177416278150),(559,1035945575865442438),(561,76470978287233507569860753),(563,797212457570738214),(567,11274715176),(570,900803496478711893),(571,1148538315932745878),(575,734173611150237842),(587,15053020595190753755202),(589,923326993851793540),(591,9408979023553701060770),(592,932334193106534532),(594,309519165997544756919495245870),(595,986377388634980484),(596,122106119944511073196294188),(597,119860593524899),(599,74357830281905344760897734),(600,31435502800737171824754756),(602,1085491220154286237),(605,1013429776952729733),(607,77380587593330981982404770),(622,77078245444448234050519202),(624,6862968002277859770501),(625,314470018906910242585411444806),(626,4464598510126361813012),(646,4612122915974922108945),(651,1139537711398584407),(652,135120634614169604),(654,16979255381),(660,77380587606848380014993576),(668,7423673909982550660257605707481129),(685,4464548966684451979286),(698,118761551593620),(702,810742502202318989),(705,8449568162992536068132),(707,3394597273063037247508),(715,999917878962077846),(718,1013428127551529110),(741,119305065365576),(743,9408884439712303341743),(744,981897982156111924),(745,119860593524918),(750,1035947774888738918),(751,88521356574736),(752,3837350657680000753732),(753,628946386297930151885490462885),(754,88517128732700),(758,1139548704904274066),(764,1085493417432424617),(770,4949482416688209125642530136064153),(776,9445872506202756513861),(777,2515281262251981731506388558430236),(796,77380661380303427321823394),(797,2555846082063747991168796903096350),(815,539028372989374371601827059867854607695913),(821,72846525419895628093497476),(822,2656506796896321347588),(824,981897982156013608),(829,2535563671855190644012429787316228),(840,9003042549397011898521),(842,15436906723),(844,59243416400319521383055493),(850,8302007724499002450065),(853,1062977070777794724),(856,131401304367238),(860,563000534983155748),(862,1040457421158785193),(871,574474002033391393988452622470),(873,544983389372465174),(876,4612194981816908029993),(877,1035953272043544681),(878,4169459609948582707241),(888,4612194985665198686249),(899,468430992873914404),(908,9150634525732254580777),(914,810733705034899477),(915,1135037413527748780),(916,5152326320370296786001746906570902),(917,8560262142083443769477),(918,1144052860663316666),(921,9003074085041038721123),(925,65799361919845607718892806582099509277),(929,17614238568165740544017971682778382365),(930,13429734148748914294828),(931,13429788193594314162220),(932,13429788191944442740780),(943,1135039063399366828),(944,1080994217999302828),(945,9482563290579864764552),(946,126456656355462),(955,13503521126143398363182),(956,13429734148748914237484),(957,9408852905719019782279),(959,31435871735624144110870598),(963,609138438975003871658447847592),(966,5192925804921273132636621099106478),(967,906210496653181138927253831743),(968,1144046262788341966),(969,1080995317645164718),(970,1144046262788145326),(971,1144045712428351662),(979,4612194982366663966756),(985,139102583455829),(1017,633901773896658338971934752928),(1021,42540427871887152947586595429381562489),(1039,53199193144132843315757192),(1040,9408695262138332397718),(1047,8560320698775009566884),(1056,423388398658183190),(1062,140754468831420),(1064,9408812373322977894598),(1066,284510456374389121731173684360022534103182),(1077,1153061708313116862),(1078,9298185943824139460677),(1081,62870046294216368882516103),(1092,1751936540138848260),(1093,67102393472023290916814995),(1094,1769950938648330244),(1095,1787965337157812228),(1096,3394597273062567346196),(1097,1751958533056086060),(1098,1823994134176776196),(1099,486445941139333188),(1100,32644834507276465109377092),(1101,7859159740101816459411),(1102,1148539963052327036),(1103,9445818460256972906672),(1106,9335137992516583030937),(1107,3350805),(1109,4503148070054836992469201363058833),(1111,66527366406229),(1112,3136185199805092503558),(1116,3318049),(1117,3350817),(1119,3252519),(1122,1769972931565568044),(1123,14352044320389790793794),(1124,1783483730447679532),(1125,14499618272979467206722),(1126,1819512527466643500),(1127,1842030525603495980),(1129,9445872504003733766317),(1131,727940178934488086356751859717),(1132,4612109407376003186714),(1133,37480611392548597035008028),(1134,105015642783906),(1137,4169432591649823129647),(1143,3219781),(1144,3252549),(1146,3318085),(1149,3252551),(1150,1026913084218744937),(1152,14942340130748496445506),(1153,14610298737421724516418),(1154,1026900988382969956),(1155,224307217989731),(1156,1067410293070250020),(1157,2271892347914856037619194541916176),(1158,262470492295739760873408970758),(1159,3318097),(1160,572024230469156911),(1162,262474119626695511910847709250),(1163,31435318328795583880921095),(1164,490925348289396781),(1165,900800198816596040),(1166,9335137992517187395744),(1167,4503148070659668846165739286274198),(1168,222108194734179),(1169,4686022496006420889647),(1171,3187055),(1177,981901280825409620),(1180,1134987379439861884),(1184,1080983771162443888),(1185,100065357119620),(1186,77380144641767090962055328),(1187,83572682702980),(1189,9408965512751395758175),(1192,711654512695975969),(1198,73752334255331457840357412),(1206,15089819494550180372486),(1211,67),(1212,77380587593325485431103688),(1220,119860593524888),(1225,74357830281905344559308966),(1230,4169360517562305421329),(1246,1144031963700273247),(1255,73753035317191154398240964),(1257,633901773564598933446817456290),(1261,1139503075641204841),(1264,1148557008704086178),(1268,3984965149811403989012),(1273,3984965149812410720297),(1286,3837377668281373466665),(1296,69823325301027326650556453),(1304,31435871735624144043712580),(1309,13422362676),(1310,1026930674324283433),(1311,2150098844208105591415719610859524),(1313,2150098844208105591415721020260358),(1315,32988905766931),(1316,4686026999605779816518),(1319,1116972980930379896),(1320,77380587633871627583520972),(1323,77380587593322183271899293),(1333,69823657410009289765077124),(1341,1080989268317249641),(1345,1008926177124515936),(1348,9445872502350774812829),(1351,1026940575633997924),(1356,7969930299079091871753),(1362,125908511531209),(1363,3579064709402958495773),(1366,1144034165945630846),(1371,954873080286290009),(1372,3800466180030908219465),(1373,1008923976489967705),(1374,3579064714901120999494),(1375,3800466176732373336143),(1376,1080990366620917865),(1377,69827377741886),(1378,544987237797502998),(1379,4612172457770585071684),(1380,69825297276990),(1381,1148541614333493401),(1384,1071984270166614182),(1385,572025879736934462),(1387,1153061708313116883),(1389,423386749323337750),(1390,1153061709319864533),(1391,9408839395470833500310),(1392,9408812373322977501337),(1393,7969952822025367494789),(1394,68010120926460533521105029),(1395,1153060609405649132),(1396,1153060609606852813),(1397,495453140528439366),(1399,12950091770787864870978),(1400,17114833077),(1401,1148541614937538720),(1402,3837377677628765970468),(1403,73753182891143743537709225),(1404,1253416),(1405,40),(1406,74357498236005668642955430),(1407,8523368657784919367830),(1409,7933005284632488460420),(1410,1384611),(1411,9002984002601856114889),(1412,88859885123836129285840932),(1413,8191327264457543114887),(1414,977381184965869640),(1415,7674552683927042113669),(1416,1148550411634647238),(1417,57429843203460139597349006),(1418,972894631259349140),(1419,1040455223679312073),(1421,1153060609002873020),(1422,981897982156275784),(1423,262470492037476332793191841836),(1424,9408924976506190790818),(1425,1376296),(1426,1080956279747190889),(1427,37783101313563761207640132),(1428,140754468946101),(1429,122407650373614628820762655),(1430,68914417101837637952241694),(1431,1139529467276443796),(1432,8560262140434176327816),(1433,1067409743313969188),(1434,139104395829405),(1435,7969952819276588228755),(1436,1080989265096024169),(1437,1026904286313717869),(1438,4949482416688578056022604863799428),(1439,77380586976267454355152916),(1440,544983389372448788),(1441,68010047053911997807755400),(1442,8302007728899599098006),(1444,1139534415481462938),(1445,1080989266169765993),(1446,396363501016604692),(1447,633901773564607953290590052518),(1448,563017030140600349),(1449,53198639728292136364343429),(1450,4169419074803425943564),(1451,249),(1452,345764107516461582118808967110381446242440),(1453,5152286701149998147341654684778638),(1454,8560320698775210991749),(1457,9445881522749001547998),(1458,900803498021822473),(1459,32039670540121858879045636),(1460,2150190453584585897409895756611588),(1461,4612122919274195583053),(1462,11990861078954968186946),(1463,563007134804353069),(1464,4685909892270431813702),(1465,9224371956382669463709),(1466,76473561146694288360972489),(1467,75566866777478066511241399),(1468,137997232881726),(1470,3837377660034230853670),(1471,3579064713801609158685),(1472,3726683695789549985833),(1473,1153025970023956541),(1474,1153025970023145505),(1475,1080989267109322861),(1476,572010484829167686),(1477,9445818464106941382829),(1479,1148555905367113890),(1482,139100905979932),(1483,77077913362524161107681449),(1484,1153054010859135129),(1485,138001393885276),(1486,8855464086055177527368),(1487,1026930678417760325),(1488,563017029805252677),(1489,1085493418036633764),(1490,34155733468820477919436808),(1491,6936818032816711508108),(1492,130300517498972),(1493,34155991763778153038266436),(1494,4612172457770585071636),(1496,68725651431484),(1497,4612122915975459274812),(1499,3247009800328159985684),(1500,552174456161016907438387986568),(1501,900799097895395409),(1502,6936696433977102311557),(1503,13423272008),(1504,69825297104947),(1505,3579064713801609355332),(1506,3579064713801608962068),(1507,4464548966684317450269),(1508,1153061708783009975),(1510,887259710033141842),(1512,9445881522749001547966),(1513,314470321470415540720478142508),(1514,819740900598718549),(1515,9445872506202756776100),(1516,9408965508355497320607),(1518,68725651243059),(1519,563000534983155732),(1520,1031443076219043973),(1521,73752334255331457840357426),(1524,7859159740101682143365),(1525,39881383643390443131807643919503704200),(1527,4868332964281059952614886513688712),(1528,563017031214735452),(1529,999917329071923353),(1530,563017031214342189),(1531,113260906021007),(1532,107),(1533,534854476108556421642831863844),(1534,70125667467947571225600133),(1535,9002984003701568995476),(1537,4612122919274195181597),(1538,9445818464106941358256),(1539,113260906135695),(1541,495453140528291910),(1542,33249297426088779860983830),(1543,72845455265533977341075592),(1544,572024230469492830),(1546,41210733388109899868707539066578862216),(1547,6936754982421794029713),(1548,74357239914028594649227462),(1549,4685981958661636489264),(1550,9076811514592278274246),(1551,9076770979995400183955),(1552,972895730301067411),(1553,1148555359034204343),(1554,1044962118283944007),(1555,1026930678418055273),(1556,1080990369707925609),(1557,31435871776160389450506278),(1558,9408884439714383716527),(1559,554003234286264390),(1560,9445746394416463552672),(1561,77380144799411771631329440),(1562,77380144799408473029337248),(1563,9445746396066469306528),(1564,563017031214735420),(1565,9076870067985174544455),(1566,67103020796430335752716433),(1567,34155991723237509718745096),(1568,42540427933790804778730348263859986642),(1569,277332120402588641210264829996),(1570,69827377725500),(1571,3800452665933491150870),(1572,4464575988282216226838),(1573,4990022472863264745527480802885670),(1574,9076811516241478590614),(1576,9076843046387409870919),(1577,38551993393280761245843148327401603204),(1578,6936818032816711508116),(1579,1035937873579024425),(1580,9445872513900143747260),(1581,9076843046387410083975),(1582,41211057936378048911392574108870181030),(1585,77380587521266241387331744),(1586,42374213577184149730500987348122329238),(1587,1490996),(1588,8302021240249378193558),(1589,8892371100950437871782),(1592,4058752127208035786790),(1593,1260136398396154683171413077981061528412110854),(1594,62871559003799854343397511),(1595,70126220906302428157116551),(1596,9408852906269715611798),(1597,262463237855265752723526688774),(1599,26599504248259489650868229),(1600,4464621031974131597329),(1601,76473560948479821878239326),(1602,1080947483116707881),(1603,1112516666678870180),(1604,9335137998565105508516),(1605,6494006103054195196039),(1607,1080973871933423697),(1608,65289669037080275546398856),(1610,3800452665933491224649),(1611,633902378211998707192077582498),(1612,262473514794756239832910438404),(1613,1080973869852729385),(1614,9261364533069014925476),(1615,454896551270432809),(1616,572025877991768095),(1618,4612194980714644938793),(1619,14315051745353585434628),(1620,4612172464368527310884),(1621,34155991763778153038249992),(1622,3247009800328629886996),(1623,9445881522749001294014),(1624,752191854459879465),(1625,2535563671855448907461402672087084),(1626,69825498669118),(1628,9261373529272213880982),(1629,3579082731499056005151),(1630,1139531116677685405),(1631,7932901679850289528979),(1633,100066362884112),(1634,307042076661112988414421516332),(1635,414381199403425812),(1636,436899197540278340),(1637,4685909893919765954589),(1638,4685909893919766388768),(1639,9445881522747390746814),(1640,3579078226249959866399),(1642,67102393472023290447011975),(1643,140204712845471),(1645,65289669037080275546341511),(1647,9408812373322977894601),(1649,36059670601442674507880189687623368720),(1650,8228216240753963761694),(1651,62871559003799854209179781),(1652,8275502924778873340439527057719362),(1653,9408924948467973095583),(1654,277331515939669825596911108140),(1656,572019281996062790),(1657,4169401060405654691872),(1658,69825297080351),(1659,62129588469840),(1660,7932996253789706584092),(1661,4685981960860727042128),(1662,88521222373392),(1663,16912310332),(1664,37783101295547713162223652),(1665,61964864639088882328150149),(1666,1010196855527141268650463993922),(1669,8389484636),(1670,7969961827575153287318),(1671,68725651243067),(1672,69827176046639),(1673,563003285641535555),(1674,69825296998447),(1675,1499299),(1676,307042983687519092713074475052),(1677,33853833920188962826453008),(1678,3984965149810598518789),(1679,1040453574143418569),(1680,8523220018653901873302),(1681,163),(1682,9076798001594171465878),(1683,9408979023553701462238),(1684,9445818456959042035872),(1685,77380144848956864352297136),(1686,58830852235300),(1687,9408979020803647135934),(1688,68725651152941),(1689,562998337637851213),(1690,9408924948467973087389),(1692,468430992873758767),(1693,486445391383175204),(1695,31435871780665638412476448),(1696,9298163434072474353694),(1698,1148557008569884834),(1699,77380661380308928101482672),(1700,486445941273698372),(1701,9224227823600260079773),(1702,17114325164),(1703,140754468757692),(1704,141299458998384),(1705,468429892825489444),(1706,17614319690372888063741565640496234533),(1707,42540427881791578886206098734184661142),(1708,37480832969660160073408558),(1709,8523702366),(1710,141295700902000),(1711,31435797993684395570643021),(1712,9445881516150925017278),(1713,1071983720276877513),(1714,9408924972110828986569),(1715,1098996520874180756),(1716,1004420926618451998),(1717,1153060609606975597),(1720,74357461157846294518423702),(1721,4612172464368527114300),(1722,31435650374690861012795400),(1723,4169459613798484017169),(1724,37782769240639187515318308),(1728,1098996520873787461),(1729,1040449725718405270),(1730,9408924949568290160800),(1732,74356870862035935812698271),(1733,4990022472863264925714901640593543),(1734,100067437314064),(1735,572007186361409558),(1736,572024229395554366),(1737,69826370846779),(1738,1139534415213011077),(1739,720662261975318589),(1740,4685981949864469717065),(1741,77078097884006441846825117),(1742,2271899778577775274351287710793772),(1743,2271899778577775274351287710793789),(1744,1139531116745236676),(1745,68725651497020),(1746,8892375605650314944687),(1747,9408947493957323702462),(1748,7969961829224622252167),(1749,9076798001594171441302),(1750,414381199403425860),(1751,37480611392548597034950684),(1752,37480611401557445557133340),(1753,563017030409265229),(1754,1035953266741813289),(1755,9335137992517186986129),(1756,72846304000439192561197192),(1757,77380587593330981109899426),(1758,77380587633871627650302125),(1760,33551565774483883175895122),(1761,122408425186410819356295234),(1762,119688342092277903713206338),(1763,4612194982366664065072),(1765,9076798001593969721415),(1766,1135007168165814357),(1767,309519165813126866225137885252),(1768,4686017992406793510960),(1769,968391031363379333),(1770,68726725247067),(1771,574473094970082794893887996036),(1772,72846340893919642727358599),(1773,574473094970082798742581878982),(1774,633902378359595187678180262094),(1775,633902378470248625024578281678),(1776,65289669010057028514799751),(1777,7969916788280344584325),(1778,8191327264457543311495),(1779,1004420378071195782),(1780,69827377872990),(1781,7564011834922329342097),(1782,77380661420849022000152751),(1783,9445881522748665798861),(1785,32947102855668269822156882),(1787,12027664488512367419431),(1788,277331515718200808123054522372),(1789,152464613140491769042260038217263231836221),(1790,563005484664791117),(1793,3579064711052628590623),(1794,1148538315999994054),(1795,42374132388109497791028127430919815206),(1796,1076486768202145926),(1797,122608969900183),(1798,981886983952621719),(1799,3579091737048036671505),(1801,77379554490087314904653984),(1803,1035950524204638342),(1804,633902378470293669817414828194),(1805,77380661420846272550281435),(1806,1004351101254385734),(1807,1153060609606951141),(1808,34155733468820477919436817),(1809,334876068736615116461166612390952561721492),(1810,77380144830940816776732848),(1811,74357129233564152391721113),(1812,4612122919274195189789),(1813,131951663980649),(1814,131404995559591),(1815,5192923329041194570895913798467746),(1817,57430433512784046031290513),(1818,4169450606599229276177),(1819,63778253305456582278062212),(1820,508963389319012425),(1821,572019281996005438),(1822,1035937876733272169),(1823,30225949719762040749342724),(1824,9335178535359663800493),(1825,1080973873006977129),(1826,9003096605238333579428),(1827,9076770979996407218326),(1831,123314344747336099095494722),(1832,2150098844208105591414070947512326),(1833,1031448024021876937),(1834,1035925232349929606),(1835,77380144848956865694474416),(1836,3726679202636424093716),(1837,508966138433806372),(1838,2854842513474000280329566383196065650500247714),(1839,77380144799411771564171424),(1840,75566940623003906559590578),(1841,9445881516150320775343),(1842,4169401061505165942801),(1843,9445818456959444771017),(1844,972894630990553221),(1846,9335137992517187010705),(1847,9076883578784056991945),(1848,9408884439714182586569),(1850,9445881521099398504670),(1851,8781695141208057897161),(1852,9445881514501254799550),(1853,9445881516150522241214),(1854,8523368657784919343254),(1855,70126147096801536703266948),(1856,140754468831389),(1860,1153061708514320543),(1862,8560320698774204096645),(1863,16644251768),(1864,65288930955623952536486021),(1865,9076770979996205965462),(1866,1076417492459208774),(1868,77380661308242536426627217),(1869,9076798002144061571207),(1870,74357461301979076927676551),(1871,14905446626656480772125),(1873,118761551593493),(1874,7969952814319322701874),(1876,1139528917520589001),(1878,1139528917520195737),(1879,9482599315528928624776),(1880,72846340893922941463986312),(1881,941305654743367768),(1882,1153045214564909209),(1884,4381525409328206670678544033579140),(1885,8302034751047589240992),(1886,9445872510601608413346),(1889,1098997070629601427),(1890,1031441426146336915),(1891,77380587593308440987287714),(1893,4990022473165680938140083596443780),(1894,5192923325413752957197884228796568),(1895,9445872495206566863053),(1896,65289669010057028514816133),(1897,120),(1898,9076798003793396162695),(1899,1040449724912705683),(1900,62871706577752443885592712),(1901,67405584369311056089612424),(1902,534855084371945943980223701127),(1903,4990042282019735149658621567631494),(1904,9076622340864584368191),(1905,65289853509024612403519621),(1906,9076798003793396162710),(1907,1148557008301646007),(1908,1148541614467735735),(1909,72846340934460285912645768),(1910,17047036030),(1911,1139543212245655740),(1912,7932955736241568268438),(1913,140204713058533),(1916,9371954918370355814558),(1918,586853704731496090487578239174),(1919,463926291520200745),(1921,9408911461862038323398),(1922,589329584920792349826102902918),(1923,544994935452770340),(1924,1044962120431427623),(1925,5132071149981424160061995609325730),(1926,1040457421293019305),(1927,139104396083357),(1928,17614238560735380151456110419145769004),(1929,572025878662783005),(1930,633902378470275652120437309614),(1931,1080990367828877417),(1932,77380587363618262116221088),(1933,563017029805056045),(1934,3579091737048036663313),(1935,563000534513369133),(1936,131957436235919),(1937,169),(1938,4685981954812338757649),(1939,74356907868128918665355417),(1941,1031442526463664276),(1943,32947065903626729439174726),(1944,1153061705090981983),(1946,631423777755100336306609701014),(1947,1004372544080191591),(1948,572025879535558743),(1949,5192923329947888935605785563857064),(1950,72544293960492768682025108),(1951,1076422440597127248),(1952,1031441426750709908),(1953,4169401058206430109728),(1954,16912932988),(1955,1130537661184376980),(1956,9371972902526926135401),(1957,1153045214162182304),(1960,9445818456958840676512),(1961,75564874335441879613825181),(1962,140204713033911),(1963,633902075796053850299794063534),(1964,17047150718),(1965,1153060609002537133),(1966,9335137996365679403184),(1967,8523364151435908554902),(1968,1139534415213011092),(1969,77380587178931090075590697),(1970,534854480019712092008292262036),(1971,4464621025928227135520),(1972,4464575992129231691817),(1973,30830043577577798159613956),(1974,633901769136772302177871241257),(1975,633901773527669405504108732564),(1976,15436537958),(1977,454892702778163205),(1979,1153060606586691772),(1980,1040457422299799716),(1982,4058752127208774099017),(1983,3689691127350883926025),(1985,40545774391147199097533208290486984774),(1986,9445818456959444754633),(1987,34155733468820477919436807),(1988,1153045214162190493),(1989,1085491219550249117),(1990,33853833920188962692194320),(1991,279808000370424893023302664236),(1992,2555846082366163931527589801771038),(1993,572025878461669447),(1994,270245118056177705),(1995,4612235505966143651917),(1996,1918587496001439842308),(1997,36574175444404036694171677),(2000,1080973868241920017),(2001,9408852905719624155286),(2002,9445818456959444689056),(2003,572019281391935567),(2004,1139534415213011140),(2006,69826371084375),(2007,9445872513900345131069),(2008,2576128491667288936085707345477676),(2009,40546159957512831582515614891845533829),(2011,77380587633871627583324333),(2012,124808865546388),(2013,436900846807654432),(2014,16912818300),(2016,3837386691974174916615),(2017,3837251556495415623687),(2019,3800484189480675614761),(2020,2656412220204165152772),(2022,68725181423645),(2023,262474119257666047147497807878),(2026,4686017983609291030598),(2027,7268503610982702424105),(2028,9445588753034396278929),(2029,1148557007495823388),(2030,17114325144),(2031,999917878961954963),(2032,454892702778335252),(2033,4464535452036943650886),(2034,1153045214095081625),(2035,1067448230181314708),(2037,4686022496006420889679),(2038,4686017978111397322825),(2041,3726638666391285735444),(2043,67103463518288104782012566),(2045,117111478493317),(2046,7969952820925856006277),(2047,9076870067985173766183),(2048,1071983720276615337),(2049,4464621033075992297545),(2051,1499256),(2052,119860593524919),(2053,1153045214162190481),(2054,9445881521099197178046),(2055,8302034736750850654350),(2056,69827377856604),(2057,39549218670826019240489833975731912791),(2059,549493036447842323),(2060,4381493223491685054086858595696774),(2061,1130507972356915350),(2062,468429893160902701),(2064,846764701413228677),(2065,2150190453584401461496005454520324),(2067,1472713363241877508),(2068,314470926228392185669124931588),(2069,4169459613796068098093),(2070,68726725238869),(2071,8191327264457341788313),(2072,1652879341253935148),(2075,69827377856572),(2077,21104030009139818081447655068085469228),(2078,9408924972111030116527),(2080,4685909894469522219088),(2082,1035941177416278159),(2084,4612122919274396975184),(2085,68723436593188),(2086,572024229798355023),(2087,819740899793084437),(2088,3837206520499544596488),(2089,1139548161054703773),(2090,68726725271643),(2091,68726724976693),(2093,2150158270771006118243477641109550),(2094,572025879736934494),(2095,508967238012370989),(2096,8275502925988131246486228056948781),(2097,4501284810151336255514),(2098,3579064713801475137568),(2099,819754098697609237),(2100,4612235519711716900941),(2101,7379508363184359145493),(2102,1026930677478531177),(2103,4612235524108219752525),(2104,972894627433619589),(2105,139104060448925),(2106,1031443076219117701),(2107,752161617890566214),(2108,7268863929742976516229),(2109,77380144857966263972266129),(2110,8412471989218493407262),(2111,554003234286264358),(2112,4685981958661636603942),(2113,1035953269896061033),(2114,20771337609745775615891122542405337132),(2116,468430992672546863),(2117,4169432579004164341805),(2118,4169401061505434845257),(2119,65289927296000907107434631),(2120,119989023840511190087385094),(2122,954878033323925636),(2123,508963938873499696),(2124,4686035993059998187599),(2125,9445746396066468855967),(2127,1035953268822319209),(2128,9445746397715736682697),(2129,1324114368627269641),(2130,68725584339004),(2133,900803496478711895),(2134,33249297426092078463115337),(2135,9335083949870810767524),(2136,626471413245770012429722747048),(2140,57430876234641815261855886),(2141,72241545438261959650369609),(2142,4949442797771027205445552335634564),(2143,1148557009576845474),(2145,9076653868810755031091),(2146,72846304040972138493558980),(2148,1245236),(2149,42540468350014889909091586831377022998),(2150,9408852910117402280088),(2151,2080894),(2152,1026904281481289765),(2153,9076653871010919268502),(2155,1253428),(2156,52),(2157,8523233532201361793186),(2158,32989308690452),(2160,74357498236005667501957255),(2161,6641530511650326749316),(2165,7181320242),(2167,14315123807345938309124),(2168,508966138500735047),(2169,9335137994714801275044),(2170,1031444175731146949),(2172,7268485594932174037033),(2173,4021858607171692167176),(2176,9445746397715535339721),(2177,15033639008),(2178,1835104),(2179,1474612),(2180,16912687228),(2182,16107380848),(2183,65894242622850078675615876),(2184,2064508),(2185,10470236188),(2186,14610330271413866733609),(2187,14228578388),(2190,69825297096763),(2193,15302320228),(2194,1867876),(2195,13423026248),(2196,1638472),(2197,1966192),(2198,15033884768),(2202,1499188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570154 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4c10683bf01dd 0x22861d1884c908b 0x3eda422c49d108a 0x2d44228e1f0fee) (w 0x2d240c88825093a 0x1fee1ab896f0ff6 0x58c2cf83e106a1 0x1f643e983cf0b76)) (q (w 0xbb480743e18fb6 0x25fa422c3cf06a2 0x14740d584a307c2 0xf863fd83570596) (w 0x228e28e816312fd 0x150422e87b11325 0x3144bf85bb0b3e 0x1a1c0f58343017e))) (q (q (w 0x21143f687ef041a 0x211c1e7851d0946 0xd5c3fd83e11146 0x127441281ab0596) (w 0xd0c407897e8687 0xd0e165851d06ae 0x8a6114822b0fe1 0x26144c587692005)) (q (w 0x11fa115c97b1322 0x1a41a843cf8036 0x129c0b28d8a87c3 0x1fdc214824b008a) (w 0xdec1bf80ad1096 0x12740ca82a306fa 0xf3c2ab880f104a 0x23746b880b4808b)))) (q (q (q (w 0x25c4202899c815b 0x25ec4a6898b1306 0x16843a9898d0596 0x213442587f70356) (w 0x167c22e80ad0746 0x5408481930216 0xf3c1aa8091008a 0x83410f82190126)) (q (w 0x203c5a48b290946 0x16fc2de8557104a 0x18f40d585bb0b6a 0x1d4c450424b9102) (w 0x167c22e80ad0597 0x5408481930216 0x128c2a08091008a 0x24c2ab880f093a))) (q (q (w 0x1172022c8251652 0x541a2871d1e0a 0x6546a783ed0fee 0xe8c1898fb70f2a) (w 0x1172048c29f0546 0x540c9810b015a 0x355c07740938946 0x24c0ca837b109a)) (q (w 0x128c2c8809111ba 0x2094611880f093a 0xd540228e6d0b7a 0x16fc2da85bb0d0e) (w 0x18f44408b490356 0x6541bd87f28123 0x2442cf815d068e 0x209424e80451cda))))) (q (q (q (q (w 0x16fc2ab880f1692 0x1a1c0d585bb0b6a 0x11644083550c7a 0x24605f82971e31) (w 0x2fdc3588b4f1de1 0x18c22e80910a82 0xefc0b181eb0b3e 0x203c24e84a30322)) (q (w 0x23741f640918aae 0x6b2049c39d0ea6 0x4e401983bd001a 0x3bc3b080a3052e) (w 0x1fdc04985411e7a 0xe94839818d1096 0x128c04880450316 0x2d244128b29093a))) (q (q (w 0x6ac2dd85b50b7e 0x11631e88810d0e 0x3dbc0dd8db70155 0xd0c3fb83cf074a) (w 0x444f382290272 0x127402282a10036 0x203c5a488251652 0x16d42df85bd0aae)) (q (w 0x92c440863d0356 0x24628e81d6808b 0x25fa049c63f0661 0x11602280ad86ae) (w 0x11480383570121 0x75c1ac8a6c808b 0xd644c64091803e 0x42e225859481df)))) (q (q (q (w 0x16d46ca8135165d 0x3d2c25541938aa2 0x64c1d282191eee 0x27644eb85b51f52) (w 0xfda0c9c8810036 0x3aa46d483bb1842 0x16d47d48d9506d6 0x25fc02288810aa2)) (q (w 0x6b6321891c832b 0xd4c0c9819512f9 0x15f20cac0450122 0x133c4268bd70746) (w 0x220429584170eae 0x92e32190a08453 0x190c1bc8fdf1d95 0x15442da8d951d9a))) (q (q (w 0x2204022897f101e 0xd4c0c9819512fa 0x3522048c091008a 0x13c43df4193880a) (w 0xd0e3d98090832b 0x42e32185bb0215 0xd16219876718b9 0xfea1b5c3e51099)) (q (w 0x42c6f28fdf0e56 0x203c2dd851f0896 0x2cfc4b943798c86 0xdf64b8837b9306) (w 0x41b404888810e4a 0xdfe1aa835301de 0x3bc836888106f9 0x26221bec35506a6)))))) (q (q (q (q (q (w 0x6ec7b784cd035a 0x41cc10c837d021e 0x114440837f074a 0x58c706437d8686) (w 0x237409c8d57036a 0x114255801d0026 0x2441a983430aba 0x41cc3ac87570432)) (q (w 0x22041d2884b104e 0xe4055437f8fee 0x383401cc1b7036a 0x149c273859f02c6) (w 0x209c1bf86430d0e 0x212c3ab87590fce 0x22041d290730432 0x1fdc1a1880f008a))) (q (q (w 0x8ac1a586d48157 0x212c39787e70b3e 0xdfe407884d1a9e 0x1a4c36a822721b5) (w 0x3cec397822a844f 0xe6c1d182270e36 0x13ec27584e706fe 0x203c44081ad0d0e)) (q (w 0xd4c07783591dce 0x190c1aa837d0fee 0x35ac11541ad8686 0x149427385950fce) (w 0x89e32184fb0cfe 0x262c6428c8f1835 0x274c777422b9322 0x25c44c2822b0e96)))) (q (q (q (w 0x89c71e888112de 0x89e10f87f71102 0x25344c58c8f06d9 0x42c4721897112f6) (w 0x203c0d6821f044e 0x11d41a183591dce 0xdf43fb835301de 0x18420d6c09106aa)) (q (w 0xe1419d8cad045a 0x11d44c48757109a 0x11444081ad0e4a 0xdf41a980ab01de) (w 0x2ae1a989730122 0x384a0d6c3ad1221 0x4312113c5bb0c86 0x25042ee83f70776))) (q (q (w 0x16ec00c801d0026 0x1d441b58f5c8457 0x30c40058a9106d7 0x1bec37486f50456) (w 0x8ae36b85bb1102 0x30c4005836b1695 0x276c1bc822b0ce2 0xd5402288810dae)) (q (w 0xd0c05585bb01de 0x1c94114837a8017 0x8641a989711102 0x2441aa88811862) (w 0xd0c00580ab0b76 0x2c12589888017 0x22041a180ab0b76 0x203c793400b808a))))) (q (q (q (q (w 0x2463fb836c808b 0x1b52005c3570015 0x2ae40585950fd6 0x28aa114c00b1449) (w 0x28cc8338b3f0122 0x14c42d886ff074a 0x288c4f7895718c6 0xd8c00585d3146a)) (q (w 0x18f47f284fb1e96 0x220410e85bf0d0a 0x2c50480918452 0x3d2c7f285d10a66) (w 0x8742df86850c7a 0x14cc2e9422b9102 0x3d2c31e822b0122 0x8740058fe50d0a))) (q (q (w 0x2462ae88810b7e 0x7425583f71f51 0x14cc25d89330032 0x229476785408457) (w 0x3d2c31e822b0452 0x22040488fe50d0a 0x2461af85bf043a 0x6aa114c7d315cd)) (q (w 0xd8404841ab8c7a 0x5be403816e8123 0x24461882270ba5 0x220410e85bf0356) (w 0x2c4ba40918016 0x89e3ee8cb88357 0x165c2cd85e90cc1 0xd0e3718a308457)))) (q (q (q (w 0xd7e3c484571e05 0xd860b2815d07ed 0x21dc5888de710d5 0x37a4612858486c7) (w 0x2c44034829a86d7 0xdee1c78f9486f3 0x28921bec5f3092d 0xdb21bfca270a3a)) (q (w 0x24c43a443a38a26 0x187c1cf43cf919e 0x10a640b84a487cb 0xe2e303838b107e) (w 0xf92214c8190851 0x3e3c3d143e58b4e 0x129e081816688ff 0x12ee2a586291929))) (q (q (w 0x3f8a266c74b1911 0x12c22a0c54b0bb6 0x1e840a144b1896e 0x2bbc31b457d8e62) (w 0x17462d78bc48b7b 0x3cd22edc4d9163d 0x13e640384f309f2 0x44c848461183d6)) (q (w 0x19fe2a4856a8c6f 0x165c06684f303c9 0x7960fa8e0e819b 0x72e33781cb0cf1) (w 0x15aa3a4c45d0b3d 0x189433747539762 0x100439b8ac68ec3 0x1b046fb86be8f43))))))) (q (q (q (q (q (q (w 0x1fce2f98dd48d7f 0x250a3fdc6451899 0xefc1a848458582 0x22aa450c80f02c6) (w 0x5445a248a382c6 0x18243d048a58b7e 0x22a60ab89428f43 0x1b4436582ef0f29)) (q (w 0x240c47d86be9157 0x22de4008572915b 0x15ca461c5ff0cdd 0xccc6b945c78b8e) (w 0x23562028ff30d46 0x237e2a590550b09 0x143c474c6170cdd 0x23ce2e2857491d7))) (q (q (w 0x3a6a47fc6431d35 0x874579491d8c7a 0x20ac72e8f02924b 0x1df438587e51052) (w 0x1622499c8771cea 0x1bf4557493f8f8e 0x252629784869283 0x20f24a9c9cf02fd)) (q (w 0xe4e46784a50726 0x14f6442853d2015 0x21122bcc12b0af1 0x14ac224801d0026) (w 0x256603d887292ab 0x15a24b3cbdd193d 0x180c33c497395ea 0x115c25749938a0e)))) (q (q (q (w 0x3d427680ea895f 0x26663288ee4932b 0x103a4cec7c91871 0x115c60c49ab91e2) (w 0x200409249b19016 0x7ec17841258aaa 0x240c33d8da285e3 0x26d631e8ee49367)) (q (w 0x43124dbc65121e9 0x10742bc49c388a2 0x23ce09488f28af3 0x2d6c5ac82e300d5) (w 0xabc19d406b8172 0x41c1fc49c98562 0x21dc6a34107807e 0x17fc6998678939b))) (q (q (w 0x274e3aa8d2a939f 0x1c463a687110f85 0xeee1dd844b0025 0x5d24edc4210ae9) (w 0x1dbc65949df824e 0x148c6488b0e93c7 0x34fc45649e5810a 0xeec2cd48ad9e86)) (q (w 0x15447548d250ca2 0x3409a49e782c6 0x27b62198aea93d7 0x27be40781631899) (w 0x27c63dc830d0f2d 0x1cd46e882af1cb5 0x27ee0c083ec855f 0x1f0a4fec6591b35))))) (q (q (q (q (w 0xc043d549f193e2 0x31442c24a018dfa 0x14b47124a119bd2 0xc341288dba9427) (w 0x436193810c942b 0x9a257c80b095d 0x28c687a8a198e9a 0x29067028ed508b9)) (q (w 0x292e0b1880f0b3d 0x1652526c7fd0859 0x389a529c5510b72 0x7fc0f34a6d901e) (w 0xde422d4a8d82c6 0xa5c075445b9622 0x2a8e43c8e749537 0x13ac2738ad710a1))) (q (q (w 0x2aae3a7802690a3 0x326250ac87f1429 0x35146574aaf8056 0x7c43394ab3900e) (w 0x201c70c4ac78c4e 0x21d45594acd90ea 0x1c1417786d09567 0x1e5440584510d26)) (q (w 0x1f424247918f22 0x2b3e0428e368f2b 0x3be2456cccd1159 0x201c6934ad58932) (w 0x2b9e18d8fd895b3 0x2b663c1865515b1 0x12ba576c4011785 0x1e3c42d44af8e06)))) (q (q (q (w 0x215c26d846c8f1f 0x21ca26dc62309fa 0x134222487380f2 0x228a222c46d08e6) (w 0x13f433748a383fa 0x21e43cb4aef8c46 0xb6a579c7bd0f86 0xf1c66a4af5900e)) (q (w 0x2c3e22c8e7c9603 0x90e03f844f0485 0x2c6618d888520f5 0x2c7a594c12b20e1) (w 0xc6c07a4b458c36 0x4a45a14b478436 0x2d2640585989687 0x1a8a5a5c6271f35))) (q (q (w 0x44741d742b5856a 0x205442d8de905be 0x34a25a7c90111ce 0x544f54b59910a) (w 0x2d6e05c80f093d7 0xc2c14b8181174d 0x2d864148ddc96bf 0x2dee3fe84271acd)) (q (w 0x171a5c6c8791ac1 0x21c46f745c78fea 0xf2c1798b628feb 0x380a179c82310d2) (w 0x21c417943cb89fa 0x2c8426e42f38ff2 0x10741b08d8290e3 0xf4265842a86c3)))))) (q (q (q (q (q (w 0x1cc444b8ff29643 0x134c3bf4897880a 0x152c2a68c7289a7 0x256629789588eff) (w 0x7f414b83b92171 0x4dc70583508773 0x2034385825f15a2 0xd445fb81e28e17)) (q (w 0x133a568c323030a 0xb7c81841cd839a 0x3eb4561878f223a 0x36225c8c8150c52) (w 0x165c3f7843320ee 0x103a5c9c1630b32 0x16ac2394ba7804a 0x203422a90e0975f))) (q (q (w 0x281c37f8a64976b 0x2ee40680ba9787 0x29823d9c7b312f9 0x25067218a031282) (w 0x226206bc0d7099d 0x236244cc5b1080a 0xdaa46cc5470bee 0x37a435a898504be)) (q (w 0x15142d286d70b0a 0x4ac250425f8006 0x106c55544a18242 0x14b424646b58ffa) (w 0x2aae3fe8e6094c3 0x3c423fdc8070ff5 0x3eec33986770be6 0x1f1474a886e978b)))) (q (q (q (w 0x12cc7974bcb9026 0x37a25e7c4b12022 0x2f6e5618bd785be 0x3a225eec18503d1) (w 0x191c4f74be590f2 0x41e112810693df 0x2ef2112c2a309c1 0x1fdc5ba44e1841e)) (q (w 0x2ef64428b9896eb 0x2c1a348c7fd0d21 0x20a40494b078b86 0x92e2dd824a8127) (w 0x247227cc4f709f1 0x1c3c509491d8aae 0x270e2dd89c29427 0x3622428c65510a1))) (q (q (w 0x17145a14be7901e 0x12fe43f84be9687 0x295a5f6c87f1d79 0x202411d4a5790fe) (w 0x184632d86108477 0x22a21e7c71f079d 0xefc54648a982aa 0x2bb62d68aec951b)) (q (w 0x3c2a390c7211885 0x21fc2944c018fba 0x25ce20289728a53 0xfaa5afc21516bd) (w 0x1ff430243eb87e2 0xd8e1bc836287e3 0x2152302ce931c45 0x1e7c2be485589da))))) (q (q (q (q (w 0x197e37e865e8afb 0x12a3cfcd5b169d 0x9c41d1404b9a5a 0xdb637e836c8747) (w 0x3d407682e7019d 0x288c3738a2c85cf 0x2d3e71580028dfb 0x2d3c592835512ea)) (q (w 0x2d3e5de8b258006 0x18bc4654c0992ea 0x97c83785d91827 0x261c22688151312) (w 0x30241ad8f0d131e 0x9c438089290a3a 0x25dc35986970f32 0x2c945d1800308c2))) (q (q (w 0x24cc73890cc9833 0x30645de8b051322 0x1b5c59286931746 0x41bc6094c198006) (w 0x261c40a8c0904be 0x25dc28e898f1322 0x3024314825e9827 0x2d3c4c789911826)) (q (w 0xa1414d425f8a3a 0x1b5c60c825f139a 0x9c438089290a6e 0x11840018b250f32) (w 0x1f4212fc6b30d2e 0x1b4c1d4813f2186 0xa162a2881503be 0x35e3a680d71745)))) (q (q (q (w 0x4b2380c51d1e89 0x6364168181031a 0x15a42b58d0b155d 0x22142f286869253) (w 0x18cc494860b0cca 0x1854314862f0bcb 0x1c0440a906f1422 0x1b5c2d28545101a)) (q (w 0x2c9429b84610006 0x9a380c6930d2e 0x6a43e9902d0e5e 0x1acc00186d71422) (w 0x15142d290990d26 0x321c3358026955f 0x18a42f2466b8fa6 0x2f322f2c5450c2a))) (q (q (w 0x17940d48aaf0bee 0x20548378a2f2132 0x14dc23085a50a8a 0x1c043598697164a) (w 0x1c06380851d146e 0x6a250cc4171431 0xec43414aaf833a 0x36b25e6c6650b9a)) (q (w 0x17dc852902d1bf6 0x12462d285450922 0x6400983f91621 0x28e2556caad003a) (w 0xc36b8aad1ce2 0x1c046918693164a 0x1b3417187869827 0x1df451c42e38f7a)))))))) (q (q (q (q (q (q (q (w 0x1d3450c87d305c6 0x14dc00186d71826 0x1c0412f8693164a 0x2ab420b80d68f0f) (w 0x1e1c1a9880d1cde 0x97c3498b250a6e 0x386a12fc7011a46 0x3d643c3c8771052)) (q (w 0x28e43808b2504be 0x2c94380825f0f0e 0x1c0643b809284bf 0x2a7c3748fbd1409) (w 0x18cc3058bcc8f7b 0x426455789290c2a 0x2614550881520de 0xc38087bd115e))) (q (q (w 0x11842d285450a3a 0x97c34b8b250a6e 0x37a2380cc090bb2 0x107c24347bd9b82) (w 0x2e8c1468a12915f 0x2c945de898e851b 0x97c4c24a198a3a 0xaf45d18670979b)) (q (w 0x2e2c72b87830622 0x272a338c5370e9e 0x1b5c3388639160a 0xa2c41049cb8dd2) (w 0x2d40b384870646 0x740098e1707ee 0x192432682ab0956 0x1ba43388537051a)))) (q (q (q (w 0x25c45cb89cb0dae 0x15fc4c886711a9a 0x1c0412f8b250dae 0xc5e686e912ea) (w 0x2aba0b3cb25110a 0x41bc84c85e50f7a 0x59c42988150922 0x11842d285450006)) (q (w 0x1a5c59285370f32 0x427a0b3cb4f1432 0x59c0018b25177a 0x124434d8dac84bf) (w 0x169400185f7205a 0x14dc1d989cc851b 0x14dc25a42ab960a 0x261c35981a90c2a))) (q (q (w 0x59c4c18dfd051a 0xaac4c890990f32 0x14744c78b2504be 0x2d3c4b485450b4a) (w 0x12ae00186d708c2 0x12aa25acdf32021 0xaac4c884b50c16 0x14745a7898f1306)) (q (w 0x2c9400186d70a8a 0xaae2d2825f02ce 0x1a0a255c4b51251 0x1854319907d040e) (w 0x205484c906f155e 0x11842a28003051a 0x59c59285370f32 0x17342d2825f0d66))))) (q (q (q (q (w 0x1bd4502420790a6 0x387434044b5952a 0x21dc3dc8efd0866 0x12d41038f490efa) (w 0x157415588fd0b9a 0x1b5c2d285450a3a 0x59c59285370006 0x1bcc547416784be)) (q (w 0x14942988b1d155a 0x1b5c3be87871716 0x81e150887710a6 0x9bc3b2834d10d1) (w 0xdc414863f0522 0x14c4215800d0026 0x17e411e87c30a4a 0x38f436d83110e9e))) (q (q (w 0x21dc36b829f040e 0x14c418c8710840f 0x38f436d85dd047b 0x1c2c1b1906c84bf) (w 0x8f458e426f8efa 0x38f436d825f0dce 0x3534324863f04de 0x21dc691857f0c72)) (q (w 0x15740018167040e 0x59c37e8002847b 0x97c22d8c2684bf 0xc0b3857f0c92) (w 0x40f45c7425f847a 0x24cc73a886b20da 0x1bf443b8d230efa 0x1574103823d04be)))) (q (q (q (w 0x2ac2103c1670006 0x271211eca630df2 0xb2212fc9bb0df2 0x81c408894106aa) (w 0x1f42103c00302ce 0xb22137d0eb122a 0x250436b857f0d9e 0x204478b8a7b0d26)) (q (w 0x8fc59e42918006 0xaae34987ff0d7a 0xc74164815f0e51 0x18a412f897704de) (w 0xa44130836b0c66 0x1acc40a906f2132 0x3c5c11e82670d2e 0x204428e894114f6))) (q (q (w 0xc36b85a50a8a 0x10cc3b38284847b 0x97e7869001101a 0x125c486896d1681) (w 0x18a412f8a2f1446 0x15141b5906f2132 0x1f343e480030dae 0x3ef42d289770642)) (q (w 0x99e13080470a3a 0x3fb41b586291201 0x205483787d11242 0x287c5118a37145e) (w 0x1474776826706aa 0xc36b85a50a8a 0x81c13086970d66 0x97c504426782ce)))))) (q (q (q (q (q (w 0x3fb431489011242 0x282c40a906f06d6 0x285c50e8a1b141e 0x157413082ab04ce) (w 0x1b5c2d285450a3a 0x1acc0b382070006 0x281212fc697001a 0x2432130ca630dfe)) (q (w 0x11ba133c9f513fe 0x2ea142ca3b0dfe 0x18cc51189bb077e 0x19ac1338a110dfe) (w 0x17dc137831d0642 0x2d042b583ff07de 0x11c00686b30dae 0x205483786930d2e))) (q (q (w 0x169428e82612132 0xc142832b0a8a 0xcbc67f849684cf 0x241c3c787d10c52) (w 0x99c4bb896d127a 0x20548379099050a 0x8f43cc85a50a8a 0x1a5c02386b3040e)) (q (w 0x14740b3825f04c2 0xc12f8bc30006 0x41b212fc20702ce 0x59c0018c2706aa) (w 0x1b4a12fc25f04cf 0x240c7e7888f01fe 0x404478d87448523 0x44c4b6867b1262)))) (q (q (q (w 0x2432155c8150232 0x17dc369826f01fe 0x15145a0856b08ca 0xc379906f0b4a) (w 0x125c314878e8623 0x1bfc57c4319927a 0x15fc36789750006 0x97c0b380030dae)) (q (w 0x1bfc59182670d26 0x1b3c51c434d8006 0xab448f4363940e 0x288c3a2814f1b4a) (w 0xec44dd832f206e 0x2d04495899f0236 0x229c30586150c66 0x2abc64c826f118e))) (q (q (w 0x426483783191252 0x2994248897b102a 0x19941a68a5d13aa 0xc36b85a50a8a) (w 0x59c103823d0f32 0x99c34986970d66 0x1e00080070012 0x264ff86cf145d)) (q (w 0x20545a083ef0621 0x46e2a285a52132 0x1a4c12f86d706c5 0x15fc0b3820704ce) (w 0xd720a7c0030dfe 0x46c15582850d9e 0x1e6436b857f0012 0x25dc34986970d66))))) (q (q (q (q (w 0x151484c80030dfe 0x53c2d2881520de 0x8f4133800704be 0x246a004c167040e) (w 0x267c4dd802105e2 0x182c30a86330522 0x41bc25581a904de 0x12444bd88152132)) (q (w 0x25dc0048a5d14ca 0x16942a28003000e 0x59c103823d0f32 0x99c34b825f0d66) (w 0x9843678a36800f 0x97c1338693000e 0xc36b851d0afe 0xd6c4c2400782ce))) (q (q (w 0x1b9c0b38e3d0dfa 0x38f2004c0070006 0x59c001800706aa 0x1e0b380091446) (w 0x12941c9860f2021 0x231c4898497102a 0x46e2ff883e8013 0xfe41fd80451285)) (q (w 0x53e2839064808b 0xa8c153879309b9 0x540ae8748840f 0x20545f8425f901e) (w 0x1e6c26b872084c3 0x37a43378bd305be 0x1c1457e42679586 0x3162142c80b0d26)))) (q (q (q (w 0x1fdc43f874b193a 0xaae05289588523 0xc4640386451d35 0xb8a18cc1231d85) (w 0x1b2c123823f212a 0x9c72286931016 0x3e4a11fc7ff0e06 0x13546f4424789b2)) (q (w 0x3ee435642e389ae 0xd6e0b28ef0869b 0xb7e16c82df0d89 0xd7632981fb1fed) (w 0xeea1b1c08513bd 0x154c729436b9d76 0xec620b89488727 0x1aa1fcc233074d))) (q (q (w 0x1524486406b8cb6 0x11962b7856b0a8e 0x16fc0a5855918f1 0x12464de867288df) (w 0x12ae39f901d206d 0x19e225ac61f17b5 0x1ea226ac51503e6 0x1b3226bc66f1296)) (q (w 0x1c143498f791962 0x16964638ca689b3 0x17363b682530d81 0x15d22eec4351ae9) (w 0xc5c0cb45e58846 0x17e63ea8864832f 0x165c22980872031 0x22141068f508c1f))))))) (q (q (q (q (q (q (w 0x19c63fb8e408cd7 0x2dda341c87b0125 0x21ba34dc0b5171e 0x19da35ec59f0d92) (w 0x170430746cd89fa 0x1b3e3ed884e8c1f 0x1b12269c4d3092d 0x20ea362c2d105ae)) (q (w 0x12ce301866f0966 0x31d2369c87f1289 0x3c236dc31b0a76 0x3c7237ec52f014a) (w 0xb414147018c4e 0x1ce4500470b804a 0x1ca630c84a48e23 0x2d82261c4c30ae9))) (q (q (w 0x16ec1b547398946 0x13ce279904486d7 0x131c29f84e9018d 0x2e403c80f301d6) (w 0x131e3248c32818f 0x1d264bf8357144d 0x2e823b2c63f1249 0x23fc00c47bd896e)) (q (w 0xac2d247ff923a 0x229e2da8c368b4b 0x23fe402882910d1 0x207a489c60114dd) (w 0x2cb240fc18116be 0x241248ac1bd029a 0x60c05a8a8f00d6 0x2c4c0f58185030e)))) (q (q (q (w 0x28c48a81fd13ba 0x2774072406b814a 0x19043258a8e9237 0x195c3288a8e923f) (w 0x19442a80f29253 0x602032c90500b2 0x21560fe81af1c66 0x1ac0c180791209)) (q (w 0x24a448f81fd03c6 0x2744c18915014a 0x17a408f810c80d7 0x78454780b5120a) (w 0x277406080bf0172 0x260c48a80a50146 0x394035410d813a 0x1ae05189dd021a))) (q (q (w 0x60c14b8065151d 0x7a45ee81eb030e 0x1ac04e80a503fa 0x1964ee80a301ca) (w 0x241441683270705 0x2e454780b50302 0x39403280c1017e 0x27405280a313ba)) (q (w 0x2c7c4888d9c80cb 0x1ae561885909be 0x7f40d9811f1305 0x602060c18300ca) (w 0x1e44c1410d8786 0x19740b083b901d6 0x2e403289dd0cca 0x5860fe849d0932))))) (q (q (q (q (w 0x133c09c8fe70ebd 0x58453e853310e6 0x1940fe82ab085e 0xcac2ae80c1120a) (w 0x15aa0b0c7991062 0x118429f41e18bfe 0x44c439902909d2 0x168c0f089830232)) (q (w 0x29f45398f391712 0x1e640b0891f1252 0x2414023806503fa 0x78a0b0ca970182) (w 0x65c18b81851236 0x277448a807901d6 0x241405c806503fa 0x3c20cbc9830182))) (q (q (w 0x65c54843178636 0x2d7c5f5416182c2 0x2e403289dd00f2 0x24a415587990cae) (w 0x65e4c1864703fa 0x58454a851d14e6 0x260a193c0c1120a 0x1d4426745e990e6)) (q (w 0xc9c548865d8a6a 0x29cc49482ab085e 0x7f40b08a950a3a 0x1574060890500ca) (w 0x1940fe85e882c3 0x19740cb8a90864f 0xaac2ae842f00ca 0x30448281fd1252)))) (q (q (q (w 0x65e0b0854514e6 0x1854217c50f1185 0x14d418b45e98b5a 0x2e403285e91522) (w 0xaac52c864714fa 0x5842a28a731252 0x2a54060890503fa 0xf7c5f54161832e)) (q (w 0x43c4c181bb00f2 0x17fc19385350ad6 0x14742d182ab152a 0x29f453980190a8a) (w 0x193432c865b0ca6 0x2e403281fd02c2 0x2112032c0c1120a 0x292460840c1961e))) (q (q (w 0x65e090884482c3 0xaae2a88b2f1b2a 0x6a218bc155161d 0x1ce20d4c61f2132) (w 0x48c42243278c9e 0x3bfa2f4c12f07bf 0x1de42b7465d87fe 0xf0c3a78f568ebf)) (q (w 0x2dca1e1c3d901ca 0x1f8c65f43d98c82 0x56c09181831a4a 0x1f8e73488448c83) (w 0x19062db8b0b0c82 0x20a4327818b1605 0x20b61c48d0e8317 0x37e2439c2190d09)))))) (q (q (q (q (q (w 0x3f5c2ba48c38972 0x1e5442249059072 0x1e562e08ed708a2 0xd8c0ba807d1089) (w 0x201c3278ee4922b 0x247e22784829237 0x292a494c5b713cd 0x13dc0f149318cae)) (q (w 0xc8480b41e383ce 0x1a402d848489ef 0x5940ae884480d3 0x18e632286389267) (w 0x24f638484510e55 0x40da4a0c39112d1 0x22147c449458722 0x281c4f48a969293))) (q (q (w 0x27a454a494ba106 0x265c4f489a692b3 0x27b454b49bd928a 0xc46f48c151542) (w 0x18543df84cf0ece 0x284c84184191cce 0xc629b85bb127a 0x26a44d383331e0d)) (q (w 0x26444a29037137a 0x284c84180310e5e 0x263c29b85bb127a 0xd54733863d0026) (w 0x16ec4a4910706ae 0x22141a9800b0a6e 0xc41f3868a8063 0x221429b85bb0496)))) (q (q (q (w 0xc432286808063 0xc629b88850b76 0x25fa125c31513a5 0x3baa20cc97d02ce) (w 0x15d422f80330e12 0x170c00685371ffa 0x11348624681883a 0x221470b8f84889b)) (q (w 0x1074340844d001a 0xe4489a444d8b86 0x170c2268ffc8d03 0xd5c20c444d8a6e) (w 0x2d5c018844d127b 0x59c4ec4031a256 0x39ec804416793ae 0x24e44283c10126))) (q (q (w 0x1ee439f870f1305 0x18342fd8767163e 0xeb41d5883f1bd2 0x25dc81b8ac30e5e) (w 0x18cc3408815130e 0x87405b898f12d2 0x14dc442800b0cca 0x433c7a884d11f16)) (q (w 0x24f40499009110a 0x9a47168c52889b 0x541a990bc8d03 0x122c368808b0fae) (w 0x25144b4408b901a 0x4cc883898f1322 0x1c9c150808b08aa 0x1a042a98f8b0e5e))))) (q (q (q (q (w 0xe4c1aa800b03a6 0x170c4428b990a7a 0xf9c72b408b8a6e 0x170c34580930116) (w 0x1c9a045c8850a6e 0x22c3cb89f1053e 0x14dc442800b03a6 0x22e1c984a30126)) (q (w 0x1cf46d980970981 0x37a45e9860d0f7a 0x2b0c34783ab0956 0x260c4a68985102a) (w 0x25ac4c7899112d2 0x22c36b870912ee 0x3e14335853d0c2a 0x11342ec8b990726))) (q (q (w 0x170c442800b0126 0x44ac056893d1f16 0x5c160408b8062 0x26d41dd40938036) (w 0x203c2dd815d1842 0x24742ce8018812f 0x4ce40785bb02ca 0x16ec04b8045128d)) (q (w 0xc404580930266 0x1cbc4de894a8117 0xf6c7788e2d0f7e 0x441c8418c2107ce) (w 0x126c3ed810f0206 0x19142ba88b71ca6 0x30c420a8da9160e 0x22142a88f8b2202)))) (q (q (q (w 0x1acc04985bb0a6e 0x1a2c1f387be8267 0x98c03487970992 0x126429b88851de2) (w 0x36a43f781650ef6 0x1d543c640698b76 0xedc46e83bd073a 0x5943bd806903a7)) (q (w 0x1a624c8537110a 0x28120e9c49903a5 0x4cc359908312b2 0x1fc44018575021e) (w 0x1cb434a84790e5e 0xa9c5098c050f7e 0x2c1368e551c5a 0x441c7788c21093a))) (q (q (w 0x16ec63c81d306a6 0x57444285370ab2 0x1acc034849b064a 0x4ce1aa880f0126) (w 0x74e1ab87091309 0x2514345821919f1 0x27c424d872f1842 0x2c0348a9f1542)) (q (w 0x441c2dd84990a6e 0x22140e9824b0c72 0x3bc2034c09306a6 0x30843f783f700b6) (w 0x114457f89c31b72 0x74c12588dd00d2 0x24c2dd8537110a 0x5940ae849a80d3))))))))) (q (q (q (q (q (q (q (q (w 0x1a6049813300d2 0x438a049c5c31629 0x30c4049821d06a6 0x4ce44285c31f16) (w 0x10620a9c1530831 0x4cc0a9849b0292 0x2f22099c13302ce 0x2084583826d05de)) (q (w 0xc942aa8355027a 0xd4c09a89eb0036 0x19ac10e86630782 0x3e2c8808c310126) (w 0x1a4099893d0b86 0xc40458499093a 0x25ec895888516ae 0x151c6ce403186ae))) (q (q (w 0x8d42b5856f0f7a 0x2eb441f88910572 0xe443a9408b902a 0x99c0e088d88267) (w 0x2b0c88e86730966 0x404415c88150c4e 0x2c7a0a4c5ff0b5e 0x1ff46b34153a0ae)) (q (w 0x40dc15b833a82cf 0x60462a41d3871e 0x98e0ff830d073a 0x99e1d583ad163d) (w 0xa862ff86071341 0x2372160c5af12f9 0x944895887f1eb6 0x34ea177c3bd1a2e)))) (q (q (q (w 0xd4e4b88983046a 0x44ac43f884d0e5e 0x2efc25f8355226a 0x25fa1edc9852256) (w 0x203c49443e7800a 0xf6e1ab83da889b 0x1c243d78e770f65 0x17ac0ec866088ab)) (q (w 0x1144368834b0b3e 0x39bc22a83ed0f66 0x21346a787d90ff2 0x2034384887f17da) (w 0x21fc763812d06ae 0x39bc125840a825b 0x1f944128c01176a 0xf6c384880d025a))) (q (q (w 0x2efc43f82ef0062 0x14ec065412da256 0x1f041a881db00be 0x99444f87ed05ee) (w 0x1c244068da50f02 0x32e1a9898480bf 0x1cbc06541d986ae 0x1b4c1ab805f109a)) (q (w 0x12fc09682a7061a 0x21fc89a8bbf06aa 0x25fa02fc2ef2256 0x4dc1ab84510a2e) (w 0xcac384878104ca 0x4b612881d90197 0xd046ac825504f9 0xcec25c831f022e))))) (q (q (q (q (w 0x261411a8a0d193e 0x420c4b8898312d2 0x2efc065812d06ae 0xb3c1d283851062) (w 0x44d4895805f04a2 0x1c3c3fb85288197 0xd548958bbf0196 0x12e45d340cb9a2e)) (q (w 0x40ea096cf070e0e 0x23841d741378c06 0x30b434d41d9918a 0x92e3298ff683b7) (w 0x2112153c63f11fd 0x2412177cbe91136 0x8d465489e9021e 0xd2e11a8bfa861b))) (q (q (w 0x15b2060c9330181 0x28021a9c3750f96 0x29c0ee43758e6a 0xf6410080131f4a) (w 0x7e00f837e814f 0x22c20eec40506a5 0x168c0f0405380a6 0x80628e91110a8a)) (q (w 0x2c9a1a9c6171081 0x179400943db8e62 0x54e5fa81528817 0xf6c44b856111a9) (w 0x39e21edc6ef0e62 0x22a453544558f12 0x12740a58a6a893b 0x12ae0a88d0c893b)))) (q (q (q (w 0x7a2260cc5b18ed 0xdba0f4c0bf07aa 0xdbe295851f0892 0x258a1eac013221d) (w 0x185c82444499f42 0xf5600c83d48a2f 0x111a294c8c721dd 0x246441e453d8c7e)) (q (w 0x159c42145a3871e 0x1cc44ce8d73066e 0x17960f986748bb3 0x1ce2331c547163d) (w 0x43d42b9466b900e 0x1cc439b81428d03 0x140430e866e8da3 0x1efc4098ba88da7))) (q (q (w 0x4a458a46ef90ca 0x85418d8ed88e0f 0x1cb62db8b368e4f 0xf1c32c815b1115) (w 0xe7469a473583fe 0x29464582ee8e73 0x196e32d8c3c8ea7 0x31123bdc7d51e8d)) (q (w 0x12aa0a4c5ff0292 0x236458f478d8896 0xae41d681c105c6 0x20fc339866f0966) (w 0x17fc40a90111586 0x1e5e31385af19ea 0x1ea23d7c44b1db9 0x40423d9c7711a2a)))))) (q (q (q (q (q (w 0x17fc5e7811b1b3e 0x1ee63118619102a 0x199c46589350f1d 0x106c1f8478f89fa) (w 0x4c488343f18b92 0x1e1417288668263 0x1fc630e86cc85cb 0x128e251864f1481)) (q (w 0x3272401c7cf0b45 0x1ff451848418faa 0x1dc468887a89117 0xb2e43f82ca912f) (w 0x1c4215bc2b71ba1 0x227e58f80090a1e 0x22c63de850908e5 0x1dfc13780ff0b11))) (q (q (w 0x11a4235888f05be 0x225c32f90690de2 0xa643b88d111222 0x16ac6cc88150dfe) (w 0x3fe4bb807300e2 0x13ec30a83731501 0x25840ce82c70436 0x1bfc4c38a6919ee)) (q (w 0x13da14cc0750f32 0xe5446789f3120e 0x142430687691402 0x227c44787bd20d2) (w 0x40dc80882990cbe 0x1bfc42980ff094a 0x1c42d58d99102a 0xeba07fc97700e6)))) (q (q (q (w 0x232414e83eb11ca 0x2b0c5ed84690e22 0x12542a586291fc6 0x3fe03985ab01fe) (w 0x4d214cc1551b05 0xcac09c41358656 0xa7619e91068273 0xd9219ec801220d)) (q (w 0xcac12443658656 0xdce57191068493 0x39fa1cacaf1220d 0x374c88344698656) (w 0x4ee195813a892b 0x41aa27bc32b0e49 0x3a3488345098656 0xca619583288b13))) (q (q (w 0x438a12ec32b04b9 0x22dc883460d8656 0x49609291068c53 0x73206bc32b01ad) (w 0x8fc88341cd8656 0xcae19583f0847f 0xfc62068b4d1ee5 0x1c9637d83030505)) (q (w 0x1bb40258d5f1aa9 0x1dbc42d87c51592 0x54a3bfc85d0ee2 0x1cc47f5902d1246) (w 0x182c0994801902a 0x18d431682668267 0x1bb46fe880084cf 0x46463f833a8c17))))) (q (q (q (q (w 0x93c1a286aa90bb 0x1cbc3d484710fae 0xe8c14083ff045a 0x30fc3928c810a26) (w 0x1e64408830300ea 0xd1613886f908c2 0x144e1408fff08e1 0xcea34cc1270d31)) (q (w 0x344482d4725845e 0x3fac3d2905506d2 0x41a46f481df206e 0xeb400447d7902a) (w 0x18b431a85bd0756 0x147e28f89548013 0x397c28f8b170cd5 0x1a022dec6450d12))) (q (q (w 0x16d42a8866b8ffa 0x1a264038daa8d03 0x1e562288ed10f29 0x21ba44fc659205d) (w 0x1e2438680ab069e 0x1fac3f385971ce2 0x2ae228880b0b2a 0x42021a7c12b17c1)) (q (w 0x1cc41a88a8b049e 0x30a456189450752 0x203c230803100d2 0x280c36f834a80d3) (w 0x1a45498a9d06aa 0x18a42e38aa50722 0x154458387db082a 0x3f7c30a8103001e)))) (q (q (q (w 0x203c2dd8c1f08a2 0x484754898f0126 0x1f5461189910126 0x24c0908551160e) (w 0x24c396812112d2 0x39a47fd8968801f 0x16ec2a88da9108a 0x1f54611899080d3)) (q (w 0x36a44228ffb0082 0x1022e3c5bb0aa2 0x307428f46df8faa 0x263a386c5bb1ffa) (w 0x15446d489391ff6 0x2b4a45bc00b0b76 0x2704545905d0012 0x25143988737148a))) (q (q (w 0x2114386849508a2 0x157423086650062 0x36a440789ef154a 0x15fc5fc85bb0aa2) (w 0x1a645b85c700d2 0x1a45278ffb1319 0xd642dd85511b52 0x6c007809680d3)) (q (w 0x164422400f80d2 0x3784723401b890a 0x348c24d406988a6 0x25d204bcffb0242) (w 0x1a404b800f801e 0x10542a88b070fa6 0x1a604985bb0a56 0x16ec2ce8c690031))))))) (q (q (q (q (q (q (w 0x1ffc422409388a6 0x3fec03485510b76 0x55404940978242 0x25c3e9857307ee) (w 0x16ec7fd81211a46 0x3e00780690aa2 0x1ffc2ba841d1089 0x154400785770fa6)) (q (w 0x17ba049c5bb00d2 0x7431e8ee50212 0x1f4c3ea810b0126 0x16ec034800f0aee) (w 0xe4435c400f8aa2 0x20a43278864803b 0x17cc6ce4069900e 0x20fc41e904d0c06))) (q (q (w 0xacc81b4093902a 0x25e117838f04fa 0x358a084c51d2221 0x1bdc4b9410b8f22) (w 0xfde11790fa8567 0x25ca20ec6451249 0x383224ac4051af2 0x14ae1c0859f02a2)) (q (w 0x105c3a6870f0d4d 0x17040aa81748b3b 0x47c24d45c780fa 0x12f43a2449b824e) (w 0x1ca644b87288e1b 0x412c82b82350e19 0x1284027470d852a 0x2b3c2e48485089e)))) (q (q (q (w 0x113e20d8ec51a46 0xcdc51b87c91079 0x266c1c88a368943 0x43c1ab84a10fff) (w 0x7340b9872f0eae 0x113c1ea90d7009e 0x1fac20d87fd0112 0x3a3a044cec50aa6)) (q (w 0x139c00941cd96ae 0x290c3e685cc889f 0x2a041c880e3066e 0x27e453f8a85134a) (w 0x1f342e68a3e8943 0xcec19b822f0466 0x22de17e88e290cb 0x231e41c88e90949))) (q (q (w 0x253c256852307a9 0x1eac28b8303163e 0x16a455f88b7118e 0xe441c4838f1346) (w 0x231e27d854310ca 0xe4446ac60717bd 0x265c46389ac91b3 0x128405888d91352)) (q (w 0x53458040b189f6 0x185455a8965138e 0x41040f681f503e2 0x7d62d486790cde) (w 0x7d4250c5f50e85 0x2afc43288b7070e 0x26bc54385a901c6 0x29e45588a05153e))))) (q (q (q (q (w 0x1c1402380b11552 0xfec08786d70e1e 0x3fec027832b02e6 0x15442a189770836) (w 0x348c044836f09f6 0x13e0e68ec50aa6 0x122426284e707a9 0x106c3fe871515ee)) (q (w 0x2b3c2a987eb0b92 0x2c60448ec51a46 0x12242348b75089d 0x143a441cd8fd6) (w 0x13c0e687131d1e 0x2b3c2a885c90836 0x3b142a98d230112 0x336a027d0d70162))) (q (q (w 0x13c34840898a46 0x4d2058c981009f 0x15d43f5855516ba 0x13c20d87fd0ae6) (w 0x3ac400c41358e1e 0x11a41fd859d00fe 0x41d418c87eb0aa6 0x106c3fe8d230ae6)) (q (w 0x90a09ac1350e1e 0xf5423483fb0a42 0x1c3c20d8d230aaa 0x64290891e839b) (w 0x348c1fd862883eb 0x49620d8135024a 0x1760fa852d00b9 0x7d62c487eb06e5)))) (q (q (q (w 0x7d420d805d0249 0x18a202ec70f026a 0x1742a9841b026a 0x37c820899080bb) (w 0xe5c4a681f312d6 0x3d02092c97f1312 0x26241cb85530262 0x49433c4135809e)) (q (w 0x4962db85a1009e 0x41340e9879f0125 0x43c06f8991102a 0x154c0f98f4112d6) (w 0xe5c4a686030be6 0x263c4c38989130a 0x1a5c3348977026a 0x14840928799009e))) (q (q (w 0x17427d853b0a5a 0x264406f896a8127 0x25a433b861f0c42 0x25fc4c789890c0e) (w 0x148429d81250126 0x16842db84fb0a5a 0x13c1f3804f00ba 0x268a049c05d0b6e)) (q (w 0x19dc124861f0262 0x19e43038f41007e 0x922092c5b70b42 0x4947a08135007e) (w 0x1eb488886cb0fc2 0x9c35a90cf0e96 0x24c3498f791622 0x13ec387841b0ffa)))))) (q (q (q (q (q (w 0x11ec290852d0a76 0xf52049cf2300ba 0x2602092c5550aa6 0x1742e1804f0126) (w 0x16c02c83508127 0x19c1f04059890e 0x1742e180b080cf 0x4c63ef8da68163)) (q (w 0x25d209ac5530399 0x2f9400c41cd809e 0x25a40ac80df128e 0x2c4027898f11b2) (w 0x66779810f039a 0x194c2f7819110e1 0x40c21e41919052 0x16745d180d707ea))) (q (q (w 0x24c20d87fd0032 0x4c200cc1cd07a6 0x4c06bce170f06 0x3de45d1882f090e) (w 0x64006803f0066 0x1c3c20d8d230322 0x1742b880930b6e 0x1f0a009c1cd07a6)) (q (w 0x1d3c35582bd10f2 0x66049870f0836 0x19c02c40138026 0xbdc031848680b3) (w 0x1e14184825b00fe 0xc8c41780b50492 0x1c3c20d80590fda 0x640fc88090126)))) (q (q (q (w 0xd42031c1cd1a46 0xa3c1438487020e 0x24c387841b0492 0x348c00c81f91012) (w 0x4c03184a7039a 0x1fe027805d0b6e 0x37b206bc0d708bd 0xa2c136810390f2)) (q (w 0x1fb41a880d7090e 0x129c03f882f0fca 0x1c3c027841b00c6 0x2024049805d0b6e) (w 0x348c00c81f90026 0x35c2434013839a 0x3401f8033105e 0x16dc387841b0026))) (q (q (w 0x640fc809300ba 0x76a009c1cd1a46 0x348c00c80130d26 0x15c40e6870f0ffa) (w 0x3c8c124401380ba 0x20bc353803f0e9e 0x66387841b0ffa 0x216c1fe83a900b1)) (q (w 0x43c46c89690246 0x16640a87ed0fbe 0x25fc002861f131e 0x13c20d803f219e) (w 0x73405880930e1e 0x6402e85b70026 0x24c3878058807f 0x43cc4c78019039a))))) (q (q (q (q (w 0x25fc30f841b007e 0x2644058805d0b6e 0x25a2009c04f0026 0x263c009812f11b2) (w 0x43cc08780b1009e 0x233a009c41b007e 0xe3c24b813705c2 0x40dc37485f30c06)) (q (w 0x29d44fb90572022 0x25dc5b88a7714f2 0x385c27884dd219e 0x3401a84870866) (w 0x1d2c3a784d11cde 0x49409a82410e5e 0x16743f087e70a86 0x3ee47a0882f0d4e))) (q (q (w 0x106c3fe8d230026 0x1742db85a10e1e 0x44d40e680b10126 0x7e44334013839a) (w 0x17400985ca8033 0x222009c55d08c2 0x187c82e403f80f6 0x20fc3cd8c2e80b3)) (q (w 0x302c2c2405d9086 0x18e30e876b0882 0xe9a03fc8771cf5 0x2f5c65a4089809a) (w 0x24bc6ce88931b86 0x20e43a28aef1256 0x2c63138cf48127 0x2fa206bc3ff17fd)))) (q (q (q (w 0x24a083c3a5042a 0x404425983690572 0x2054561811b0bfe 0x143c80140938b62) (w 0x4d62df8a6c8263 0x646200850708d9 0x8c44a84a91f31 0x53c2398549033e)) (q (w 0x367420085071f2e 0x404421f82b908ca 0x188c2ff811b0f72 0x20542d886e70c32) (w 0x7364078b92829f 0x76e3168635092d 0x23143e288f90d7d 0x41fa0facd9310b2))) (q (q (w 0xeea0fccd1105a2 0x167a120c47d099e 0x90e407855902ba 0x409a12dc7c91e3d) (w 0x11142a4804d0232 0x2bb40c8856f1956 0x13628785ad0802 0x22b20c8c63708c9)) (q (w 0x4641f842878ed2 0xa3e15c82b48517 0x1a8468c87c509b5 0x1e3c22242b58d46) (w 0x64c34e88f90f8a 0x17f42d68d191196 0x1d1c31b892c8327 0x1f14236869d0872)))))))) (q (q (q (q (q (q (q (w 0x16b40c984db09fa 0x1bfc7e141938bfa 0x191403b8cce857b 0x16c44be42e19102) (w 0xc2423a8a548613 0xdbe23a898c8657 0x31a1b9c757088d 0x5b42cf40c78406)) (q (w 0x2e40cc43d58b2a 0xd120ccc1b701d6 0x9c4408836d0fa6 0x242c478814286db) (w 0x18bc27143e19206 0x21221f3c2e30ee6 0x9441d483dd16f2 0x2c4c08627077a))) (q (q (w 0xefc4b583c11322 0x25bc46e87590fee 0xfd60198bfe87e3 0x2c465a877f2269) (w 0x189c4c389771316 0xfee00589811306 0x1f1489a8b8115f5 0x1e6402f840510b6)) (q (w 0x189c4b782c107f6 0x25f44c8800b1302 0x212202fc0ef1306 0x216c40987c51212) (w 0x2bec4c6823511fa 0x189c1ac913506aa 0x260c4c8800b1302 0xfc41ee805f0ff2)))) (q (q (q (w 0xef41e083a904a2 0x2e1df896b12de 0x189c4bf8c4d1301 0xd2456186150c66) (w 0xf044c883a9068e 0x2c4c783bf12d6 0xd263138ac280bf 0x1e5a1aac7971319)) (q (w 0x17c4be898712ee 0xefc4b5800b131e 0xef607783c11322 0x1d9c3b48d631309) (w 0x263c40a898b10b2 0xfc43cc803087e3 0x11841ac898d0832 0x11c41a38dca87e3))) (q (q (w 0x262403a86150aae 0x14944a68ac315f6 0x2c6436b84fb0a62 0x77c3b387bb0f7e) (w 0x25ec442839d0e9e 0x2c1f8832b131e 0x25bc46e83c11322 0x25fc40783a9076e)) (q (w 0x260402f897d000e 0x157c41f4347877a 0xc7c1c484450fa2 0x2c7c3cd892111f6) (w 0x21640a989011206 0x18b43d08ad31222 0x262c37c8ac30c6a 0x25dc003832b068e))))) (q (q (q (q (w 0xab41df896b130e 0x1a5c4c7897d102a 0xef44c083f112f6 0x2644005805f226a) (w 0xea44b788dd0782 0x125450640ef81de 0x44d457d8235068f 0xc420286f30612)) (q (w 0x20021dbc97d0f32 0x25dc89a90110c12 0xedc4c58b390e62 0x25f44c38359131a) (w 0x2d5c1aa43599306 0x25f407783591302 0x25ac005898f00be 0x25dc1e083bf1322))) (q (q (w 0x24cc626400b930e 0x2f141e58b4480bf 0x21945b48fc081df 0x1f3418f83210466) (w 0xd5637583370676 0x11cc23680230111 0x25346428d768047 0x17fc5d640899316)) (q (w 0xede6e68a2486b3 0xa861508913135d 0x28921ded0571199 0x404451c43f197aa) (w 0x1c51343fb946e 0x5ba1feca29144a 0x1bdc1a5416f88a2 0x113e3988ca8887b)))) (q (q (q (w 0x117e26484c50909 0x2992224cbbb0891 0x119652a89bb0292 0x11a652a8601133d) (w 0x2b0a23ace0910dd 0x13544ab447d8c3e 0x256a24aca291372 0x25444df89a503de)) (q (w 0x210c369838a83df 0x1bec001438b8c0e 0x12a63708002894f 0x89407a84ed019d) (w 0x20410d829f0626 0x138e2988fe489a3 0x288a276cc41108d 0x210a290ca2b009e))) (q (q (w 0x2112292c3910c0e 0x139c3e0452d9dae 0x2c443be845b0766 0x2a8a22dc70310f2) (w 0xd7e32a835f0fca 0x364a2a9c3c11451 0x1f3480e436986d2 0x15566d788db0672)) (q (w 0x2742b8c3e30375 0x172e18a82cc8b13 0x1de43c807707d9 0xa0a26fc4df0e41) (w 0x17be11a8b7d2146 0x1b8c287873119f5 0x18b639b8cfa8beb 0xdfa014c02902f9)))))) (q (q (q (q (q (w 0x3920beca27000a 0xee40f580eb0146 0x13844a180790172 0xbc410789d1074a) (w 0x2104427407982a2 0x6140b8819881d7 0x6e40db811f0936 0x174c05283a516be)) (q (w 0x32f410789d10cae 0x7c513407980f2 0x8340e2401f80f2 0x47e4078ee080f3) (w 0x12fa0ccc5c10f19 0x52c45441b99a46 0x636154818c838b 0xc9a106c2090db5))) (q (q (w 0x4bc20542f1900e 0x102e24c888a864f 0x1eba24dc5c31861 0x201c25144bf8b82) (w 0x174e10586a48947 0x2aa329c5350e4d 0x17242bc40ab8caa 0x20604086988af3)) (q (w 0x10722dec5bb0b79 0xf14081441d8b7e 0xf164118acc8207 0x97a2e4c5a70bb9) (w 0x1b942e6425f8ab2 0x173643b86388ab3 0x1272155c5c50555 0x169c3f8449d9a46)))) (q (q (q (w 0x17762e087948b4f 0x33b200cc8090031 0x1b9445b46398e3e 0x134600684d08d23) (w 0x42234cc6f31131 0xaa4103428d851a 0xaa638f8d9c840f 0xbba1f7c3ef0b49)) (q (w 0x43442a42ef83fa 0x10be2d6842e8b4b 0x273a0fcc2d703f1 0xf2456845ad8b5e) (w 0x1a7640286bc8793 0x2f1a350c209103d 0x7f43a946a583e2 0x90623c82408d57))) (q (q (w 0x113a1f3c44107cd 0x1fe4276444f8dda 0x13b639b857c88f3 0xd2a249c4931721) (w 0x9c4135430d861a 0x9b6138826c84d7 0x1c72124c2710491 0x9c438d457d84e2)) (q (w 0x1af613887168d6b 0x23a046c2710119 0x9c41b2408f84e2 0xd963cc83a284e3) (w 0xdb2035c71f00d5 0xfdc81b436d8f32 0x17cc65d43a3871e 0x1afe40389fc87ef))))) (q (q (q (q (w 0x1ab435382c50491 0x1dd48448858858b 0x2ec4303811c8d5b 0x144423840fd81fa) (w 0x20f43e48be28d97 0x257411686af0e5e 0xbac13546d38ffa 0x2ecc1998e5884d7)) (q (w 0xbae20285ff12e6 0x1f3436dc8390d3d 0x3e32371c3390676 0x1b96141827f16de) (w 0x19a63b386691bd1 0xb52376c7fd0d5d 0xd0619a83410f9e 0x16645258ce30bad))) (q (q (w 0x1bce40686b316ae 0x1b242cb8d030bad 0x1aac37987e710de 0x21140c080d1052e) (w 0x2d5c134826517ee 0x2e3406d887b101a 0x7ac39a83cd06ae 0x1aae1e981ff0c22)) (q (w 0x2242379c897163d 0x8d47b4855f0ac6 0x10146cb8a0c8abf 0x13cc29545638dee) (w 0x79c3ea87e50fce 0x19641258c6503d6 0x7ee0fd8151100e 0x2d6a125c0b904d9)))) (q (q (q (w 0xcc1a6452b96be 0x3c201ac7fd006a 0x92202bc0f500ae 0x1abc26782c30076) (w 0x28b46238a228077 0xcc047434d944e 0x1abe4418a34899f 0x10b43e886970445)) (q (w 0x2324265803d0a86 0xe141c481bb1eca 0xbc0368b42807b 0xcbc1968095027e) (w 0xe1401e81bb15b6 0x23cc1ff81290b8a 0x2ebc07f8afa805f 0xffc01790370f36))) (q (q (w 0x8740038a2f11e6 0x2fd42d58de9073e 0x28e440a8a230592 0x28cc4408a3710f6) (w 0x1292017d0d7110a 0x1ffc81b883f0bf6 0x23241f5802f1336 0xeb41d5876f17ea)) (q (w 0x435c3198ac31bd2 0x28cc4dc85ab102a 0x28bc51c897507fa 0x1abc5138a23146e) (w 0x22044428665143e 0x3ee4376402f90f6 0x2d40c48844807b 0x235a04ac26504d2))))))) (q (q (q (w 0x23220c4c00101fe 0x62457d42c997ea 0x22fc4bd86f907d6 0x41745ed8bf51192) (w 0x6743cc823d102a 0x42ac3198cf510a6 0x75c4c7418992d6 0x214c11e818903af)) (q (w 0x1cc46b41898f32 0x8f645f83eb0002 0x8f432f881b0591 0x28dc5ed8af90c66) (w 0x18cc67a819d02fa 0x1be46cc83571372 0x6244bb857f0b56 0xb260c4912710a6))) (q (q (w 0xe7c531800514a9 0x1625487691bd2 0x26e40c4c3570311 0x142d58a22873f) (w 0xb240c4839f0c66 0x626398830c800b 0x2fe400442c99306 0x1da4569905d20d2)) (q (w 0x1cac4224009902a 0x1a4c3c884eb0982 0x11444058d630e0a 0x36a41ef8574873f) (w 0x38121efc5510b6e 0x21120c5ce690316 0x6220a3c14d028e 0x14d8dea)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,60452120723882431667167285),(3,123703179010133),(4,21104030014091880691418525007138537503),(5,12819292312),(7,123709488275657),(9,132506520821961),(12,77380661420844620061180066),(13,534852968530387177593239650436),(14,563000534513254429),(15,9334872243850926301329),(17,8295763046021024401865400788361234),(19,9003096605238333579460),(20,3099219652964123844614),(23,9482639881464035328158),(24,1013410529593393224),(26,8560320691627042611333),(28,61662153550824910076723344),(29,4949492320208892321053154258362409),(30,8707894644216719245460),(31,7969925795479465107591),(32,1098997070630109317),(34,65289927088808932613865604),(37,2576145825548438615441329004773407),(38,1260133678131243885693762707725487688963866677),(39,125908377215129),(41,3136266277243238670357),(43,7674638256168252833927),(44,4686036006804967399511),(46,309519165813135870675143671868),(47,74357239941050192614580356),(49,34155991790804699611586639),(50,4624941558950696396677753244131381),(51,9076694405056833142919),(52,1153061708313092311),(53,172884214057994751550442673791004609822764),(59,77077913177849636404347040),(60,140202833739935),(63,1148550411231813822),(64,7231862353554964619397),(68,72541157635654984647057449),(69,1416267479901497142933625828174426104578514964),(70,7379346223155702169641),(71,7379382251952721133609),(72,139103322169497),(73,172884214037719771400784474543111587569730),(74,571983612852525207852974039172),(75,38388006927186405009727526),(76,572017632124198943),(77,9445881521099398504638),(83,348490686990527116181461139760819131809925),(85,9408879927867479810249),(86,14362796118),(87,12282200092),(88,69825498406943),(89,33248928387619565296934929),(90,102266259734690),(91,10805313566),(93,8523251546600273862791),(96,69823436044574058253271172),(99,4868332962466785702914012541493383),(101,9372085500763611988040),(102,4503229787093308596941964618891398),(105,31435318328790635742830599),(106,262470492369517729969126883367),(107,9002984003701568602181),(108,140204712960188),(109,633902377990552206066352316566),(110,1080933736537448515),(111,1148538315798208669),(112,563000536124137532),(113,238715522013962260),(114,105014904504479),(115,144297005627689582487645614026992335765508),(117,76473561164708684857049252),(119,1393940870750412913380668471647262194731843615),(125,8227711776020429946953),(126,309514329371897559621302272004),(127,21104030033901640812728881618362900489),(129,1148555360443703471),(131,1139527814250373253),(132,8322211925),(133,76775645023141755612676297),(134,860291443549528221),(141,563017030140862524),(142,3099179116718851145732),(143,7932924208294592167999),(146,117112150016204),(150,6571800324508520073554724399644681),(152,4464621033075992436809),(153,4612082381927397695508),(154,8302034750498168823961),(155,2576175538225075449395465035399212),(156,7822104116319625445429),(157,954848892909838389),(158,9408924972109419585698),(161,6571758233337705072125144948351046),(162,117108257234996),(163,87421443301508),(164,38388007003771790615396383),(166,534854476883409773871459901481),(167,11602063207604227009053763342465940166698447945774),(169,170161456479584663999728471862468642512942),(172,959367336615452819),(176,4685981958661636603974),(179,1031442526463623316),(183,9408879932815282159817),(185,959377234703130777),(188,633901471333153050184327233708),(190,139102583701625),(191,623995533130310267332200071364),(192,103915527094429),(196,534854476883373740126638612521),(197,631415616694129672019758039197),(198,986391135013683357),(200,65965089454052004002755669636493516806),(201,52250997266507125851404390285427150282404474658789062343144079381),(202,77380144848943670346965168),(203,959350843269759108),(204,968387732828315801),(206,17046528094),(208,418863904819781661),(211,9683608122196621010373865455463261509027451420738),(212,172884213733458865824771641027769863340104),(213,16980385944),(214,572024230469034015),(216,139104396026013),(220,1139543212245459132),(226,118207768879236),(229,3579082729849251946527),(230,4503229787094415509675524343267431),(231,2515288693821337065024921461604380),(232,77380587593330981645754388),(233,572025875709927444),(234,140204712902839),(235,684615321202122836),(236,3910993502291873857566),(237,123315119551120690450546719),(238,30528623955072463600427028),(239,69827377872958),(240,4612122915975459389460),(241,7637807818416556556438),(242,3579091737048036646929),(244,77077212143019243320066193),(247,1008893188419747873),(250,172881721430971722680908198335741566500908),(252,572014334193311791),(253,5172608729671200569255763060695193),(256,53332153114644),(259,631424986754742959876469121207),(262,1085478021786378375),(265,1148557008503029860),(272,1324114368627269638),(273,218259904036963),(274,779206857906569349),(275,1130522268155822230),(276,140754468921580),(277,5152341173534668555024111376777366),(280,12282216478),(283,454917443333464069),(285,9408924972660920082594),(286,65965048913993410984572846021766619167),(287,4888650045273899197649841059971124),(288,584378126515440842473337012364),(289,999917328065290387),(291,69827377619015),(292,774709854475821097),(293,69519654846967387146805289),(294,67102393575606632236327047),(296,139100905914530),(299,32038674249289998237229062),(300,11953940565911115702276),(301,563017579560869933),(302,1139494275454263349),(303,69521425950597087592112275),(304,572025879736918108),(305,8892127869733161902228),(307,314468810017930061362114166815),(309,860287595594170409),(310,1035923583015108649),(311,2474706541639984282934696663859250),(312,1116992773346992169),(314,633901773675072221308079308945),(322,1040457422434017446),(323,11601929382714764521203212286106612312276927528992),(324,126455716831369),(325,454911946580729861),(326,4464616519029595217992),(327,468429891147636781),(328,9335137994714465665188),(331,102266460979345),(332,8523364153085175996551),(333,1148550411634647206),(334,12684795956),(336,1135023664799686749),(338,9408852905719020175543),(339,9445881510652964200638),(340,277331515718263861816842534956),(341,9335065929424986906758),(343,4686017992406457950253),(345,30528771542542450570895396),(346,95044010352477251216717550818721476444067258637320228),(347,38387859393793699971702821),(349,68912756696696125531791401),(350,4464440855001540378631),(351,1153051809486839968),(352,954846692007223385),(354,604184865318429929678664278057),(355,1080922741421121609),(356,4624924244110460408628223779708969),(357,16980517037),(361,9408947495607328972962),(362,31435318328795581733175303),(365,9408947495606255190178),(367,468430990793498671),(368,9408979012007083999394),(369,69827377635407),(370,633902378359595188228338614447),(371,515045321926098099812703469702),(373,309516445619334249520724254773),(375,7859159739551926329478),(376,9445881515601102069975),(377,77078356160951921304838306),(378,609136323133382041685091147919),(383,1884262),(386,59544651532860622279213129),(388,954846692007157833),(390,534854476883351222128501760041),(391,4949502224636011730346007116497096),(392,9408852906269715611783),(395,8523368657784918974599),(396,1098997070629675155),(403,8043753310768690602117),(404,41543364945224170678500901443360702517),(405,954873082366861401),(408,1153061709118423223),(414,16443416628),(415,1080990364607651945),(416,141574247927624657442088342029520773390372),(417,34155954829757059686801476),(418,609135714796201053749636309009),(419,20771297054828577727799705892855029796),(420,572025878662856735),(421,65289853040595266313822249),(422,69521130735124712574877718),(423,1031443076219084933),(425,436899197540294678),(426,18777495630917637206067979594068467732),(428,4612172460519364141076),(429,7932955736241568268423),(430,77077101530108245583274134),(431,9408924972660920344783),(432,69823399142073764716929186),(433,65289410570969868984828037),(434,5030641765659958136233992359583761),(436,69826370838587),(437,557140121105158536195325837472),(438,567013112168108029847265419281),(439,1117002668951937109),(441,1139541013222342862),(442,4169419068206087512105),(444,1148550411634647175),(445,562979093835259945),(446,1010196854899879905402200621122),(447,139102583947446),(448,9076897086833086128283),(449,75564874335441879278280861),(453,2535581004225035443396719472394269),(457,1031448024424554697),(458,17114832948),(459,702645114417979425),(462,132503634845858),(463,628946084029577262529404018834),(465,38388006927186405009727496),(467,1842008532686258180),(472,70126147069782688925884552),(473,1148550411634221218),(474,12818825246),(475,1135023666544517213),(476,53500944979185885357678734),(477,8043748802220925706402),(478,122106119953543011462660140),(481,5192925804921125558695575288037535),(482,9408979014206577369250),(484,4989982850318530796942535959953552),(485,3579064710502470123551),(486,77077212197062438848536726),(487,37480722248663321169739820),(488,495453140528439334),(490,9076798001593970114713),(492,9224385467181551575197),(493,309519165702387848389648220213),(495,64987622022593007932645508),(496,83818033499225493396227565390698338531907300030431248),(498,4685981958111478079561),(499,4686036001306402545743),(503,262470492258846274375459053589),(504,954863187030450269),(505,4464607518428148318249),(506,73752444958323253210849413),(507,4612122917624927748127),(508,123615100264526885496700934),(509,1144052856031903836),(510,963886880704634976),(517,8892371100950639321293),(519,11953868503918762827780),(520,11953940561512800755716),(521,12027664488512367419398),(524,8301998720051278184569),(526,140202833797273),(532,37783470270965980770877486),(533,954875284611965060),(534,1026932878649892996),(535,4612194978517903646793),(536,1026937276964839556),(542,65289853027069074268921897),(545,262474421489161483201370275844),(546,6612323053149471331787553427234884),(547,14631420108),(548,1080973871396167761),(550,76472491149954224238117023),(551,4612231016111485452324),(554,9445881510652964102334),(557,77077913371533560258298018),(558,1035941177416278150),(559,8744729581171271843976),(561,76470978287233507569860753),(562,5152256986356302003794390393880642),(563,797212457570738214),(564,7822320292946741272648),(567,1148541614467260563),(570,5172633493308243056726681073467526),(571,1148538315932745878),(572,633901773896658352167819321554),(574,572025878663061566),(575,18777536198221792417160497933645725740),(584,76774685463614573895155744),(585,2576175538527417607280464620920876),(586,67706561224909977606127704),(587,15053020595190753755202),(589,9445746392767196111008),(590,8523395679932774555780),(591,9408979023553701060770),(592,2150175606465101724096830399414301),(593,9408875425917187055816),(594,309519165997544756919495245870),(595,544997683157966889),(596,544997684231725141),(597,7969961827575153287321),(599,1085494519158989007),(600,3837341650480611795014),(601,4612235510914550005837),(602,572025878663061551),(605,4685936915517530628169),(607,7933032307332046069895),(609,972894631527817364),(611,77380661380305078804144288),(614,1139543212379906212),(615,7379382258549992243241),(616,6383285102367000854661),(617,67792777977971357927183570232320557122),(618,4169401060405654315025),(619,347129557624168725222901476126875888255024),(620,4990062091780926416209698141634601),(621,314473646053344500893461585988),(622,77078245444448234050519202),(623,33854018585813373099032620),(624,846763051877277829),(625,9445818456958974927001),(626,4464598510126361813012),(630,6571810230749138753111928661917745),(633,126457260597391),(635,702645110458195989),(636,9408807865323961368719),(644,7379400237759766896661),(646,4612122915974922108945),(649,334877398268874248071790659054409720602632),(651,4612122917624928198736),(652,135120634614169604),(654,16979255381),(655,123709689569481),(656,959366786456518728),(658,563009333559205917),(660,2150183033198864486649485104529412),(661,515032023742086849088814416007),(662,8523364146484884848772),(668,7423673909982550660257605707481129),(670,1148541615004565708),(672,4464530950636675080262),(681,140202766491744),(682,20605184127606238906142329319758987284),(684,508963389318750249),(685,4464548966684451979286),(687,299612623073555769618189426729),(689,3245574294492023746230093177331753),(696,1157513075701743756),(698,118761551593620),(700,9002970490153102155909),(702,9150666052578913615913),(705,8449568162992536068132),(707,3394597273063037247508),(708,9482347116148684890245),(715,999917878962077846),(718,9003096601389707141321),(721,563017027187785773),(722,57127722438029772881797261),(723,436896997912944672),(726,4612231007314318565408),(734,9445881507353758081184),(739,7933005263191407755399),(740,3837359664329499680776),(741,8892393596405767504012),(742,77077913344504263832076450),(743,9408884439712303341743),(744,4464548961736313774100),(745,1013428677306998929),(748,37783101295547712356712501),(749,2150170653798176453410861072367660),(750,8523364150336397279385),(751,88521356574736),(752,3837350657680000753732),(753,628946386297930151885490462885),(754,3579091739247529680913),(756,117108525670534),(758,1139548704904274066),(759,727940178934704265738620092457),(762,38388006967746293205311561),(764,9445881518900643741918),(770,40878426359450087458611458900663386260),(773,21104030033901641513781725861140512821),(774,5756068781163868618805),(775,549710364621833915466157047953),(776,77076954032733892203765910),(777,2515281262251981731506388558430236),(788,972894631594852404),(790,38388006967746843095203917),(795,14647097636781151133702),(796,33853944789819433645621292),(797,2555846082063747991168796903096350),(800,8191322759758404116637),(809,1085480220675416200),(813,77076658808251026444042385),(814,887265758219247657),(815,65799361937179488204363274760380432425),(817,2150145892881844370974055009206316),(820,8818115693111828783137),(821,8449590689239293116622),(822,2656506796896321347588),(824,1139548160047677613),(829,2535563671855190644012429787316228),(831,414379549934125075),(832,8449622215536330580174),(833,140202833830071),(836,9408839394920943370390),(840,508963388110790697),(842,15436906723),(844,4464598510128979419209),(845,5172618633494152180603390147264674),(846,5172633488774476053746941877870742),(848,57127722438029772546211976),(850,4464548966684317442077),(853,347126400220962830370236260414697363447958),(854,4686022491058282971183),(856,131401304367238),(858,9150666052579047833641),(860,563000534983155748),(862,9150666052579048063017),(863,9408924963310440538269),(866,468430990793383983),(869,31435650374687562276151304),(870,3579091737048439660576),(871,1139548160517439667),(872,53836269410296945255806750403630538822),(873,567044850160771231534715207733),(876,4612194981816908029993),(877,37782769240641937972109348),(878,4169459609948582707241),(879,1130522268021702789),(881,37782769240639186508480532),(882,20771459326489643627523600256302448648),(886,8707894651364685938852),(887,42540468488705584999568901700238418012),(888,4612194985665198686249),(889,1416263396679247620856343973083611479396532268),(894,61964864639088882328150158),(896,4685909892269491871761),(899,7969952819276588228761),(901,468412297619251205),(902,110016861775403971802210345),(904,4612194969170645196841),(908,9150634525732254580777),(912,33854018585804027250196524),(914,270245117720600596),(916,1416267481563174156626793712776967084910854202),(918,7933059331129169125523),(921,9003074085041038721123),(922,1148536113151058067),(924,77077913177855133291372701),(925,65799361919845607718892806582099509277),(931,13429788193594314162220),(932,1753174),(943,7383074427244926307191313727324180),(944,3579082729849252077599),(945,9482563290579864764552),(946,1148541614736212121),(955,13503521126143398363182),(956,13429734148748914237484),(957,138003005079700),(963,1148550411634614491),(969,1080995317645164718),(971,314474553374939047716318625823),(976,4612194973569497276489),(979,4612194982366663966756),(985,4685981958661032509487),(988,11602063195353064838330892216572540101851573960770),(990,68727664648261),(1003,314474553079809162984198832194),(1009,7969952817074612093062),(1017,68726725288027),(1018,1148557009375371469),(1021,1148541614467752086),(1023,1135007172124975157),(1025,563017029201076269),(1040,9408695262138332397718),(1046,68725651234869),(1056,1130533264211607716),(1058,9798992004),(1062,140754468831420),(1064,9445881502405955821775),(1070,396363500479750149),(1077,1153061708313116862),(1078,9298185943824139460677),(1081,1153045214564909213),(1092,1751936540138848260),(1094,1769950938648330244),(1095,1787965337157812228),(1096,3394597273062567346196),(1097,1751958533056086060),(1098,1823994134176776196),(1101,7859159740101816459411),(1102,1148539963052327036),(1103,9408812373322172194969),(1104,968374537145335967),(1105,549710363957796167558068674705),(1106,1013428126947205273),(1107,9445746396066402181280),(1109,628947897750361596845895565510),(1111,70126147083293487807922309),(1112,309521886228275898317894393864),(1116,3318049),(1117,3350817),(1119,3252519),(1121,33853944789817235360546820),(1122,1769972931565568044),(1124,1783483730447679532),(1125,14499618272979467206722),(1126,1819512527466643500),(1127,1842030525603495980),(1129,9445872504003733766317),(1130,4612122900580148682772),(1132,563003283292266516),(1133,37480611392548597035008028),(1135,4612172457220829274182),(1141,34155733486844773241905225),(1143,3219781),(1144,3252549),(1146,3318085),(1149,3252551),(1152,14942340130748496445506),(1153,14610298737421724516418),(1158,262470492295739760873408970758),(1159,3318097),(1160,572024230469156911),(1162,534850851397385166723711402130),(1163,31435318328795583880921095),(1165,1148538315999994006),(1171,3187055),(1176,7933045821429597528223),(1177,118209782145156),(1183,553991138517237782),(1184,702645113142616117),(1186,572025879400980509),(1192,711654512695975969),(1193,623995533130310267332200112324),(1203,4612140932571314167849),(1206,15089819494550180372486),(1209,31435797966662797806346276),(1211,67),(1212,77380587593325485431103688),(1225,4612122915974922444832),(1226,7637744768020833730696),(1228,9076784491345179041942),(1237,14647093138680357363716),(1240,8523409190731657134287),(1241,539028040540329225041730897541738329587716),(1242,9076811514592278274198),(1243,69219231389185426411004063),(1252,29140346839060),(1261,1031443076219510932),(1264,1148557008704086178),(1265,172884213875458018691234231915361341915180),(1266,534852666298923245296348700805),(1271,1013428127954034847),(1273,3984965149812410720297),(1277,77378263010813479612579997),(1286,3837377668281373466665),(1290,1139543212245262498),(1296,69823325301027326650556453),(1310,1026930674324283433),(1311,2150098844208105591415719610859524),(1313,2150098844208105591415721020260358),(1315,32988905766931),(1317,8191322758108935544991),(1318,9039863975001919627396),(1320,77380587633871627583520972),(1321,9076798001594171441305),(1323,9335137985916090704029),(1328,72846340893921841952358536),(1333,69823657410009289765077124),(1334,8191327264458147291289),(1345,1008926177124515936),(1348,9445872502350774812829),(1350,8191322743262911111322),(1356,7969930299079091871753),(1357,56221028077815803021459592),(1362,125908511531209),(1363,3579064709402958495773),(1365,75566940564456010818404530),(1367,42205057904710582898690752846672527432),(1369,9408979014206107541666),(1371,954873080286290009),(1372,3800466180030908219465),(1373,1008923976489967705),(1374,3579064714901120999494),(1376,1080990366620917865),(1377,69827377741886),(1378,544987237797502998),(1379,4685909894469521760285),(1381,1148541614333493401),(1383,7785431311701242953865),(1385,572025879736934462),(1386,1144037465621373086),(1387,1153061708313116883),(1388,1148557009375387855),(1390,1153061709319864533),(1391,9408839395470833500310),(1392,9408812373322977501337),(1394,68010120926460533521105029),(1395,9445818437715709108369),(1396,1153060609606852813),(1397,495453140528439366),(1398,436895898602676297),(1399,4685909894469522153545),(1401,596758434119235748101247860910),(1402,9408924967162288111778),(1405,40),(1409,7933005284632488460420),(1412,88859885123836129285840932),(1413,8191327264457543114887),(1414,977381184965869640),(1415,8523368657784918950023),(1416,1148550411634647238),(1419,1040455223679312073),(1421,1153060609002873020),(1423,262470492037476332793191841836),(1424,116561655931021),(1428,972894627769163909),(1429,122407650373614628820762655),(1432,8560262140434176327816),(1433,1067409743313969188),(1434,139104395829405),(1435,7969952819276588228755),(1437,1026904286313717869),(1439,77380586976267454355152916),(1443,8892267476372868399240),(1444,8523395679932775022742),(1445,38387859393790403114426397),(1448,563017030140600349),(1449,53198639728292136364343429),(1450,4169419074803425943564),(1452,1085491219751608480),(1455,6530877072654526980236),(1457,9445881522749001547998),(1458,900803498021822473),(1459,32039670540121858879045636),(1460,2150190453584585897409895756611588),(1461,4612122919274195583053),(1462,11990861078954968186946),(1463,563007134804353069),(1466,9335097462319832735945),(1469,1031442526463230085),(1470,3837377660034230853670),(1471,3579064713801609158685),(1472,3726683695789549985833),(1473,1153025970023956541),(1474,1153025970023145505),(1475,1080989267109322861),(1476,572010484829167686),(1478,1148550411634589886),(1479,1148555905367113890),(1482,139100905979932),(1485,138001393885276),(1486,8855464086055177527368),(1487,1026930678417760325),(1489,1085493418036633764),(1490,34155733468820477919436808),(1491,11953868503918762827785),(1493,34155991763778153038266436),(1496,68725651431484),(1497,4612122915975459274812),(1498,8560329705973458854023),(1499,3247009800328159985684),(1500,552174456161016907438387986568),(1502,132506252288153),(1504,69825297104947),(1506,170158797699039872747662515200064999489568),(1509,631423777164660360175984369734),(1511,38388006927205648610959430),(1512,9445881522749001547966),(1513,314470321470415540720478142508),(1516,9408965508355497320607),(1517,69827377741871),(1519,563000534983155732),(1523,7932955736241568268447),(1524,7859159740101682143365),(1526,1139544862317985954),(1527,4868332964281059952614886513688712),(1529,999917329071923353),(1530,563017031214342189),(1531,113260906021007),(1532,107),(1534,70125667467947571225600133),(1535,9002984003701568995476),(1537,4612122919274195181597),(1539,113260906135695),(1542,33249297426088779860983830),(1543,72845455265533977341075592),(1544,572024230469492830),(1547,6936754982421794029713),(1551,9076770979995400183955),(1552,972895730301067411),(1553,1148555359034204343),(1557,31435871776160389450506278),(1558,9408884439714383716527),(1562,77380144799408473029337248),(1563,9445746396066469306528),(1565,9076870067985174544455),(1566,67103020796430335752716433),(1570,69827377725500),(1572,4464575988282216226838),(1573,4990022472863264745527480802885670),(1574,9076811516241478590614),(1579,1035937873579024425),(1586,42374213577184149730500987348122329238),(1587,1490996),(1589,8892371100950437871782),(1592,4058752127208035786790),(1597,262463237855265752723526688774),(1600,4464621031974131597329),(1601,76473560948479821878239326),(1602,1080947483116707881),(1610,3800452665933491224649),(1611,633902378211998707192077582498),(1613,1080973869852729385),(1615,454896551270432809),(1616,572025877991768095),(1618,4612194980714644938793),(1620,4612172464368527310884),(1626,69825498669118),(1630,1139531116677685405),(1633,100066362884112),(1634,307042076661112988414421516332),(1635,414381199403425812),(1636,436899197540278340),(1637,4685909893919765954589),(1640,3579078226249959866399),(1643,140204712845471),(1647,9408812373322977894601),(1650,8228216240753963761694),(1651,62871559003799854209179781),(1652,8275502924778873340439527057719362),(1653,9408924948467973095583),(1656,572019281996062790),(1657,4169401060405654691872),(1658,69825297080351),(1662,88521222373392),(1664,37783101295547713162223652),(1666,1010196855527141268650463993922),(1672,69827176046639),(1673,563003285641535555),(1676,307042983687519092713074475052),(1677,33853833920188962826453008),(1678,3984965149810598518789),(1679,1040453574143418569),(1680,8523220018653901873302),(1681,163),(1682,9076798001594171465878),(1684,9445818456959042035872),(1687,9408979020803647135934),(1688,68725651152941),(1692,468430992873758767),(1693,486445391383175204),(1696,9298163434072474353694),(1701,9224227823600260079773),(1702,17114325164),(1704,141299458998384),(1705,468429892825489444),(1710,141295700902000),(1713,1071983720276877513),(1714,9408924972110828986569),(1715,1098996520874180756),(1716,1004420926618451998),(1721,4612172464368527114300),(1728,1098996520873787461),(1729,1040449725718405270),(1730,9408924949568290160800),(1734,100067437314064),(1735,572007186361409558),(1736,572024229395554366),(1737,69826370846779),(1740,4685981949864469717065),(1741,77078097884006441846825117),(1744,1139531116745236676),(1746,8892375605650314944687),(1748,7969961829224622252167),(1752,37480611401557445557133340),(1754,1035953266741813289),(1758,77380587633871627650302125),(1761,122408425186410819356295234),(1762,119688342092277903713206338),(1763,4612194982366664065072),(1765,9076798001593969721415),(1767,309519165813126866225137885252),(1770,68726725247067),(1771,574473094970082794893887996036),(1772,72846340893919642727358599),(1773,574473094970082798742581878982),(1775,633902378470248625024578281678),(1777,7969916788280344584325),(1780,69827377872990),(1781,7564011834922329342097),(1793,3579064711052628590623),(1794,1148538315999994054),(1795,42374132388109497791028127430919815206),(1807,1153060609606951141),(1808,34155733468820477919436817),(1812,4612122919274195189789),(1815,5192923329041194570895913798467746),(1818,4169450606599229276177),(1820,508963389319012425),(1821,572019281996005438),(1823,30225949719762040749342724),(1827,9076770979996407218326),(1831,123314344747336099095494722),(1832,2150098844208105591414070947512326),(1841,9445881516150320775343),(1842,4169401061505165942801),(1844,972894630990553221),(1850,9445881521099398504670),(1856,140754468831389),(1864,65288930955623952536486021),(1865,9076770979996205965462),(1868,77380661308242536426627217),(1869,9076798002144061571207),(1870,74357461301979076927676551),(1871,14905446626656480772125),(1873,118761551593493),(1874,7969952814319322701874),(1876,1139528917520589001),(1878,1139528917520195737),(1879,9482599315528928624776),(1881,941305654743367768),(1882,1153045214564909209),(1884,4381525409328206670678544033579140),(1897,120),(1899,1040449724912705683),(1901,67405584369311056089612424),(1903,4990042282019735149658621567631494),(1905,65289853509024612403519621),(1908,1148541614467735735),(1912,7932955736241568268438),(1919,463926291520200745),(1924,1044962120431427623),(1927,139104396083357),(1929,572025878662783005),(1930,633902378470275652120437309614),(1933,563017029805056045),(1934,3579091737048036663313),(1936,131957436235919),(1938,4685981954812338757649),(1941,1031442526463664276),(1944,1153061705090981983),(1947,1004372544080191591),(1948,572025879535558743),(1951,1076422440597127248),(1961,75564874335441879613825181),(1962,140204713033911),(1967,8523364151435908554902),(1968,1139534415213011092),(1969,77380587178931090075590697),(1970,534854480019712092008292262036),(1971,4464621025928227135520),(1972,4464575992129231691817),(1973,30830043577577798159613956),(1974,633901769136772302177871241257),(1975,633901773527669405504108732564),(1976,15436537958),(1979,1153060606586691772),(1980,1040457422299799716),(1982,4058752127208774099017),(1983,3689691127350883926025),(1985,40545774391147199097533208290486984774),(1987,34155733468820477919436807),(1989,1085491219550249117),(1991,279808000370424893023302664236),(1992,2555846082366163931527589801771038),(1995,4612235505966143651917),(2001,9408852905719624155286),(2002,9445818456959444689056),(2003,572019281391935567),(2007,9445872513900345131069),(2008,2576128491667288936085707345477676),(2009,40546159957512831582515614891845533829),(2019,3800484189480675614761),(2020,2656412220204165152772),(2022,68725181423645),(2026,4686017983609291030598),(2027,7268503610982702424105),(2029,1148557007495823388),(2030,17114325144),(2031,999917878961954963),(2032,454892702778335252),(2037,4686022496006420889679),(2038,4686017978111397322825),(2045,117111478493317),(2054,9445881521099197178046),(2056,69827377856604),(2057,39549218670826019240489833975731912791),(2061,1130507972356915350),(2064,846764701413228677),(2065,2150190453584401461496005454520324),(2069,4169459613796068098093),(2075,69827377856572),(2080,4685909894469522219088),(2085,68723436593188),(2086,572024229798355023),(2087,819740899793084437),(2088,3837206520499544596488),(2089,1139548161054703773),(2091,68726724976693),(2094,572025879736934494),(2095,508967238012370989),(2096,8275502925988131246486228056948781),(2097,4501284810151336255514),(2100,4612235519711716900941),(2106,1031443076219117701),(2108,7268863929742976516229),(2111,554003234286264358),(2112,4685981958661636603942),(2114,20771337609745775615891122542405337132),(2116,468430992672546863),(2117,4169432579004164341805),(2118,4169401061505434845257),(2119,65289927296000907107434631),(2123,508963938873499696),(2124,4686035993059998187599),(2125,9445746396066468855967),(2130,68725584339004),(2134,33249297426092078463115337),(2135,9335083949870810767524),(2141,72241545438261959650369609),(2143,1148557009576845474),(2148,1245236),(2149,42540468350014889909091586831377022998),(2151,2080894),(2152,1026904281481289765),(2153,9076653871010919268502),(2156,52),(2158,32989308690452),(2168,508966138500735047),(2170,1031444175731146949),(2172,7268485594932174037033),(2177,15033639008),(2178,1835104),(2180,16912687228),(2182,16107380848),(2184,2064508),(2185,10470236188),(2186,14610330271413866733609),(2187,14228578388),(2193,15302320228),(2194,1867876),(2195,13423026248),(2196,1638472),(2197,1966192),(2198,15033884768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570154 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb41748a891edd 0x28a21f5c3a517a2 0x128c541865514da 0x29c453385511302) (w 0x13063f38c648947 0x2ffa265c0410c19 0x2ca45264427884e 0x183656a85770aea)) (q (w 0x1abe2cb84f303d5 0x29822f1c5e30491 0xe7a37bc4170e1e 0x4bc42247139dae) (w 0xde01b83f48e2b 0x2df21fac6f516f9 0x1bc617e86f105ba 0x437204fc09f09a1))) (q (q (w 0xfe424b44d18712 0xfe625287372096 0x406988f104b1 0x1cc439b83f91206) (w 0x1cdc258883a87f3 0xa0c35b827a8e2f 0x37a484485da84f7 0x1a3c5e9885915d6)) (q (w 0x8e434f45db902a 0x139c0ca42398e7e 0x139e0378d1a832b 0x8d408b86011121) (w 0x11ec23b46b78b5e 0x175c2cb447b9236 0x104a344c45d0d12 0x38fc47c86c3091e)))) (q (q (q (w 0x19fc44687cb16d2 0x22441198b7f0ade 0x45c2c3838d070e 0x28da209c6e90b5e) (w 0x21443e0471b8782 0x38bc58d471d8f06 0x1c9e50a87030e96 0xf14327837315b9)) (q (w 0xe6c19443739566 0x294456e884b0992 0xca63fc8823072a 0xb821cac7f9217d) (w 0x10c12442e18596 0xc4476f439b91a6 0x17e2395c8070c8a 0x109442045f98fa6))) (q (q (w 0x111a212c75b048a 0x24ca153c455054e 0x16d43fd8c230dbe 0x8647d247438aa2) (w 0x1d4e41484468e8b 0x27ea3adc07f10d2 0x1d94223477f8432 0x1d962e2821d1a52)) (q (w 0x14c43c2c7550f7d 0xfb4138829c8f1b 0x13242bd85730cfa 0xe742988acb0f7e) (w 0x1f9c41584471a46 0x2e3404d84550faa 0xa7657d877d0f0e 0x25f44b484f70265))))) (q (q (q (q (w 0x5c4224455931e 0x19c7d140118022 0x1c64212884502ca 0x442e6875515e6) (w 0x398c12f87e70fd2 0x14c440486451846 0x1a0c1e0807f088e 0x5e69484468023)) (q (w 0x92a12fc5c51d69 0x229c00b424b817e 0x111a00bc5b5186a 0x111a2bdd09b0c96) (w 0x87461a8c3709c6 0xd4409780a689c7 0x1f943f687eb108a 0xbdc17a80c9018a))) (q (q (w 0x5643bf878104ca 0x29e1df880d1a46 0x14f2062c5c30d09 0x31624d80c50c92) (w 0x25d2064c5bb0d15 0x1f646e542f58062 0x19641e98c648937 0x19c344453d9012)) (q (w 0x2f642cb87ef09e2 0x202432c83d30b32 0xb1e1638a5c80cf 0x13c65128003144d) (w 0x8e08985670045 0x26e22e6c2b12115 0x7e4cd8957003e 0x15bc1c2810f0375)))) (q (q (q (w 0x17fc1ff8b211766 0x13f627e87608c97 0x3cc05280bd088d 0x17fc26a40bd80ae) (w 0x4ce08b81328cfb 0x1a264c78cd712d5 0xb820d5c1ab131d 0x20e423f42e19a46)) (q (w 0x380a23fc5f30c06 0x16bc88245018a02 0xd7432d84468ec3 0x1d7422342038406) (w 0x337c30a8dde86bb 0x28dc2a1867310ea 0x26e40998b7f03e2 0x1d844cd8a2907e2))) (q (q (w 0x25ac33e894c8cb7 0x2ba4223467d931e 0x21d44118ab305e2 0x30c223475d9a46) (w 0x30e6918829171e 0x1cc4680833306b1 0x17664c789830bb2 0x263a3c0cac109e1)) (q (w 0x1d223c3c9690266 0x131429f478f800e 0x28c07a8995059a 0x2e1c34c8a2a859b) (w 0x42fa29fca230bfe 0xf6a34ccd230fee 0xd7c22343db880a 0x1a63be887900d2)))))) (q (q (q (q (q (w 0x262c4bd83db1305 0x262c37c897a86bf 0xaf612a82bc8df3 0x288c06c8fc71455) (w 0x18543528357172a 0x10fe21f8f868f23 0x449c1e28f6d0425 0x1e4457d8d2310ea)) (q (w 0x1d744c1421395f6 0x2bec109897b1f8e 0x13ac2e08dda8427 0x1af44ba84990896) (w 0x7541e28ddf16c6 0x201c57d8d231022 0x1af424643c590ea 0x3647bb80870a5e))) (q (q (w 0x170443a8b9512ae 0x21d4178844706ae 0x253410a86fc81b3 0x3c5479082e912d2) (w 0x3644ba83c11eaa 0x19543528e65088e 0x21d417883c50c2a 0x201c57d88110426)) (q (w 0x26e41ab868881b3 0xbfc66b883101b2 0x366895851d0e92 0x13f430d81911205) (w 0x25dc21787a1087e 0x2bec5fc91110bfe 0xb9a109c0d92252 0x27417884470a5e)))) (q (q (q (w 0x1142c4841f13ca 0x28ac0a5815502d2 0x1b6410a80870c1e 0xedc51b865b092a) (w 0x6f457d80d91a46 0x1161ab82130b82 0x28ac1738417211d 0x1b6404380a50a5e)) (q (w 0x28dc32d89571986 0x1a941ab85c115f6 0x19543278e65088e 0x6f406c80450c2a) (w 0x120407940458426 0x3ce48d847b08ee 0x3cc499808316a5 0x81c43782971e42))) (q (q (w 0x8541e088071052 0x5a61f480f481e7 0x211412184811fbd 0x36a103c08300f6) (w 0x14bc173816902ca 0xf040798447014a 0x13e43b140f3842a 0x148c10a83c101b6)) (q (w 0x3c8406184dc82d3 0x27467380ed0626 0x126429181691266 0x30e10a820701e6) (w 0x3d460390d3052d 0xa2407840ed81da 0x21141928821180e 0x201c076808300f6))))) (q (q (q (q (w 0x163c6f140838782 0x29404189330b26 0x193c337844709f6 0x85406186150caa) (w 0x17fc26a8455129a 0x84c0228975131e 0x11606c8d23037a 0x26e47e681fb1335)) (q (w 0x10bc6724083946e 0x20a061c6151a82 0x20e42983b506ae 0x58c03387e715bd) (w 0x20c4ba85d712d6 0x36442988110186 0x13045704067808a 0xd5c4dc820502a2))) (q (q (w 0x170442983b5100e 0x20c1ab8d688107 0x92c5fb408390a6 0x14f430881eb2036) (w 0x145433c40c382c6 0x3f3406181ed0bbe 0xed44b5898f0bfe 0x30e57d808310a6)) (q (w 0x25d4061865912d5 0x36402280670106 0x1140568780808b 0x11617f8afb094e) (w 0x44aa033c1130cfd 0x28a48968045808a 0x20e20e8045808a 0x2532056c1ab0089)))) (q (q (q (w 0x30e4c1897b068a 0x36610f829715c9 0x30c2de82190f0d 0x21ac4998f2101b2) (w 0x308c1e0882b01b6 0xbc432288071a46 0x1b64418804510f6 0x9c457d8083015a)) (q (w 0x20e57d88110106 0x19145198ee90269 0x20e02280831316 0x114041841d1309) (w 0x2b6176826c8107 0x11602280830f1d 0x16f47e6821912d1 0x21ec20e832b0356))) (q (q (w 0x1d843c780450ec2 0x3d8c7b74045808a 0x28ac35b899b0422 0x348c4f0869910ea) (w 0x28a457d86fb008a 0x10a41c490628107 0x15414082fd094a 0x64429c8071174a)) (q (w 0x70c48089031276 0x25dc27e81cb0c36 0x143c33c842f0f42 0x91404040c38df6) (w 0x2fc05c80b5108a 0x1cd40a883cd03d6 0x255c06183b51372 0x288c29f864b068a))))))) (q (q (q (q (q (q (w 0x2fe43598d2310a6 0x201451483b70422 0x28dc7e6899b008a 0x2063b08afb0106) (w 0x227c2238de30929 0x170470280ab093a 0xedc3b0808108a2 0x20602280831452)) (q (w 0xffc20b8dcf1455 0x111c51184fb0bba 0x1954327842f0cde 0x28dc1db80810c2a) (w 0x1bec0228a290106 0x2082040cafb0ec2 0x37aa041c7db0d3a 0xd5c04040ab841e))) (q (q (w 0x30e2ff80c28103 0x11c206cc637147d 0x3b627f80710872 0x3ce1c488190235) (w 0x25a410a8f6307d5 0x1d9c35289830112 0x7547aa83c10c2a 0x263c34c887512ea)) (q (w 0x1bec02288051a46 0x204344808115f6 0x2740c68a9a82d3 0x90c1d88845088e) (w 0xec204ec215040e 0x217c22383ed08ce 0x301c0c0809d0c9e 0x1e243c5824f04d2)))) (q (q (q (w 0x11446b182850e0a 0x25ec00585d9042a 0x25d4061867d12d2 0x1acc6918853037a) (w 0x20c45fc86fb008a 0x228204ecafb1f9a 0x1f9c3f7886f0d92 0x25d40b185970b32)) (q (w 0x196440288110bae 0x64604089748187 0x1e2427b86ab088d 0x150c43788a103c2) (w 0x292c23b87e70fde 0x30c228819102c6 0x2744b58659076a 0x2014691885302d2))) (q (q (w 0x26040408761008a 0x27688680818102 0x30e2b1810f03b9 0x206040809d1315) (w 0x308c4ba409d883a 0x263c04e80811046 0x10941af4169813a 0x5bc499878b171e)) (q (w 0x1f9c06d886b054e 0x25d443d8c230782 0x20432280451a46 0xa9206dc169013a) (w 0x36c195897508a2 0x1d2404e8081008a 0x43648958afb094e 0x32041a28b3a808b))))) (q (q (q (q (w 0x264c07740818606 0x36e0229116813b 0x2892077c60319e5 0x54a022c04501b6) (w 0x36e378873121e2 0x2eda030c0610159 0x2b611981190e16 0xfb20b4d11312d1)) (q (w 0x5be1d9809b1736 0x8bc46184fd0551 0x429442186b90972 0x6462ff885d1766) (w 0x26e46b48d9b1335 0x210a0e1c80710a6 0x7562ff8bb30ef2 0x7ee2ff875f06b1))) (q (q (w 0x11ac03a81f70cf1 0xd64461856e841f 0x182431c42138bfe 0x2612125c83f107a) (w 0x4209aca2d026a 0x28dc018831508c2 0x21dc3cc8afb1022 0x1d144b44011808a)) (q (w 0x43643a2845484db 0x325a144c04510ee 0xa9643b88070c8a 0x111c3a8849f1099) (w 0x44446978ad90c9e 0x1e6469188531aba 0x1b0a174c807008a 0x1f1c3e587bd1efe)))) (q (q (q (w 0x381c199856b0ade 0x2da41fa827d0502 0x17fc03380ad01e6 0x2fe457d897705fe) (w 0x441486c8045171a 0xbb617488070ec2 0xccc2b7846b0425 0xfd413e82810322)) (q (w 0x19c05680f316d2 0x28b46b482138bfe 0x17fc337897717f2 0x84c7b842f18c2a) (w 0x2bec4bb80450f32 0x1e6442982f10462 0x19bc022865917f2 0x5bc30a85ff15f6))) (q (q (w 0x1854691867303da 0x43642ff804510f2 0x1d8417482ed220a 0x348c1658af482df) (w 0x1a944cd4231808a 0x111c1e083b5166a 0x214c11886150c9e 0x8c6022871b15b2)) (q (w 0xbb60b782cb8aa6 0x255c3a780a30b95 0x9f40f98a2b045a 0x84c5b4867907ea) (w 0x1e6451680ad01e6 0x17fc0338d1317f2 0x2b67e6899b0742 0x144c109c0711219)))))) (q (q (q (q (q (w 0x288c312861b08da 0xf546b2866f0866 0x1bbc56b87e509f6 0x25d4056877d1cea) (w 0xf0457a83b5062a 0x348c429806710f2 0x2fe4403804515f6 0x1e12056d0d90bfe)) (q (w 0x19bc27d8d4d05a6 0x185440380451a46 0x1954223886310c2 0x44142ff80ad0c9e) (w 0x2b60b7876105da 0x5be14d837904d5 0x2b600180ad0e91 0xc3a4823105d1))) (q (q (w 0x17fc1c786b88463 0x436457d822f0462 0x1d6a056c0ad220a 0x8c6322880710ee) (w 0x21ac3f3877d0269 0x1914403887710d2 0x21ac3be8010826b 0x21dc6918d2f054a)) (q (w 0xb8438d8645008a 0x10741444011808a 0x114322823105c2 0x9ae05680030e92) (w 0xfcc347841d1305 0x165409a859d0866 0x1f9c13585a10e56 0x1d9c3be87d50fca)))) (q (q (q (w 0x1fc435823110d2 0x19144038afb10ee 0x2b400180450e92 0x10741e08270826b) (w 0x4364135cafb1022 0x2b40018749026a 0x2bec37482fe815b 0x26c2778752826b)) (q (w 0x21e45c6813d1622 0x28ac0b78a231456 0x348c09a809b8476 0x1bd437f86d7008a) (w 0x1a2056cafb015a 0x8445c140698e9a 0x70c43c89750322 0x1143cc8d231336))) (q (q (w 0x25dc57d80ad05f2 0x2da4037827e8513 0x46419986371ee2 0x346c49581fb03aa) (w 0x1143cc88c91126 0x2b4698806712ee 0x1be2ff8afb105a 0x17fc41f907f1ee1)) (q (w 0xccc7bf827e83ab 0x1f2c0f08f970ad2 0x19c360907f0d8a 0x78616b82d10bfe) (w 0x257c4d482151b09 0xbec0ea838503c2 0xa2403782d105ae 0x2fe405682f9008a))))) (q (q (q (q (w 0x2402037cafb0266 0x16b433c8cd10a06 0x7844668d1b03e6 0x348c51681c30322) (w 0x4cc5fc80450f32 0x20b40568d3112ee 0x1bc1e085ff15f6 0x70e16582e880df)) (q (w 0x756347855f0fa1 0x7547b841e1945a 0x224441a832f03c2 0x1bc11a8ca90d72) (w 0x441486c85ff15f6 0xc3a487610386 0x70c3a4406f826a 0x8ec14441358006))) (q (q (w 0x1bc38186971a46 0x5ba0e1c0450ec2 0x348c09981c30476 0x2bec3b081350e92) (w 0x11403787030006 0x8ec034823e82df 0x1df4691870302de 0xc022874900de)) (q (w 0x19cc5c2819080d3 0x2e3435f86151382 0x28ac4d388790782 0x5be68985ff0f32) (w 0x21e43dd87092251 0xbac11a8ca90e5e 0xbe4691813302de 0x1d242ff806f0efa)))) (q (q (q (w 0x2bec0568761026a 0x43640348003008a 0x348c04d4069a20a 0x1bfc36b806f008a) (w 0x1a657d80690dea 0x1a400380110e91 0x8c420e826c8023 0x21dc86c826b1f9a)) (q (w 0x1143a486450022 0xd02008c069000e 0x4488b4069846a 0x11d2008c011144a) (w 0x15444038a531d36 0x201c179406f8b72 0x16e4020849c8137 0x25ea056c7f90aa2))) (q (q (w 0x348c1ca41358b66 0x646211877a82df 0xeea0e1c5b90939 0x39a40c58b03166e) (w 0x2dea0c5cd230b6e 0xaa482b412f825e 0x1f542bb41d5852a 0x52c422812b00de)) (q (w 0x15442dc8e9b0b32 0x16cc710406f900e 0x8945198a2312ae 0x2114219806f1a9a) (w 0x16e474d85990296 0x294c2798afb0aa2 0x126425188070022 0x294c2ae857f08ba)))))))) (q (q (q (q (q (q (q (w 0x154440385b91d36 0x52c4228ffb0022 0x201c2dc85991d36 0x1be4ba80110aa2) (w 0x28aa0f0c7fd084d 0x7ee64d8a330312 0x4ac0f080ad146e 0x347c57d85b9093a)) (q (w 0x1be4ba801100de 0x440378bf31139 0x1cbc39987d0815b 0xe24116823301fa) (w 0x134440c831f20ae 0x2f2c38b40fda096 0x896008855d0286 0x2740f8812f12d1))) (q (q (w 0x8c4525896a8463 0x894219859f1266 0x1ff407e88cf11ee 0x1b6421f86911306) (w 0x201c40886b5130a 0x25dc5fc85510aba 0x4d44bd850f0e22 0x2bec64d801117e6)) (q (w 0x260c34986d2844b 0x14e41ff87311072 0x232c47d8935088a 0x19e41fb85011206) (w 0x3be359850f01de 0x17a46b3877b0105 0x10cc22c8bab07fe 0x20e2a888070b3e)))) (q (q (q (w 0x2fa2118c1e10591 0x2dec2be85cf0302 0x24cc2f482310b22 0x25a44a6808302ca) (w 0x3bc0f681f103e6 0x1544429881112d6 0x4d44bb857f17f2 0x2fcc4bd8afb1936)) (q (w 0x348c1e082250022 0x9e484b863a81df 0x1ae43378737102e 0xe443038525107e) (w 0x20c2198969174a 0x3bc0de81631496 0x214c4bd850f044a 0x25dc2bf8bf90aa2))) (q (q (w 0x326c0088bf3026a 0x1bc05683c115f6 0x1bc0088bf31316 0x2f7c08782308107) (w 0x262c4b483910c0e 0x1654499818b067e 0x20c2db8d1f1a4a 0x2fcc57d8551100e)) (q (w 0x2604056806f0022 0x1be008806f17e6 0x20e22e87190e39 0x20c3be85f90aed) (w 0x78443c82db062a 0x3a6c0a588450256 0x20442dc8a530b32 0x2bec0088551100e))))) (q (q (q (q (w 0x20e4ba8d2300de 0x1d9c5168aeb1455 0x211443c85790bf2 0x36d421989750296) (w 0x4c6928e9b0b2a 0x201c04185b71a3e 0x440378afb0aa2 0x1bc04d91108107)) (q (w 0x2c7a04dcd230022 0x1b2c13d904b05f6 0x253411683cb07ee 0x2b9c2e581ed16ca) (w 0xe84054896b07da 0x26145a889690d7e 0xc54156887912ee 0x4d462b8755095a))) (q (q (w 0x1e0c223897b1a46 0x2e3443588131052 0x21e416d83c10662 0x1bc57d88070136) (w 0x20c5fc801117e6 0x1b7c198409b9a46 0x3a6c7ef884510f2 0x201c041809b0b6e)) (q (w 0x4414008806f0aa2 0xaac4ba406fa1b2 0x16d42a88311146e 0x21ca041c01100de) (w 0x10f451987ff10ee 0x4ac0f08a2b0312 0xc444ba846f108a 0x1bc41885b50aa2)))) (q (q (q (w 0x2bec37f80830022 0x1bc0078a2318ce 0x1d0c03740838022 0x11e2037c0110106) (w 0x7c47ed408386e6 0x2ae09480aa8137 0x208c3fa88750105 0x2112041cd230aa2)) (q (w 0x1a5419440ad8256 0x1fd443a816f06e6 0x3be6918551100e 0x15da09ad0f502cd) (w 0xcf42a885b9028a 0x262c1ab80ee828b 0x18540088f671562 0x1bc32a864f088e))) (q (q (w 0xe1487c8a9481df 0x4a405581350aea 0x3c740f88965135e 0x214c2dc80831a82) (w 0x195432784470c2a 0x263c04d896a8297 0x196400880ef0296 0x16cc57d86ff00de)) (q (w 0xe1487c8a908137 0x4a405581350aea 0x262c22489ad0b72 0x447b386771c52) (w 0x195432784470c2a 0x2bec37f846100de 0x7ea055c09b0b66 0x19541ab8129026a)))))) (q (q (q (q (q (w 0x2bec230806f0c9e 0x3be00885b90136 0x26b40c4866b134d 0x181c84689c48297) (w 0x3bc0a5416583e2 0x195400885510b72 0x26c05581650c9e 0x19642d98afb0dfe)) (q (w 0xd52077c06f0c2a 0x1344287871108fe 0x1b5441c8f3e8297 0x261434982690da6) (w 0x17a42c689750296 0x43d409a8573021e 0x193c2a888070ffa 0x25a423082c712ee))) (q (q (w 0x196404d80ab02ca 0x143c33786550022 0x2bec37f80ef1316 0x52e03786150b66) (w 0x1b8c1c2810f1bd5 0x52c4c18235194a 0x143c78e866f129a 0x3bc4c5896b12d2)) (q (w 0x26c05581ed02ca 0x193c22386590c2a 0x2bec37f806f0caa 0x514864409b8b66) (w 0x444204dc0110136 0x195432784470fea 0x2ae04d801100de 0x13243ea82e50301)))) (q (q (q (w 0x8442ba85771eca 0x3be69188790252 0x154440385b92226 0x195432784470022) (w 0x19dc27d8e2908c2 0x26c03786150b66 0x133c0c881028297 0x3c402b80cf011e)) (q (w 0x194c10a8057814a 0x52c4b4894d0636 0x19dc71484fb0a22 0x196430a88070022) (w 0x1bc32a864f088e 0x16cc57d809b08c2 0x130c07740ab8156 0x7c44cd40cf8252))) (q (q (w 0x16e406783571ad2 0x442a8880710a6 0x1bc32a864f088e 0x194a077c09b08c2) (w 0x25a429a831b00ae 0x25ac78e81f1129a 0x201c05581ed01de 0x2bec23086590c2a)) (q (w 0x193c223809b0b66 0x4414008806f0caa 0x25ea02bc06f0c8a 0x267a04dc98f1d52) (w 0x5542cd845311aa 0x43c090812b108a 0x15c0088551100e 0x2e746b940ab8b42))))) (q (q (q (q (w 0x15d41ff841514b2 0x193c2238011026a 0x3be02b806f0caa 0x3c662b840b1479) (w 0x111c2dc80832211 0x4403786550c9e 0x52e02b91268207 0x269c71480ab01dd)) (q (w 0x16e43838615194a 0x1bc32a864f088e 0x269a077c011009e 0x1c1c0778391029a) (w 0x16e4895814b009e 0x1bc32a864f088e 0x8d400e40ef8022 0x2ac2bb87fd14b2))) (q (q (w 0x267c1c886071c52 0x18542a88807019e 0x1bc32a864f088e 0x3bc00885b900ae) (w 0x1ffc1a58a2a803b 0x74027870706ae 0x16e40418afb0206 0x1bc32a864f088e)) (q (w 0x4f46da401d8022 0x1bec89580f1009e 0x193c2238011003a 0x348c57d806f0caa) (w 0x5345528982803b 0x193c223809b15f6 0x25ec2db806f0caa 0x44ac0088057003a)))) (q (q (q (w 0x25a419383de8107 0x260c1a589750722 0x26c57d80830026 0x744bd84150b6e) (w 0x1954327844700ae 0x44aa041c01100de 0x1ba437d8985027a 0x2bec00e897b0106)) (q (w 0x1bc32a864f088e 0x65a00ecd2300ae 0x164c17381750142 0x21c297848508a6) (w 0x52c20a870712a2 0x111c32c80110b72 0x7b403786550c9e 0xc9c00d8e468107))) (q (q (w 0x25a4297818b0e5a 0x7c42db8415129a 0x20c4b5897b03e6 0x19644038011003a) (w 0x1bc32a864f088e 0x1054314401b80ae 0x6c0a2897b0b6e 0x193c22380110aa2)) (q (w 0x441402b806f0caa 0x3d9a00dc06f0c8a 0x3c6c154401d9b86 0xe945734057a022) (w 0xbac02b406f90fe 0x15e30c8623102a 0x1c9a041c16312d5 0x26e6918a371aa2))))))) (q (q (q (q (q (q (w 0x15b2050c6571145 0x2d9c24b85690046 0x11cc256843700e6 0xffc2158cc908da) (w 0x33e00d90ce8157 0x1aa435380430155 0x18642f885e68087 0x2d9c40e8d9306e2)) (q (w 0x100420383cf198a 0x38e4360827708e6 0x417c39780430d1a 0x1da434886dd0262) (w 0x1a5c55b8977087e 0x2fe457d82ff0a1e 0x28422340438fee 0x2863ab8759197a))) (q (q (w 0x2bec35a80432255 0x282021c0cf1022 0x10c89440a19a46 0x1ca42174043a222) (w 0x2bbc89588150a1e 0x2ae2ff80f32022 0xd5c30a85d70399 0x119482e8769077e)) (q (w 0x2ac5118a5f14b6 0x199440880cf0086 0x10e00d8ab712ee 0x29945508fc7152d) (w 0x28ac5cf8f6881df 0xda446d40f1945a 0x3dc47e391228207 0x44c1b48b68827b)))) (q (q (q (w 0xf448118fe1066a 0x1da411a82af0516 0x4f452f8a5b14b2 0x25dc02180ef01e2) (w 0x6c5fc8ab715f6 0x1f2c12a86c08087 0x4f6641813081df 0x22fc180822f1611)) (q (w 0x4f43b7865f163e 0x19bc3d985f10bfa 0x51628786270162 0x52e0fb88bb092d) (w 0x25d41d28145003d 0x2fe455b8afb12ee 0x33c0cd80430d66 0xc7408f8bc0803f))) (q (q (w 0x36607680d8823f 0xdb43fb8357003d 0x59657d8ab70a1e 0x118c05284cf01e9) (w 0x34843638447061e 0x89c80d8b0f1d26 0x213c1f487e70fd2 0x1a4c40580a104ea)) (q (w 0xefc65e83a50fee 0x19944b5894d1a46 0xe940a28cfd0106 0x25dc5fc86b30fee) (w 0x5942eb850f06da 0x199440887f7003e 0x2adc287836d0086 0x444200fcafb019e))))) (q (q (q (q (w 0x2adc4bb801f0156 0x7e894912b019e 0x8c3e284db1c9d 0x8d40ee8b810566) (w 0x5165158b9f0047 0x232442e80d91c9d 0x19bc3d988db119e 0x36628786270162)) (q (w 0x1b742198f090501 0x5961818e2100ea 0x143c06c83751305 0x1940198bb881b3) (w 0x30c0dd81b716be 0x348c32b8447014a 0x115c1ae884e80cb 0x165c45187e70fb2))) (q (q (w 0xe9440580650b32 0x3644b58d23197a 0x20c5fc819b1062 0x175c06c8cfd129a) (w 0x66c332883106ae 0x2fe4067850f028a 0x7c2be816512ee 0x2adc57d80431022)) (q (w 0x2a54436802280cb 0x25dc28780650156 0x33c5fc8ab715f6 0xae415a4023803e) (w 0x354c3518cc9141a 0xbac11a84050566 0x2bec4bb80231522 0x44a400f80cf156e)))) (q (q (q (w 0x1341c386f2803f 0x2bbc2c387c70a8e 0x180408b80e316fe 0x433c35981690a1e) (w 0x15fc5fc8043003e 0x6c55b8afb12ee 0x2c6a00fd1292256 0x1e6451b8d51074a)) (q (w 0x2bb43e586ac8047 0x17fc0498057029e 0x3c47e38023102a 0x25dc3cc8bf9145a) (w 0x35447b691248047 0x10e3cc8a370136 0x1ee40a8849b004d 0x26e4515872f0c2a))) (q (q (w 0xbac80880930c96 0x202c02185ff0292 0x2bec4bb82110046 0x7c3cc8bf9156e) (w 0x11c2011c975019e 0x25ca021c46d0426 0x8bc141404d846a 0x10dc3e283f280af)) (q (w 0x9fa032d04d0ee6 0x8a04dc07104aa 0xa3c50640ab86ae 0x17fc20281dd0326) (w 0x6c44c140c38be2 0x17fc06180d9931e 0x1ba061c79917f2 0x1be4c7894d0016)))))) (q (q (q (q (q (w 0x1ee402180f18a22 0x189c04185970866 0x19c3cc86150c32 0x19ba021c04d15de) (w 0x134021809301e2 0x8c05585d70186 0x25dc3328811019e 0x15fc5fc8ab715f6)) (q (w 0x449c011c01f0f32 0xfc2011c02312f6 0x10e0118601015e 0xffc11683850521) (w 0x22442c38a370127 0x413c51581330ade 0x2ae02683571336 0xe143c382911305))) (q (q (w 0x22442c383ff045a 0x13405584f70ade 0x2bec00f80230086 0x24c5314043956e) (w 0x15bc448858714b2 0x11a428486b70266 0x7c0118043133e 0x1b7200fcab715f6)) (q (w 0xce2011c77105fa 0x136a021c3371b62 0x8cc15488f504b2 0x1c348258c9f125e) (w 0xa5418f90570712 0x1362f98603102a 0x1b3a041c1570105 0x195c4db40938fd2)))) (q (q (q (w 0x149c29984468157 0x30e0c18138815f 0x155c4da87dd07b1 0x45e265857681e3) (w 0x359a099c38f0e49 0x4e62f4884520f2 0x79a016c02d04b1 0x56c0c1889b021a)) (q (w 0x6ca086cd2303fe 0x48c0c1889b0b4a 0x3a72091cd2303fe 0x190c34041459016) (w 0x1dc44f1414f8c7a 0xce019857082af 0x138a0b2c885002d 0x3a420b3c5bf110a))) (q (q (w 0x54424e868507c6 0x5a610e85bf0c8e 0x5be1c4838f1191 0x2d7a0c5c4c50125) (w 0x3a669183b901d2 0x15440ac8da90fc5 0x266422341918b6e 0x1fbc0308ef08327)) (q (w 0x3d2030c4f31496 0x348c05a40338066 0x39669180e4816b 0x60207acd23171d) (w 0x348c12841819a46 0x6c66918296832f 0xeca0d9cd230739 0x348c1dd41dd9a46))))) (q (q (q (q (w 0x84e6918a6a83f7 0x9d210acd2317d9 0x348c52b42259a46 0x8ee69188a28463) (w 0x2b3a11fcd2316bd 0x348c50a42519a46 0x9ae691836084b3 0xdaa136cd230d35)) (q (w 0x348c1e142759a46 0x9ee691844c84f3 0x1a82131cd2304c5 0x348c39c42899a46) (w 0x9066918240851f 0x183a00ccd230031 0x348c03b42919a46 0xa5e691845a80ef))) (q (q (w 0x25214dcd230efd 0x348c29540959a46 0xaae323823a854b 0x782030c06103d5) (w 0x2142f1412b8256 0x78638786f71746 0xa02156c16300c1 0x1aba159c25303f2)) (q (w 0x12e458f42b58752 0x1da479b81cc8573 0xb1e3ba81d8839b 0x1f5407a84250589) (w 0xb2e1a98ce88593 0x6cc0c281e30791 0xa6c0ff83bf0636 0x1b443b58b6c830b)))) (q (q (q (w 0x305a0f1c7ab0f52 0x30aa168cd4d07ae 0x173446d42d38dd6 0xb6e1318cea85af) (w 0x312056c1210159 0x18fc05740c590f6 0x15da090c6850d16 0x31ec19c4125824a)) (q (w 0x1e4c00c42e1866a 0x176221805c8033 0xfe6d0803f088d 0x327a172c523088d) (w 0x8dc5b442e7a046 0xba633381a6846f 0xbae4bd80131305 0x72176c5b32209))) (q (q (w 0x2d546e1401d954e 0x740d281a3211a 0x3fac480401d9d3e 0x1cc446686030be6) (w 0x68e40a838904c2 0x215a0d2c2b12055 0xbda178c76f0c46 0x311405f82650cd2)) (q (w 0xefc1f683850302 0xa940c588a085e7 0x111c5f780a500b6 0x18409c86570172) (w 0x1fe41d283bf01d2 0x16e0ac8163197a 0x19c46b381050bd9 0x1860cb80b507fe))))))))) (q (q (q (q (q (q (q (q (w 0x2841df80930175 0x2442049c3a505de 0x25f2050c2fd20a2 0x291a074ced3003e) (w 0x359c4478e9f021e 0x1cc6e28dc30c26 0x11c425883ff00e2 0x25d452584331756)) (q (w 0x1864311862712d6 0x25dc7b386790c2a 0x1574011850f130e 0x1bfc07485510ff2) (w 0x9744bf84611da6 0x1845d54105931e 0x79c21980bf0702 0x1fe4405859f03d6))) (q (q (w 0x42ba030c6930aa2 0x423422381a1045a 0x18430a86510cae 0x1860cd81ed0d26) (w 0x260c11a801d0675 0x66c1cb800b00c2 0x262c011898712ee 0x118476986ff01d2)) (q (w 0x24c4a6401d82c6 0x262c28782ed06da 0x2bec37f898101d2 0x1552049c4611da6) (w 0x8d47f0833b063e 0x744b480931306 0xbb44c88023130e 0x1bfc4c0898f1316)))) (q (q (q (w 0x283200eced315f6 0x2c03089831b02 0x262c0cd819f072e 0x3b4c37f80e90ff2) (w 0x186087816308c2 0x10cc34689311155 0x260c1ff8bab1702 0x25a40498d670afa)) (q (w 0x204400e810f00c2 0x1fe4405898b05da 0x26040748551131e 0x11847698afb0dfe) (w 0x23c16680b4803b 0x2aac1328269104e 0xcec18e811f045a 0x24cc2a8880b066e))) (q (q (w 0x30ea030c33b21a2 0x28c5d58693012a 0x6ec0da83ff085a 0x1840878d671bd6) (w 0x4f41f4876705ae 0x25a408383a5044a 0x2d2c058800b129a 0x744b586271e4a)) (q (w 0x1fe408281ed12ea 0x9744bf880b01d2 0x261c37f8461131e 0x26044c880230a1e) (w 0x262c76982ed15f6 0x1cc4016401d930a 0x23340a984452096 0x187c2ff88f111f6))))) (q (q (q (q (w 0x19e46e28dc30c32 0x143c76989931ece 0xdb44c1402d902a 0x1bfc642894d1b8e) (w 0x1864c5850f1da6 0x22d40d883671189 0x7b40de81f705e6 0x2dac842408f81a2)) (q (w 0x25ac31380b1211a 0xb40308975011e 0x2fd444382f112d2 0x7441888151e26) (w 0x25dc37f8811130a 0x2644011850f130e 0x3b4c1768afb1302 0x9cc0d0401d9316))) (q (q (w 0x25a4840908d0cee 0x824156805b0c2a 0x3a436e86b30a1e 0x2c23083e512fe) (w 0x743b4808912ea 0x1bfc4c082ed1322 0x16e4c58ed315f6 0x3044846881b039d)) (q (w 0x16c4b586271696 0x1944c38977131e 0x157417687690262 0x741f2897f01d2) (w 0x1bfc4c0898b1322 0x16e2308ed315f6 0x370c3fe80fd1199 0x17d4316905d1306)))) (q (q (q (w 0x25fc074855d00b6 0x1da41f286b520be 0x8c00e86b3087e 0x261c4c089910a1e) (w 0x2bec37f89771316 0x3b4c17684611022 0x8e75184d0803b 0x10ec76990cb1891)) (q (w 0xc7405d897480b7 0xc64419884504de 0x24d44b4853920ea 0x232c303896b0b02) (w 0x19e430b8621034e 0x25dc4c98f670b4e 0x1ff44c2850f130e 0x3b4c0eb81891306))) (q (q (w 0xbf426b40618aba 0x2d44303838b1026 0x17cc475408f8722 0x14e439b88ca8127) (w 0x2564598927116a 0x25424784350285 0x222204ac8b511de 0x162c03988ed0282)) (q (w 0x10d407685c90286 0x423411e86031206 0x18404781f70c42 0x261440280811fba) (w 0x75c0498189012a 0x261c00d897f0a1e 0x3b4c429855d12ee 0x262c40885d515f6)))))) (q (q (q (q (q (w 0x6c17680451302 0x3b4c23086f9003a 0x13b45b783bc80c3 0x78c29488f11a72) (w 0x11c401289031202 0x14413b8256804b 0x24fc3b68d310d86 0x20b43d187ab0f8a)) (q (w 0x9430187370e2e 0x18c21d834308e2 0x143c0eb809300c2 0x262c4c3898112fe) (w 0x6c2ae89770df2 0x3b4c176801d008a 0xadc19d401d88c2 0x960d28ed31392))) (q (q (w 0x92022c1031485 0x3d400c40258ed2 0x1a1c189830b0c92 0xbba00cc0af07da) (w 0x85c32683d3049a 0x2b0c26f81de80a3 0x724561406183b2 0xb7c0ef40bb838e)) (q (w 0x2f3c0e98bd3163e 0x10ec37383e70976 0x7207eced309a2 0x12428c41058356) (w 0x17842388c0d0056 0x25dc7c884ff0ed6 0x1e6c7c140498876 0x6aa024c049215a)))) (q (q (q (w 0x25d44f7896b0012 0x6c4c889770cca 0x17a004ced312fe 0x260c3fe814f0082) (w 0x262c2da85510312 0xcc14d40419016 0x28c05c80af108a 0x61c0c1829f0626)) (q (w 0x191c54682ab03d6 0xce10b896b0106 0x1dbc0ab8cc7163d 0x134446781db1bd2) (w 0x18d418f826e80bf 0x1ae40a8ac300d6 0xeac13381571bd1 0x40dc852856100d6))) (q (q (w 0x1ae40a8bf5188a 0x88c07686630fa1 0xe240b7832f0c6e 0x2fd40d6805f00d6) (w 0x17e1ed87a1102a 0x1044be87870066 0x2044a689750016 0x202c4c881051062)) (q (w 0x25dc00e897f0036 0x261c4c584610df2 0xce4c28afb1da6 0x2b0a035cd8f04dd) (w 0x22c40508fb103b2 0x3b4c40a8bf501fe 0x14642a6806a8173 0x1bb41ff80d30cf6))))) (q (q (q (q (w 0x1cbc39b89830d26 0x20b4652822d0466 0xc7c268904b20ae 0x366440a80b90712) (w 0x262c23086f912ee 0x263c4c28afb130e 0xcc003897d04ba 0x1e2035c01d1da6)) (q (w 0x1ac4c88683015e 0x25d44068081129a 0x263c4c28afb1316 0x3b4c00e803304ba) (w 0x1d9c806406b92d6 0x1cbc15f87a501ea 0x1a4c3fe84210076 0x232416786f11306))) (q (q (w 0x261c09984d1222a 0x1d9c88a87a480f3 0x1dec397900d20ae 0x1a4c3fe84210076) (w 0x3294378816e8077 0x1e4087803b1306 0x2bc3438615047a 0x21ec10f8683054e)) (q (w 0x1c4be89870df2 0x2014040894d003a 0x1ac0de80051322 0x262c57d898508c2) (w 0x263c76989750016 0xab2003c03304ba 0x99c4a6896b0416 0x2045fa90690c2a)))) (q (q (q (w 0x20543b48ad320ba 0x25d44c8880f0016 0x25dc00e897f0036 0x261c4c584610df2) (w 0x3b4c00386b315f6 0x3e41fc4033820a 0x2b4c3eb8c0d05be 0x366425d80fd0ed2)) (q (w 0xee21d8ed30952 0xe141c8805112d1 0x43c2a0804880a3 0x1441aa883f107a) (w 0x19345e58bf50e2e 0x10ec00e866512d6 0x25f43fe8365129a 0x204436c89830952))) (q (q (w 0xec4c888090016 0x2bec00381050066 0x118437c898b130e 0x1264ba89771da6) (w 0x21ec10f86830031 0x20f200cc00b070a 0x18c45e5805187f2 0x3b4c25486150c56)) (q (w 0x1dac028406b8876 0x325485687c70a96 0x14676984a900d6 0x1443b6825318e1) (w 0x6443d805b0282 0xec4c888090092 0xd944a689750016 0xcc254897d0ffa))))))) (q (q (q (q (q (q (w 0x1acc08286d91306 0x25dc00e8811000e 0x261c4c584610df2 0x6aa003ced315f6) (w 0x244c289750082 0x16ac1b7830912fe 0x1be44c58afb000e 0x11847698811003a)) (q (w 0x289c00d8a38800f 0x6631e84468013 0x7638f87230575 0x2112019c3bf0309) (w 0x1cfc81b403b821a 0x51401d4041871e 0x1ff409782c50156 0xee2a886930e06))) (q (q (w 0x2892024d04b00c1 0x8d4372401f803e 0x1dd41d681de80a3 0x221410c801680d7) (w 0x2060be8a3680f3 0x2402055c6470559 0x2a9c6658dc30d9a 0x3b6347823881a7)) (q (w 0x141c30180e108d9 0x20544018fd481c3 0x369410a40f59da6 0x3e63fc86930e06) (w 0xcec1ff810f1acd 0x3e44c18235141a 0x3a43fc800712ea 0x11847698afb0dfe)))) (q (q (q (w 0xb3c0698e9e81f3 0x1bfc59f8215033e 0x261c4bb887f1da6 0x260c3fc801b1322) (w 0x3a407c83851636 0x11847698afb0dfe 0x25aa069c00710fe 0x25a4118806f0e02)) (q (w 0x2604074897501a6 0x1c23081ab05da 0x2bec37f801b1322 0x9a069c98f1da6) (w 0x13343a587f70736 0x3f643e86930e06 0x3db44be8f631ec1 0x1c43e80fd1306))) (q (q (w 0x3f67698afb0dfe 0x37a41ff84db0e41 0xd2431382c5075a 0xec4b5812f0162) (w 0x1e6434987030ffa 0x3a42d98815000e 0x34c789896908c2 0x264457d86ff130a)) (q (w 0x77a01dced30036 0x34441fa82dd05b2 0x346a07fc8151da6 0x22f431385ef1e3a) (w 0x412c07f88c500c2 0x1e6401d8983046a 0x6c4c88987000e 0x26140698afb0dfe))))) (q (q (q (q (w 0x313201dced30b66 0x1e43fe8117029e 0x41600385510b6a 0x1d14635858d0d15) (w 0xa04223824f0a62 0xc6c0d98b65031a 0x2c6d2829b05f2 0x25f43c3821912ea)) (q (w 0x12bc3498703020a 0x2bec37f84611306 0x34c418880b1da6 0x26040038885130a) (w 0x250421e41078076 0x2bec00385b500f2 0x25f42028346821b 0x1bfc0838235021a))) (q (q (w 0x26140698ed315f6 0x260a083c03b1302 0x41c184810d020a 0x202c069803b1302) (w 0x2b1a01dced3130a 0x25ac16780b10942 0x25dc0ca8931042a 0x25a43fc8551130e)) (q (w 0x4d2069c87f1d02 0x742082ce1f104a 0x414412810f21ea 0x9644ba80d31c3e) (w 0x3a4003887f0e96 0x264401d806508c2 0x2bec37f897f0036 0xc8417040d39da6)))) (q (q (q (w 0x206c4b488890d5a 0x1d1c68c8e811256 0x34ec20184090e5e 0x8d477f868f0136) (w 0x260403280d31306 0x1e640d5887f05da 0x26444c38977000e 0x3b4c57d86ff0036)) (q (w 0x34e4c7897f0076 0x3b4c37f804d1059 0x37a41638ac2809b 0x25ac0ff82ad0c2a) (w 0x1acc00d8991130e 0xfd2082c9750016 0x18e43e5854f046e 0x240409b90110bce))) (q (q (w 0x37a425981c11a36 0x189c04e8f1d119a 0x134082806b0692 0x1184789806512d2) (w 0x261c4bb80070f32 0x34c40a803b15f6 0x3b4c4bf801b1322 0xeac0bd8376813b)) (q (w 0x12f4082c639063e 0xe444a2806b188a 0x43400b8969016e 0x2744c0888500f2) (w 0xec00387990aba 0x6c4c880d3102a 0x408204eced312fe 0x4fc422810102ee)))))) (q (q (q (q (q (w 0xd441ad80f70a92 0x8cc196824f16d2 0xa0c14083230c6e 0x2d9417c81b3057a) (w 0x23241c28ae707da 0x1c3cc84610496 0x2c40a898712ee 0x1bfc7e38975101e)) (q (w 0x6c4c88afb0076 0x18d415440f79da6 0x415c67a86090bee 0x25ac03580f7105a) (w 0x22144ba800b0156 0x11547e389810432 0x118404e897d01d2 0x26444bb80070f32))) (q (q (w 0x3b4c57d86ff0036 0x20c44bf803b0d66 0xacc082409d81a6 0x25145b2883f097a) (w 0x25a405b821f0722 0x221403c810d002e 0x1bfc003879908c2 0x264440a803b15f6)) (q (w 0xc241768ed30036 0x25fc069809d0b66 0x1bc13840179da6 0xe34141896900ea) (w 0x3f44c080f90562 0x25fc37f80071022 0x2bec00b822f1da6 0x1854625403b931e)))) (q (q (q (w 0xebc450885b049e 0x25d4407896b0106 0x189c0f8873a80df 0x225444788e700de) (w 0x44418e87c90f9a 0x25dc07182e1022a 0x26c1498295130e 0x6c4c88017045e)) (q (w 0x2bec37f80e90aa2 0x1be4bf84611da6 0x25a47408b3301b1 0x6ac43f898100de) (w 0x2bec00b822f000e 0xee01d8985131e 0x3b4c01d81ab05d9 0x8843b98de88077))) (q (q (w 0x23044b581db0cf6 0x22541d38be70e82 0x93c78d883d0016 0x1cc4ba831d0642) (w 0x25c40a838f00e2 0xec09983a306f6 0x6c4c880170526 0x1bfc4c3897712fe)) (q (w 0x7da00bced315f6 0x22d42ad80750176 0x1c8446282470b92 0x187c79c804d178a) (w 0x16ac4bb84b51e26 0xee76986ff0006 0xffc12382e308d9 0x12f42fd80270552))))) (q (q (q (q (w 0xe444a28c450e5e 0x57c38a40278f32 0x564053803304c6 0x1c0c6d2802712d2) (w 0x11844c187fd0d26 0x25f42d5857f12ee 0x1bfc00b800303ae 0x1c4428ed315f6)) (q (w 0x3fc0244027901a 0x25ac4ba8027046a 0x75c01d8981130a 0x5c76986ff0006) (w 0x1c3cc898715f6 0xeac11e88c8804f 0x9c6508633075a 0xc0eb85ab130e))) (q (q (w 0x3b4c57d86ff002e 0x20e475987be804f 0x1754186843d0e5e 0x1c23088110cca) (w 0x75c4be85ab0afe 0x2bec37f80170006 0x1e3413640339da6 0x1fc809844704ca)) (q (w 0x20a40198981053a 0x1f543f287e70fd2 0x21ac43389830c2a 0xa5c43c8fdd03ba) (w 0x118440888050efa 0x25f42d5857f000e 0x2bec37f80170006 0x1cc7b540339da6)))) (q (q (q (w 0xe8c04b832100e2 0x205401385a30526 0x75c4bb80331322 0x2bec37f80170006) (w 0x2332013c9851da6 0xc2d584b5009a 0x2c7a019ced30dfe 0xf840ea80750566)) (q (w 0x12676986ff179e 0x12411a904b0bb5 0xf9c5e789010066 0x1bfc00185ab0976) (w 0x134a019c43b1da6 0x16ac31c814311be 0x23dc21d8ed30006 0x18841074049919e))) (q (q (w 0x11b4238866f0722 0x124283860301c2 0x16ac4bb88cd1172 0x12621d8ed30dfe) (w 0xba401482551855 0x20b482586030c0e 0xc2d5897709a2 0xa621d8ed30dfe)) (q (w 0x1366388f3105a5 0x1d9c3e580fb10d5 0x1be21d8c710d86 0x406c19890bb10cd) (w 0x1bc12789751012 0x21e47ee805b027e 0x1bfc00b85ab000e 0x1be0138ed315f6)))))))) (q (q (q (q (w 0xe8c07a807507c1 0xf9c5e7803301da 0x1bfc00185ab0976 0x2642019c43b1da6) (w 0x75c013803300de 0x2bec37f80170006 0x1c3cc8977130e 0x189c04c40079da6)) (q (w 0xc7c1c38336802f 0x1be610839e804f 0xb92038c6571879 0x339c06140738a5e) (w 0x2940dd823f036e 0xe940398071088e 0x15ca038c1ff197a 0x123c20840758cba))) (q (q (w 0x23340ec88f503ea 0x1fe673884480f3 0x1dd4129907f10ad 0x1da401280448133) (w 0xc6c106807e808b 0x8b4376407f8412 0x211403d80bc8137 0x14ec03f407b99ce)) (q (w 0x276301837c80ff 0x3b4a052c25b1e35 0x3c413a40a78c16 0x289c0078a248157) (w 0x3741338c108177 0x1b84569906917ea 0x205476987990ed2 0x1be228806e817b)))) (q (q (q (w 0x270451581631b05 0x762061c6f51b6a 0x8d407f8ac32096 0x64469289a70c2a) (w 0x2402069c80f02c6 0x233439e8cb51b22 0x3fc186904b03b2 0x34c4e080d9846a)) (q (w 0x3b4c06185b7102a 0x34c06c8a2a81a7 0x3b4c06185b7102a 0x329437881a28187) (w 0x20547698bf50df6 0x8b4397803c81a7 0xae201ed04b20ae 0x413477f8d3b196a))) (q (q (w 0x104825806103b2 0x18640a823501fe 0x7ac121807f0d61 0x2ed43b38de90c2a) (w 0x58c22886931ac6 0x1fe38783bf03fe 0x1a4c3828bfd0589 0x3e9c84c40d99ef2)) (q (w 0x12dc4d540dd8c5e 0xdec3e48bf481c3 0x259c6a9806881d3 0x1a676986f5046a) (w 0x3b6147882b1ea5 0x352a03dc07300f5 0x1ec0d8882b0646 0x1ee06f83c702b2)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,66527433515093),(2,60452120723882431667167285),(3,10201145397),(4,100064014835798),(5,12819292312),(7,123709488275657),(8,17114497145),(9,132506520821961),(11,572017632325525535),(12,1013432526134952140),(13,17114521721),(14,1026879545892315177),(15,532378297340670444696318517301),(17,7969952814323684827189),(18,38387564205356124308086804),(19,32439150026772),(20,170158797820749188370643596799774424375319),(22,778601281187698112552243572129967487535399312877685145632),(23,9482639881464035328158),(24,1013410529593393224),(25,21104030011616605075717032227247661097),(26,8560320691627042611333),(27,9002984003701568512133),(28,61662153550824910076723344),(29,172884213855163228478411471037672810971177),(30,69218862368699819735081013),(31,626462949731893429312716677255),(32,572025878931218477),(33,307041168601522567406644592660),(34,11602052046341595040710493572077796798102956572678),(36,11419230527675636176767000085772168125197375078441),(37,2576145825548438615441329004773407),(38,42540468350014889909100593479936188454),(39,125908377215129),(40,20771459326489643627523606853707759624),(41,3136266277243238670357),(43,3837161484503136673800),(44,4686036006804967399511),(45,5192928265382676990852058237706262),(46,11419241678048401656412894285888552034825926754308),(47,11602063196714194306019595110131083473847295746079),(48,21104030011616605001975088079519948830),(49,34155991790804699611586639),(50,38387859348754407243718697),(51,414379549934395411),(52,2535551290943972593141558484049961),(53,572025879065387039),(55,628946084029577262529404018871),(56,344401482626744989938809448742061069180981),(57,119860794826897),(58,604180029024783552079850807337),(59,9408924948467973193888),(60,95042731471642351413440089436569342232219743661834244),(61,631413802751853783536756826257),(63,40047679176680559379018935512691892349),(64,117659959001209),(65,118209782145054),(68,72541157635654984647057449),(69,1416267479901497142933625828174426104578514964),(70,7379346223155702169641),(71,190836126476337601454365192339049525082469485907353629),(72,139103322169497),(73,37783101264017017608527945),(74,14513431683513030160545463956700998303873390003700453410881577),(75,38388006927186405009727526),(76,4685941425714630090793),(77,8707894651364685938725),(78,123315045764145496264917058),(79,779209607222534277),(80,38387896287282397079478280),(82,68725651185709),(83,2576175538829649057678872885608501),(85,37389040611237853746829676863420604566),(86,117108257235078),(87,123709689569425),(88,69825498406943),(89,33248928387619565296934929),(90,12483674284),(91,10805313566),(92,95044101707482679754628566931560402406160327726407710),(93,1013420429291470932),(94,38388006967747942606610463),(96,69823436044574058253271172),(97,170629496439014888837934510503689344843193436340469788),(98,1148541614333436064),(99,4868332962466785702914012541493383),(100,9445746393866909065376),(101,9372085500763611988040),(102,4503229787093308596941964618891398),(103,14429438073),(105,2576175538829649057683819412758569),(106,262470492369517729969126883367),(107,9002984003701568602181),(108,40546139675100205505647237669665021993),(109,1393962651480716997718133169740774874278174761),(110,4686036006803960684623),(112,14647133675475050209284),(113,238715522013962260),(114,12819202207),(115,144297005627689582487645614026992335765508),(116,563012079385419817),(117,76473561164708684857049252),(118,77077913186863433467027613),(119,4058752127207767089159),(121,563003285439995957),(122,38388006895679900993626157),(127,4686036000204541780009),(129,314474250737655754643588087836),(132,8322211925),(133,76775645023141755612676297),(141,563017030140862524),(142,3099179116718851145732),(143,64986515060297305875529779),(144,9445881507353824854161),(145,7859029134062751211665),(146,9002984002601587671188),(149,8449581681490282094725),(150,6571800324508520073554724399644681),(153,562979093499682836),(155,2576175538225075449395465035399212),(157,954848892909838389),(163,87421443301508),(164,38388007003771790615396383),(165,2150158270771006118228082599100432),(166,534854476883409773871459901481),(176,4685981958661636603974),(178,1085491219684565152),(179,132506252402841),(180,8523409190178142789785),(183,14610384314609596538926),(185,959377234703130777),(188,633901471333153050184327233708),(191,623995533130310267332200071364),(192,12685000861),(196,534854476883373740126638612521),(201,74356907868126720044556438),(204,968387732828315801),(206,17046528094),(212,172884213733458865824771641027769863340104),(213,15100739708),(216,12483698833),(220,1139543212245459132),(225,8523395679382884524164),(226,118207768879236),(229,3579082729849251946527),(230,35893517074730042828872452703112724583),(235,684615321202122836),(236,3910993502291873857566),(240,42207877496407196061632697702633873449),(242,3579091737048036646929),(244,77077212143019243320066193),(247,1008893188419747873),(252,572014334193311791),(253,981902929958609095),(256,53332153114644),(257,631411082262823192958776557713),(259,8191322753160126275721),(265,8523395679932774531204),(266,139104597450926),(275,1130522268155822230),(276,140754468921580),(277,5152341173534668555024111376777366),(285,67103315912816914783772817),(286,65965048913993410984572846021766619167),(288,71335220521904399715983500),(289,999917328065290387),(292,774709854475821097),(296,950370032562618505),(303,1153045214564884633),(304,572025879736918108),(309,8523364153085176357047),(310,631423173033954123608812273836),(316,633902075796035834801705967775),(317,9335020892328396513439),(322,1040457422434017446),(323,11601929382714764521203212286106612312276927528992),(324,6973585418524357132424),(325,454911946580729861),(326,4464616519029595217992),(328,67103315993873461336522897),(331,9408924972111030304968),(332,8523364153085175996551),(336,1135023664799686749),(343,4686017992406457950253),(346,4665503919507254166299490624127039),(352,954846692007223385),(354,604184865318429929678664278057),(356,42374233824928107588526312884099522601),(357,67792919959788530404880604557258276886),(360,9408699753092166615185),(361,31133418946813199529615398),(362,31435318328795581733175303),(365,77077913177840839438868628),(367,468430990793498671),(369,69827377635407),(371,17614360282423148863547570844007194628),(373,1085484618386014280),(374,123153423212617),(376,572024230469443663),(378,1013393487163162696),(386,59544651532860622279213129),(390,534854476883351222128501760041),(395,8523368657784918974599),(403,8043753310768690602117),(420,572025878662856735),(421,65289853040595266313822249),(422,69521130735124712574877718),(423,1031443076219084933),(433,65289410570969868984828037),(434,5030641765659958136233992359583761),(445,562979093835259945),(447,139102583947446),(449,75564874335441879278280861),(457,1031448024424554697),(465,38388006927186405009727496),(474,12818825246),(475,1135023666544517213),(488,495453140528439334),(503,262470492258846274375459053589),(504,954863187030450269),(506,4464566958540355608614),(507,4612122917624927748127),(509,1144052856031903836),(510,963886880704634976),(519,11953868503918762827780),(521,90552633032895921610238892869950751911388113319206918),(524,8301998720051278184569),(532,37783470270965980770877486),(536,1026937276964839556),(547,14631420108),(551,4612231016111485452324),(559,8744729581171271843976),(574,572025878663061566),(584,76774685463614573895155744),(585,2576175538527417607280464620920876),(592,2150175606465101724096830399414301),(594,309519165997544756919495245870),(595,544997683157966889),(597,7969961827575153287321),(601,4612235510914550005837),(602,572025878663061551),(607,7933032307332046069895),(611,77380661380305078804144288),(616,68723436593172),(620,4990062091780926416209698141634601),(624,846763051877277829),(626,4464598510126361813012),(627,2271892336428547960621492194058247),(632,963886880704634984),(646,4612122915974922108945),(651,4612122917624928198736),(655,123709689569481),(656,959366786456518728),(658,563009333559205917),(660,2150183033198864486649485104529412),(662,8523364146484884848772),(682,20605184127606238906142329319758987284),(684,508963389318750249),(701,77379554494590914330362015),(705,8449568162992536068132),(708,9482347116148684890245),(715,999917878962077846),(739,7933005263191407755399),(744,4464548961736313774100),(745,1013428677306998929),(750,8523364150336397279385),(754,3579091739247529680913),(770,40878426359450087458611458900663386260),(774,345764107699067652617572124364116537278601),(795,14647097636781151133702),(796,33853944789819433645621292),(800,8191322759758404116637),(822,2656506796896321347588),(850,4464548966684317442077),(854,4686022491058282971183),(855,4665503919507254166315983365726358),(859,36573732722541318520512541),(862,9150666052579048063017),(876,4612194981816908029993),(877,37782769240641937972109348),(878,4169459609948582707241),(881,37782769240639186508480532),(882,20771459326489643627523600256302448648),(888,37783101295547710209122345),(905,628946084029577262529404018841),(908,9150634525732254580777),(912,33854018585804027250196524),(946,77380661380305078602809497),(955,13503521126143398363182),(971,314474553374939047716318625823),(979,4612194982366663966756),(1017,68726725288027),(1023,1135007172124975157),(1058,9798992004),(1077,1153061708313116862),(1095,1787965337157812228),(1097,1751958533056086060),(1104,968374537145335967),(1106,1013428126947205273),(1111,70126147083293487807922309),(1122,1769972931565568044),(1124,1783483730447679532),(1125,14499618272979467206722),(1126,1819512527466643500),(1127,1842030525603495980),(1132,563003283292266516),(1133,37480611392548597035008028),(1144,3252549),(1153,14610298737421724516418),(1159,3318097),(1162,534850851397385166723711402130),(1163,31435318328795583880921095),(1193,623995533130310267332200112324),(1203,4612140932571314167849),(1206,15089819494550180372486),(1211,67),(1212,77380587593325485431103688),(1228,9076784491345179041942),(1240,8523409190731657134287),(1241,539028040540329225041730897541738329587716),(1261,1031443076219510932),(1273,3984965149812410720297),(1286,3837377668281373466665),(1296,69823325301027326650556453),(1313,2150098844208105591415721020260358),(1356,7969930299079091871753),(1367,42205057904710582898690752846672527432),(1372,3800466180030908219465),(1373,1008923976489967705),(1374,3579064714901120999494),(1377,69827377741886),(1378,544987237797502998),(1379,4685909894469521760285),(1385,572025879736934462),(1386,1144037465621373086),(1395,9445818437715709108369),(1405,40),(1412,88859885123836129285840932),(1413,8191327264457543114887),(1414,977381184965869640),(1419,1040455223679312073),(1423,262470492037476332793191841836),(1429,122407650373614628820762655),(1432,8560262140434176327816),(1434,139104395829405),(1443,8892267476372868399240),(1444,8523395679932775022742),(1448,563017030140600349),(1452,1085491219751608480),(1460,2150190453584585897409895756611588),(1466,9335097462319832735945),(1471,3579064713801609158685),(1473,1153025970023956541),(1475,1080989267109322861),(1476,572010484829167686),(1482,139100905979932),(1491,11953868503918762827785),(1496,68725651431484),(1502,132506252288153),(1517,69827377741871),(1535,9002984003701568995476),(1537,4612122919274195181597),(1543,72845455265533977341075592),(1544,572024230469492830),(1551,9076770979995400183955),(1552,972895730301067411),(1558,9408884439714383716527),(1602,1080947483116707881),(1615,454896551270432809),(1618,4612194980714644938793),(1630,1139531116677685405),(1633,100066362884112),(1656,572019281996062790),(1666,1010196855527141268650463993922),(1678,3984965149810598518789),(1679,1040453574143418569),(1693,486445391383175204),(1704,141299458998384),(1713,1071983720276877513),(1729,1040449725718405270),(1734,100067437314064),(1744,1139531116745236676),(1748,7969961829224622252167),(1754,1035953266741813289),(1758,77380587633871627650302125),(1770,68726725247067),(1771,574473094970082794893887996036),(1772,72846340893919642727358599),(1780,69827377872990),(1781,7564011834922329342097),(1807,1153060609606951141),(1818,4169450606599229276177),(1821,572019281996005438),(1827,9076770979996407218326),(1832,2150098844208105591414070947512326),(1842,4169401061505165942801),(1868,77380661308242536426627217),(1874,7969952814319322701874),(1876,1139528917520589001),(1878,1139528917520195737),(1879,9482599315528928624776),(1884,4381525409328206670678544033579140),(1897,120),(1899,1040449724912705683),(1901,67405584369311056089612424),(1905,65289853509024612403519621),(1919,463926291520200745),(1927,139104396083357),(1929,572025878662783005),(1933,563017029805056045),(1934,3579091737048036663313),(1938,4685981954812338757649),(1941,1031442526463664276),(1948,572025879535558743),(1967,8523364151435908554902),(1971,4464621025928227135520),(1980,1040457422299799716),(1982,4058752127208774099017),(1985,40545774391147199097533208290486984774),(1989,1085491219550249117),(1991,279808000370424893023302664236),(1995,4612235505966143651917),(2007,9445872513900345131069),(2009,40546159957512831582515614891845533829),(2020,2656412220204165152772),(2022,68725181423645),(2027,7268503610982702424105),(2032,454892702778335252),(2038,4686017978111397322825),(2045,117111478493317),(2056,69827377856604),(2080,4685909894469522219088),(2085,68723436593188),(2086,572024229798355023),(2087,819740899793084437),(2089,1139548161054703773),(2094,572025879736934494),(2096,8275502925988131246486228056948781),(2108,7268863929742976516229),(2112,4685981958661636603942),(2118,4169401061505434845257),(2124,4686035993059998187599),(2125,9445746396066468855967),(2134,33249297426092078463115337),(2156,52),(2177,15033639008),(2184,2064508),(2186,14610330271413866733609),(2195,13423026248),(2197,1966192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570154 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x37e00382f51da5 0x3b4c00d80cb12e9 0x332078c98f000e 0xc2066c18302b6) (w 0x37a018ced3000e 0x75a06fc9810f32 0x159427240f78212 0x25dc39880a704c2)) (q (w 0x29e7698afb130e 0x26140e680bd12d5 0x2c053898300de 0x1c4bd8987102a) (w 0x264457d86fb0f32 0xc40d58ed30036 0x2604007897d0b76 0x3e4ba800712f6))) (q (q (w 0x147c3fe841b01b1 0x262c0a689830726 0x3dc57d85c301be 0x3b4c007841912fe) (w 0xc64c0800712f6 0x7640508a9905bd 0x261c40a80bd15a6 0xe4c28f80e90df6)) (q (w 0x5344c1841b0046 0x25fc07b80df1316 0x3c20c85c315f6 0x2604003897b1da6) (w 0x2ca037c031130a 0x12947c785050882 0x20f425e85fb1656 0xc44c28977107e)))) (q (q (q (w 0xe4410f894d016e 0x2644062821912d2 0x8c4c388cd00de 0x170c0a689830836) (w 0x2604003897b0832 0x3dc06f898b01d2 0x3b4c57d800f12fe 0x3a943e487cd0ab2)) (q (w 0x31410c89690722 0x260c20d806f1322 0x170c06f898b029a 0x10644bf80f715f6) (w 0x25ec4c08ed3001e 0x3e0188985000e 0x2c2417185e5060d 0x22f444988d10e42))) (q (q (w 0x412c02080ff118a 0x189c6f48987046a 0x3b4c57d86f5001e 0x93c0ae811e8063) (w 0xac13f88451fc2 0x3bfc2078ba70042 0x1cf441c86270062 0xd2c1868da90186)) (q (w 0x25dc2ae85b70aa2 0x3c789800712f6 0x261c07f88cf11ee 0x1bd402082352096) (w 0x6c4c88afb1306 0x1e5c03040219da6 0x261c4bb802112fa 0x260c00d8991001e))))) (q (q (q (q (w 0x25fc4ba8ed315f6 0x6c00380ca8043 0x25fc01080f08057 0x9fc0fc84e68043) (w 0x4640738b6904fa 0x1ba4826808b0666 0x46c079898712ee 0x17fc03380a5102a)) (q (w 0x25fc00d899115f6 0x4c4be800f0582 0x262c003897b0042 0x1fc4ba40679da6) (w 0x25a44b58067130a 0x261c4bb8f130f2e 0x25ec010801312fa 0x2644007898b000e))) (q (q (w 0x4e769897f0036 0x263c769802b12fd 0x1b6a009c9750026 0x124c0d480310f96) (w 0x184034838f046a 0x1bd40018977130e 0x16a430f84b3000e 0x3dc40a800f15f6)) (q (w 0x1242010ced30026 0x4b409b86e503e6 0x5bc0de88f10042 0x214c25a8f3900c2) (w 0x412c2bf898712ee 0xc034838f046a 0x2bec00785a90dea 0x3b4c00980f7000e)))) (q (q (q (w 0x140c1f789f28043 0x19cc33b88390dc6 0x18840f9850d07ee 0x3b4573896b129a) (w 0x2c010899110f2 0xe1411a898b130e 0xc034839112d2 0x2bec00785a90dea)) (q (w 0x3b4c00980f7000e 0x3e5c557402192ea 0x187c40a86e92132 0x264414680030a8a) (w 0x84175801112fa 0x262c00980f70b52 0x3c7698afb000e 0x81c45788448007))) (q (q (w 0x9a427a80890486 0xa14085876709d6 0x25ec22887051ac6 0x6c3cc800f000e) (w 0x2bec76980030df6 0x46c0d88b828027 0x7f411d897d0546 0x1854044896b0c82)) (q (w 0x26146088769017a 0x1c4bd800b0026 0x1e644088831110e 0x34c4c188150cca) (w 0x3c4c4b4898712ee 0x3c57d80030df6 0x25d4769801b1322 0x198401b8eda8043)))))) (q (q (q (q (q (w 0x9ec61080c11b42 0x15443fc826b1a3e 0x2282015c4510b6e 0x1d9c12786d50fda) (w 0x1c4642808907ea 0x203c37d896b0106 0x25f435b896908a2 0x263c015800b15f6)) (q (w 0x1e64769801b0042 0x25ec00786650006 0x1e6c0e54031800e 0x1f342b388570d3e) (w 0x283464f833b0f92 0x8d400786270096 0x3b4c00186fb12ee 0x19b4141403795f6))) (q (q (w 0x1554180811307ea 0x3c941d6803711b6 0xc431380b10096 0x25f416086b70516) (w 0x25ec4c389770056 0x26440078665000e 0x3b4c00186fb0036 0x2bec11a8021131e)) (q (w 0x368403984828057 0x40c17340318b6e 0xb0435b828b006f 0x10cc044803112fa) (w 0x1da42ac86c107fe 0x1a3c1578eff19e2 0x260c01589850d7a 0x25ec4c389771022)))) (q (q (q (w 0x26443cc800f000e 0x3b4c00186fb0036 0xae010898f15f6 0x307c0398ee31089) (w 0x106c6d0803f03f6 0xc62db8ea91e56 0x18045bf80ef0825 0x25f434b898712ee)) (q (w 0x1da404480310582 0x26443cc8013130a 0x2bec00186fb0036 0x844c7880f0056) (w 0x3c003897b12fe 0x2c038403f9da6 0x224018896b0106 0x3c00989850ed2))) (q (q (w 0x1bec00d89910f32 0xac57d8ed30006 0x25ec010898f101e 0x445402b404b800e) (w 0x46431b8fc916d2 0x420412a80450226 0x12c31380b1002e 0xc44be803f12d2)) (q (w 0x26143b4808901a2 0x25dc407802b0026 0x3c003897b130e 0x1bec00d89910f32) (w 0x263c57d8ed30006 0x4e4ba897f0042 0x27426c879d2081 0x3ce44c188cf0ece))))) (q (q (q (q (w 0x25dc06980dd096a 0x3a400785a9130e 0x1c4bd8a212096 0xc37d84a712fa) (w 0x3b4c00980f715f6 0x139468e80e08043 0x1e9c378844f02de 0x261c0038ca50e62)) (q (w 0x1bec00984a701ee 0xae57d8ed30006 0x16141c1862112d5 0x150c4b484330732) (w 0x2d42c18525090e 0xb24397803504da 0x1a9c1628953048a 0x1ff47bc8c2d02fe))) (q (q (w 0x260c38286930836 0x288401089910056 0x1e64003897b101a 0x25f4418800f0b52) (w 0x2c57d8003094e 0x86769801301ee 0x23c40b873700b9 0x236429281150222)) (q (w 0x25dc1c8860716a2 0x202400585a9130e 0x844c280591322 0x2bec76986fb01ee) (w 0x2e0098003001e 0x3dc268810f0079 0x4c253897d0836 0x25ec57d8ed30006)))) (q (q (q (w 0x145c252402b800e 0x22428a8e350eda 0x1e644bb8c85129a 0x25ac0fe807a8063) (w 0x129c4be800712f6 0x2c4b480591322 0x1b644c1802b0062 0x16a4010898500c6)) (q (w 0xc37d801301ee 0x2e7698afb001e 0xb2c2a581bf0bcd 0x188433988cf163e) (w 0x2c7c04e8dd48063 0x1e8c17e850b119e 0x3a44c389770f4a 0xac00785a900c6))) (q (q (w 0xc37d86d91306 0x2bec769801301ee 0x20ec682866e806b 0xd43b688cf013a) (w 0x18c074898712ee 0x1b644c1802b0b52 0xc37d8021130a 0x188457d8ed301ee)) (q (w 0xd600780130016 0x233c214809d0061 0x26c13e40318e6e 0xbf42ac82530d1a) (w 0x2c01a872f0062 0x18c4c1841b0056 0x25dc01089850db2 0x16a4003897b130e))))))) (q (q (q (q (q (q (w 0x3a4253897d001e 0x4c07b80030df6 0xe4ba8ed315f6 0x28da003c21d02c9) (w 0x15ec12f400b8122 0x3e10e888516b2 0x4e2dc85511691 0x1e5c10080531589)) (q (w 0x444430f89771da6 0xdfc5128b89145e 0x5440cc81928043 0x1884601402b8b82) (w 0xc76991031576 0xd61ab80028063 0x1aa201ec0850a59 0x6dc01c872f0586))) (q (q (w 0x290c09b83852022 0x25dc6f484d10266 0xe940dc403995f6 0x171c0878039146e) (w 0x37640ce80470422 0x6c57d80990e1e 0x114c0aa85970c2a 0xe676980030b82)) (q (w 0x3abc33a8e1f0541 0xfe001813b03de 0xfc06780391459 0x13c30a8ad5044e) (w 0x1f7c3e984fb1bb2 0x13a433085eb0456 0x6c03e870f0916 0x114c0aa85971da6)))) (q (q (q (w 0x245201cc0030b82 0x10c4cd81ed021e 0x1f2435285af050e 0x38ec4dc8a250d76) (w 0x420404c905d1822 0x542bf897702c2 0x5542cb8615033a 0x2bec00185c108a6)) (q (w 0x11848958ed30036 0x28b4769857f0012 0xc514804f0072 0xea45c18a428073) (w 0x3c3c51b8ac30266 0x12143da87b70f62 0x43c0948dd70862 0x344bb82110b8e))) (q (q (w 0x67456a807d008e 0x114c0aa85970c2a 0x6c57d80030b82 0x15da01fc0391da6) (w 0x10e2a880030b82 0x1cbc51b8d511f5d 0x8d469d8f131ca2 0x2bec4bb8a2b1336)) (q (w 0x391c3e98043021e 0x67411380471452 0x6c57d80990072 0x114c0aa85970c2a) (w 0x10e76980030b82 0x8ac33a82290541 0x3abc0f684fb0f62 0x4ec75c8485097e))))) (q (q (q (q (w 0xfc0218dd70862 0x5457d8a290132 0x2b5430a807d001a 0x170422981550b2e) (w 0xe4769801b0006 0x3b4c2bf80090f32 0x3bfc5154015945a 0xffc516803f95f6)) (q (w 0xe400a86bd0912 0x1704408807d08a6 0x567698afb0006 0x52451b8b950371) (w 0x3b4c4bb89b9144a 0xe60cd8003009e 0x28944cd86270d49 0xc02780391372))) (q (q (w 0x5cc00140399da6 0x5247878a368087 0x26e44bb8043144a 0x2ffa021c72f1da6) (w 0x28dc51287f9015a 0x10c4cd8f130d6e 0x8d477f8d3b07fe 0xc2e080391456)) (q (w 0x2da201cced315f6 0x464089896d20c2 0x2f44bb86a5008a 0x1543b4801715f6) (w 0x304440d908102c2 0xfa00bced30c4e 0x2b402787f901ae 0x2f451b8017144a)))) (q (q (q (w 0x44ac51789b90162 0x2400185c10072 0x545168ed30afe 0x358c21840159452) (w 0x8ac56a84f5097e 0x340aa82990426 0x36228880b0b82 0x5e38490790911)) (q (w 0x44ac73284e112ad 0x2e541088127002e 0x5243528a371336 0x28a451286270b5e) (w 0x3fec22889771372 0x3401e8ed7108a 0x3b4c00d85c1002a 0x3b4c2bf80090006))) (q (q (w 0x5e0018bbd002b 0x28bc4dc80bd1459 0x24451b80172256 0x15fc0048003002a) (w 0x2e1c7eb40399da6 0x5c38985dd1456 0x6c00185c10016 0x2c5c28f8ed315f6)) (q (w 0xc1ab80150072 0x543748a2c802b 0x28aa00bced315f6 0x211401e8489083e) (w 0x5c76b8451001a 0x1b5c00185c10036 0x3b4c57d80150dea 0x221429b80c8801b)))))) (q (q (q (q (q (w 0xd40064017843a 0x5437d912b002e 0x367698afb0006 0x66465e8b35088d) (w 0x9e200ac003001a 0x21140c781e707ba 0x1f7c3288fb31616 0x1c3c01584470fa6)) (q (w 0x3b4c00d8afb03c2 0x66410281510b82 0x111a00bc003001a 0x1adc5128da11d52) (w 0x2bec76980151336 0xc00681990b82 0x540308a36802b 0x28ac5168eff07fe))) (q (q (w 0x1e6400681bd12ee 0x28a457d8017003a 0x2dd40548240802b 0x3ac3f282270492) (w 0x111c3ab8417109e 0x2bec1d28363197a 0x66410281510b82 0x763fb8003001a)) (q (w 0x154429087f900e9 0xc2e0846115f6 0x435680788073 0x9c2b787c70f96) (w 0x413c2e88413004a 0x1a5c00e899b07e2 0x340de857f12ee 0x11848958769145e)))) (q (q (q (w 0x2bec01c8a250b5e 0x156401b40019da6 0xabc20686b707a2 0x45158eff0d1e) (w 0x25dc51b8039144a 0x1da45178ed315f6 0x3344224001a256 0x18541b18b0b0522)) (q (w 0x4789905d1336 0x548958a2d1452 0x3410281510b82 0x3b4c2bf80090006) (w 0x266c82983b68003 0x28942d78b7f0ad6 0x5d422f810f1452 0x89c3ec854304a2))) (q (q (w 0x11447af8d830056 0x1704000880b1dae 0xc006820502a2 0x191c05540019da6) (w 0x2c7e680ba8013 0x445280091336 0x8140a885c10afe 0x36d2000c003001a)) (q (w 0x2bec37d912b002e 0x94459840099da6 0x3b5c2288f5f0056 0x170436b80091016) (w 0x26001800d02a2 0xc00483570001 0x15dc08780e28003 0x1fe44cd8ac70942))))) (q (q (q (q (w 0xc4bb85511d5a 0x3b4c00d8a3915f6 0x7c7694009945e 0x16e4004400d8002) (w 0x189c0588099001a 0x28dc1768a2900ca 0x28e457d80030016 0x45118ed30036)) (q (w 0xfea004c9b9145a 0xe8c02881370c72 0x28bc05e883112ee 0x37a4516806b0162) (w 0x26e431384b31e3a 0x28e4004881515f6 0x288c76985b30036 0x1c640bc40158002))) (q (q (w 0x7140958589013e 0x363400a806d02ea 0x844094876712ae 0x189c4cd8de91e3a) (w 0x20440018f130b66 0x28cc41880011446 0x6c51c8009017a 0x28bc4dc8ed315f6)) (q (w 0x1c5144015945a 0x2f45198003002a 0x3b4c00d8a390012 0x1e5168a2f1372) (w 0xc00681671451 0x542dc8006802b 0x26e400480bd1466 0x3b4c00d8a390006)))) (q (q (q (w 0x36f2003ca2d145e 0x16641eb80e50fba 0x303a004c87f0d5e 0x15dc10a853502e2) (w 0x195c0f2844712ae 0x21fc4bc80090c2a 0x8140a880011446 0x3ab44cd87f90aa2)) (q (w 0xc145ff40098006 0x255c06380ad02ea 0x1da436e82f90606 0x3ab43fc80091466) (w 0x28dc1768a29001a 0x6c51c8afb0016 0x28b40008a231da6 0xc003820502a2))) (q (q (w 0x18143e985768013 0x28e4789899b0252 0x5440008ed30036 0x240018007040a) (w 0x2b4c51940178aa2 0x1a1435788850752 0x400b8a290c8e 0x28b4769801b1472)) (q (w 0xc003820502a2 0xad456940178012 0x545148a330c8e 0x40048017001a) (w 0x28b4769801b1472 0xc003820502a2 0x16e40068a28800f 0x1e00180070b7e)))))))) (q (q (q (q (q (q (w 0x2b4009860d02e9 0x262dc8551062e 0xc9c42281230119 0x5e22b84aa8027) (w 0x1fe418b80ad0aed 0x28a400685b90aa2 0x1c001800b146e 0x28cc1c28ae68017)) (q (w 0x28ac2c4814d0696 0x4a400481c50256 0x266c1d489571986 0xd243138f1d0b72) (w 0x19940068f130b66 0x28e40038afb0006 0x45118ed30036 0x52004c9b90016))) (q (q (w 0x56001821d02ca 0x4ac4ed80190385 0xc5c4d88a2b015a 0x1c57d85510312) (w 0x28cc00185bf0016 0x16c402f4019802a 0x545198019144a 0x25dc4dc80091452)) (q (w 0x28e400386b315f6 0x288c5178ed30036 0x5d2004c00b0002 0x5c18b81290026) (w 0x16e42a8899b1332 0x2bec000800d1e26 0x6c51c80071016 0x8140a8800b1da6)))) (q (q (q (w 0x266a006c0030012 0x6451281691f9a 0x2c004800d1452 0xc1ab8003000e) (w 0x1c37f9126800f 0x3b4c57d80030002 0x1e2e2800e8003 0x2676980010101)) (q (w 0xc8420482d50239 0x327c506833b0f9e 0x1d92005cafb046a 0x4a44ed400d898e) (w 0x25dc44789b2801f 0x3c6c2f980d48027 0xcc01d80f5012e 0x12d440a8afb12ee))) (q (q (w 0xb8c0f9851a802b 0x23340e58491121e 0x1848258839037a 0x8d40348041061a) (w 0x12cc00a8521161a 0x2aec25a847d0c3e 0x2bec00189772206 0x289c517855d1da6)) (q (w 0x2440a88530002 0xdec3e78fec802b 0x8f449b88c90eee 0x2f6c4bb85ab0066) (w 0x2bec56183ab1bd2 0x1ffc1a540179da6 0x5c51185211f16 0x97c00386151372))))) (q (q (q (q (w 0xc00a85c5110a 0x28bc004883115f6 0x1e5198001144e 0xa43e7837b0091) (w 0xd3455c82d305ba 0x28bc0048afb215a 0x3b4c55d9103144e 0x414b8a2d0a42)) (q (w 0x28ac02780071472 0xdea00aca330006 0x1d9c0248f7d0f9a 0x16c43582530052) (w 0x185431083b5009a 0x13c14b8a2d002a 0x2457d8a2b0a42 0x28e443c8a27145e))) (q (q (w 0xc8818a33000e 0x560008ed31576 0x21c03b80a3168d 0x13ec0f989571b1a) (w 0x26e4310866f0ce6 0x20e4108812905b6 0x1a418683850ffe 0x157457d8a23161a)) (q (w 0x28cc51380091062 0xc88180071472 0x540008ed31576 0xe1416883ec802f) (w 0x15744cd800b0252 0x1c51c8879144e 0x363400b8abb1466 0x5400189570436)))) (q (q (q (w 0x3c740188ed30002 0x440c51380090c42 0x47698abb0006 0x4a416d4019802e) (w 0xc10283850ffe 0x2c30389668037 0x5c00c89b90036 0xc8818abb002a)) (q (w 0x20c42ae8ed315f6 0x28cc0008a270012 0x32005c0071472 0x21e4005821d0b8a) (w 0xc51980071472 0x10d411e8902800f 0x42343018f830876 0x14843fe850f0126))) (q (q (w 0x28bc57d89771456 0x18847698abb000e 0xc44cd81292206 0xc0008a270012) (w 0x2c3411e816e8017 0x53436c8ca50de2 0x157457d86210016 0x1c5138a2f0012)) (q (w 0x3b4c55d80032206 0x52c016400b8002 0x187c02c82f10966 0x25dc40a8f13096a) (w 0x3657d809301d2 0x22d404a80631195 0x3d9c301860703ee 0x143c57d8977211a)))))) (q (q (q (q (w 0x51a00aced30126 0xc0078203069e 0x4c2948916801f 0x44408a8bb10e6e) (w 0x1ffc46c86070a4a 0x24c41889771336 0xd9400680150c3a 0x2c2908a2b0ffa)) (q (w 0x2451780071576 0x3b4c57d88110aba 0x451380032206 0x37ac0b682028027) (w 0x5e0018129040a 0x7ac0d7816b0511 0x5c0c080bf03d2 0x5430a8013001e))) (q (q (w 0x255c0068a39076a 0x28ac29087fd06ca 0x242ae8afb1022 0x440c0038a27145e) (w 0x8140008ed31576 0x2e001800b1372 0x36c3e58abd163d 0x1fcc34f8403106e)) (q (w 0x1e9c227904b161a 0x53465287310de2 0x440c55d800b046a 0x28bc2ae800312ee) (w 0x2400380e9144e 0x2e7698afb0002 0x1401781211471 0x8740008a271da6)))) (q (q (q (w 0x492002c0030b8a 0x8c08784210ba6 0x1ff400185c509a2 0x3a6484d80ae801b) (w 0x3405c8a3910f6 0xd944ab8005037a 0x148402787fd0b56 0x8742e281891456)) (q (w 0x28bc51380070016 0xc4bb855d0012 0x3b4c57d80011022 0xd5c0008ed309e2) (w 0xd5c29040058006 0x3b4c00186f50dfe 0x289a001c00515f6 0xc01040058002))) (q (w 0x4451c80050002 0x41fe8ed30006 0x436401a8ed30006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h58 h59 h64 h92 h96 h110 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570154 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z2982 121),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z807,Z4030,Z807,Z807⟩,Z1723,Z2342⟩,⟨⟨Z178,(R u96 Z3306 96),Z178,Z178⟩,⟨(R (R Z1014 u28 28) u148 148),Z4135,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,Z1853,(R Z2482 u110 110)⟩,⟨⟨(R Z429 u137 137),Z3663,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1195,Z2019,Z2670⟩,⟨⟨(R Z643 u5 5),(R Z3931 u12 12),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1493 85),Z2181,Z2839⟩⟩,⟨⟨⟨Z35,Z3129,Z35,Z35⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4052 u27 27),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1755,Z2389⟩,⟨⟨Z286,Z3384,Z286,Z286⟩,⟨(R u85 Z1061 85),Z4153,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 Z1894 101),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z489,Z3767,Z489,Z489⟩,(R u57 Z1245 57),Z2043,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z684,Z3950,Z684,Z684⟩,(R u96 Z1540 96),Z2223,Z2875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3183 u58 58) u190 190),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z925,Z4085,Z925,Z925⟩,Z1782,Z2412⟩,⟨⟨Z335,Z3505,Z335,Z335⟩,(R u85 Z1107 85),(R Z1931 u166 166),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z525,Z3865,Z525,Z525⟩,Z1339,Z2060,Z2773⟩,⟨⟨Z727,Z3973,Z727,Z727⟩,(R u96 Z1586 96),Z2258,Z2910⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3247,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z972,Z4111,Z972,Z972⟩,Z1818,Z2432⟩,⟨⟨(R Z375 u136 136),Z3608,(R Z375 u136 136),(R Z375 u136 136)⟩,(R Z1154 u151 151),(R u37 Z1973 37),Z2652⟩,⟨⟨Z556,Z3912,Z556,Z556⟩,(R u96 (R u92 Z1437 92) 96),Z2124,Z2802⟩,⟨⟨Z765,Z4007,Z765,Z765⟩,(R u96 (R u92 Z1644 92) 96),(R u37 Z2287 37),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3038 121),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u96 Z811 96),(R Z4034 u27 27),(R u96 Z811 96),(R u96 Z811 96)⟩,Z1728,Z2346⟩,⟨⟨Z187,Z3317,Z187,Z187⟩,⟨Z1021,Z4140,Z1021,Z1021⟩,Z1868,Z2486⟩,⟨⟨(R u65 Z443 65),Z3670,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,Z2023,Z2679⟩,⟨⟨Z650,(R Z3935 u12 12),Z650,Z650⟩,Z1507,(R (R Z2194 u59 59) u171 171),Z2849⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3143 121),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4056 u27 27),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1759,Z2394⟩,⟨⟨Z293,Z3424,Z293,Z293⟩,⟨(R u85 Z1069 85),Z4158,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1901 101),Z2589⟩,⟨⟨Z498,Z3794,Z498,Z498⟩,Z1282,Z2047,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z692 u142 142),Z3954,(R Z692 u142 142),(R Z692 u142 142)⟩,Z1553,Z2229,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3206,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z930,Z4090,Z930,Z930⟩,Z1791,Z2416⟩,⟨⟨Z346,Z3521,Z346,Z346⟩,(R u85 Z1111 85),(R u101 Z1937 101),Z2639⟩,⟨⟨Z541,Z3871,Z541,Z541⟩,(R u92 Z1374 92),(R u57 Z2074 57),Z2778⟩,⟨⟨Z731,Z3980,Z731,Z731⟩,Z1591,Z2264,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3260,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z982,Z4118,Z982,Z982⟩,Z1825,Z2439⟩,⟨⟨Z382,Z3612,Z382,Z382⟩,(R u85 Z1159 85),(R u101 Z1986 101),Z2656⟩,⟨⟨(R u92 Z594 92),(R Z3918 u12 12),(R u92 Z594 92),(R u92 Z594 92)⟩,(R u21 Z1449 21),(R (R Z2138 u58 58) u170 170),Z2811⟩,⟨⟨Z774,Z4014,Z774,Z774⟩,(R u96 (R u92 Z1650 92) 96),(R u101 Z2313 101),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z815 96),Z4041,(R u96 Z815 96),(R u96 Z815 96)⟩,Z1735,Z2353⟩,⟨⟨Z192,Z3322,Z192,Z192⟩,⟨Z1038,Z4144,Z1038,Z1038⟩,(R u37 Z1875 37),Z2511⟩,⟨⟨Z465,Z3696,Z465,Z465⟩,Z1221,Z2029,Z2686⟩,⟨⟨Z660,(R Z3939 u12 12),Z660,Z660⟩,Z1519,Z2205,Z2853⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3158,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z896,(R Z4060 u27 27),Z896,Z896⟩,Z1763,Z2400⟩,⟨⟨Z308,Z3449,Z308,Z308⟩,⟨(R u21 Z1078 21),Z4163,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u37 Z1907 37),Z2593⟩,⟨⟨Z504,Z3817,Z504,Z504⟩,Z1296,Z2051,Z2764⟩,⟨⟨Z718,Z3960,Z718,Z718⟩,(R (R Z1575 u27 27) u32 32),Z2237,Z2897⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3210 u110 110),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z942,Z4100,Z942,Z942⟩,Z1799,Z2421⟩,⟨⟨Z353,Z3545,Z353,Z353⟩,(R u21 Z1130 21),Z1958,Z2644⟩,⟨⟨Z545,Z3897,Z545,Z545⟩,Z1393,(R u121 Z2093 121),Z2793⟩,⟨⟨Z741,(R Z3986 u27 27),Z741,Z741⟩,Z1597,Z2272,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩⟩,⟨⟨⟨Z151,Z3292,Z151,Z151⟩,⟨Z989,Z4124,Z989,Z989⟩,(R Z1843 u164 164),(R Z2457 u176 176)⟩,⟨⟨Z403,Z3635,Z403,Z403⟩,(R u85 Z1169 85),(R u101 Z1996 101),Z2660⟩,⟨⟨(R u92 Z605 92),(R Z3922 u12 12),(R u92 Z605 92),(R u92 Z605 92)⟩,(R u21 Z1461 21),Z2147,Z2815⟩,⟨⟨Z781,Z4020,Z781,Z781⟩,(R u37 (R u1 Z1672 1) 37),Z2330,(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3112 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z819 96),Z4046,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1751,Z2385⟩,⟨⟨Z264,Z3328,Z264,Z264⟩,⟨(R u21 Z1052 21),Z4148,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u101 Z1889 101),Z2547⟩,⟨⟨Z479,Z3752,Z479,Z479⟩,(R u96 Z1226 96),Z2033,Z2697⟩,⟨⟨(R Z670 u69 69),Z3944,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1529 96),Z2219,Z2859⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3178,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z901,(R Z4064 u27 27),Z901,Z901⟩,Z1772,Z2406⟩,⟨⟨Z331,Z3473,Z331,Z331⟩,(R u21 Z1085 21),(R u37 Z1911 37),Z2606⟩,⟨⟨Z509,Z3823,Z509,Z509⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2055,Z2768⟩,⟨⟨(R Z722 u110 110),(R Z3965 u27 27),(R Z722 u110 110),(R Z722 u110 110)⟩,(R u96 Z1582 96),Z2253,Z2906⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z962 u27 27),Z4106,(R Z962 u27 27),(R Z962 u27 27)⟩,Z1811,Z2427⟩,⟨⟨Z364,Z3601,Z364,Z364⟩,(R u21 Z1140 21),(R u37 Z1969 37),Z2648⟩,⟨⟨Z550,Z3906,Z550,Z550⟩,(R u96 (R u92 Z1427 92) 96),(R u121 Z2106 121),Z2797⟩,⟨⟨Z754,Z3998,Z754,Z754⟩,(R u96 (R u92 Z1637 92) 96),Z2276,(R u121 Z2933 121)⟩⟩,⟨⟨⟨Z172,(R u96 Z3299 96),Z172,Z172⟩,⟨Z1001,Z4131,Z1001,Z1001⟩,Z1847,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u1 Z408 1),Z3644,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u101 Z2000 101),Z2664⟩,⟨⟨Z619,(R Z3927 u12 12),Z619,Z619⟩,(R u85 Z1475 85),Z2167,Z2830⟩,⟨⟨(R (R Z803 u12 12) u32 32),Z4025,(R (R Z803 u12 12) u32 32),(R (R Z803 u12 12) u32 32)⟩,(R u101 (R u65 Z1698 65) 101),Z2336,(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2998,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,Z4031,Z808,Z808⟩,Z1724,Z2343⟩,⟨⟨Z180,(R u96 Z3309 96),Z180,Z180⟩,⟨(R (R Z1015 u28 28) u148 148),Z4136,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,Z1865,(R Z2483 u110 110)⟩,⟨⟨(R u65 Z434 65),Z3665,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1201,Z2020,Z2674⟩,⟨⟨Z645,(R Z3932 u12 12),Z645,Z645⟩,Z1496,Z2185,Z2840⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z3132 121),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4053 u27 27),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1756,Z2390⟩,⟨⟨Z287,Z3385,Z287,Z287⟩,⟨(R u85 Z1062 85),Z4154,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1895 101),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z492,Z3769,Z492,Z492⟩,(R u121 Z1274 121),Z2044,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z685,Z3951,Z685,Z685⟩,(R u96 Z1541 96),Z2224,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,Z4086,Z927,Z927⟩,Z1785,Z2413⟩,⟨⟨Z336,Z3506,Z336,Z336⟩,(R u85 Z1108 85),(R u101 Z1932 101),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z530,Z3866,Z530,Z530⟩,(R u92 Z1369 92),Z2064,Z2774⟩,⟨⟨Z728,Z3974,Z728,Z728⟩,(R u96 Z1587 96),Z2260,Z2911⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3257,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z979,Z4112,Z979,Z979⟩,Z1819,Z2434⟩,⟨⟨(R Z376 u136 136),Z3609,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1156 85),(R u37 Z1974 37),Z2653⟩,⟨⟨Z557,Z3914,Z557,Z557⟩,(R u96 (R u92 Z1439 92) 96),Z2126,Z2803⟩,⟨⟨Z771,Z4008,Z771,Z771⟩,(R u96 (R u92 Z1645 92) 96),(R u37 Z2290 37),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z3039 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z812,Z4036,Z812,Z812⟩,Z1729,Z2348⟩,⟨⟨Z188,Z3318,Z188,Z188⟩,⟨(R u92 Z1023 92),Z4141,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1869,(R Z2487 u110 110)⟩,⟨⟨(R u65 Z449 65),Z3689,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1216 96),Z2025,Z2680⟩,⟨⟨Z651,(R Z3936 u12 12),Z651,Z651⟩,Z1510,(R (R Z2195 u59 59) u171 171),Z2850⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z3144 121),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4057 u27 27),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1760,Z2395⟩,⟨⟨(R Z296 u69 69),Z3427,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4160,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2590⟩,⟨⟨Z500,Z3810,Z500,Z500⟩,Z1288,Z2048,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z698,Z3955,Z698,Z698⟩,Z1569,Z2231,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3207 u110 110),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,Z4095,Z931,Z931⟩,Z1796,Z2417⟩,⟨⟨(R Z348 u69 69),Z3522,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1938 101),Z2641⟩,⟨⟨Z542,Z3872,Z542,Z542⟩,(R u92 Z1375 92),(R u57 Z2076 57),Z2790⟩,⟨⟨Z734,Z3982,Z734,Z734⟩,Z1592,Z2265,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z139,Z3261,Z139,Z139⟩,⟨Z983,Z4119,Z983,Z983⟩,Z1831,Z2444⟩,⟨⟨Z400,Z3613,Z400,Z400⟩,(R u85 Z1166 85),(R u101 Z1987 101),Z2657⟩,⟨⟨Z600,(R Z3919 u12 12),Z600,Z600⟩,(R u21 Z1455 21),(R (R Z2140 u58 58) u170 170),Z2812⟩,⟨⟨Z775,Z4016,Z775,Z775⟩,(R u96 (R u92 Z1651 92) 96),(R u101 Z2317 101),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3105,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z816,Z4042,Z816,Z816⟩,Z1737,Z2354⟩,⟨⟨Z193,Z3323,Z193,Z193⟩,⟨(R u21 Z1044 21),Z4145,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1879 37),(R u121 Z2516 121)⟩,⟨⟨Z469,Z3742,Z469,Z469⟩,(R u96 Z1222 96),Z2030,Z2687⟩,⟨⟨Z663,Z3940,Z663,Z663⟩,Z1520,Z2214,Z2855⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3166,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,(R Z4061 u27 27),Z897,Z897⟩,Z1765,Z2401⟩,⟨⟨Z309,Z3469,Z309,Z309⟩,⟨(R u21 Z1080 21),Z4164,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1908 37),Z2594⟩,⟨⟨Z505,Z3818,Z505,Z505⟩,Z1305,Z2052,Z2765⟩,⟨⟨(R Z719 u110 110),Z3962,(R Z719 u110 110),(R Z719 u110 110)⟩,(R (R Z1576 u27 27) u32 32),Z2240,Z2901⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3211,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z943,Z4102,Z943,Z943⟩,Z1800,Z2424⟩,⟨⟨Z354,Z3547,Z354,Z354⟩,(R u21 Z1131 21),(R u37 Z1959 37),Z2645⟩,⟨⟨Z546,Z3900,Z546,Z546⟩,(R u96 (R u92 Z1421 92) 96),(R u121 Z2096 121),Z2794⟩,⟨⟨(R Z745 u143 143),Z3992,(R Z745 u143 143),(R Z745 u143 143)⟩,Z1598,Z2273,(R u121 Z2930 121)⟩⟩,⟨⟨⟨Z157,Z3293,Z157,Z157⟩,⟨Z990,Z4125,Z990,Z990⟩,(R Z1844 u164 164),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z404,Z3637,Z404,Z404⟩,(R u85 Z1170 85),(R u101 Z1997 101),Z2661⟩,⟨⟨(R u92 Z607 92),(R Z3923 u12 12),(R u92 Z607 92),(R u92 Z607 92)⟩,(R u21 Z1462 21),(R Z2164 u110 110),Z2823⟩,⟨⟨Z786,Z4021,Z786,Z786⟩,(R u37 (R u1 Z1677 1) 37),Z2332,(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3117 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z820 96),Z4048,(R u96 Z820 96),(R u96 Z820 96)⟩,Z1752,Z2386⟩,⟨⟨(R Z272 u5 5),Z3351,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 Z1057 21),Z4150,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u101 Z1890 101),Z2553⟩,⟨⟨(R Z480 u12 12),Z3756,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u96 Z1228 96),Z2034,Z2698⟩,⟨⟨Z671,(R Z3945 u27 27),Z671,Z671⟩,(R u96 Z1530 96),Z2220,Z2862⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z903,Z4079,Z903,Z903⟩,Z1773,Z2408⟩,⟨⟨Z332,Z3475,Z332,Z332⟩,(R Z1102 u150 150),(R u37 Z1912 37),Z2610⟩,⟨⟨Z510,Z3824,Z510,Z510⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2056,Z2769⟩,⟨⟨(R Z723 u110 110),Z3969,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u96 Z1583 96),Z2254,Z2907⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z967,Z4107,Z967,Z967⟩,Z1813,Z2428⟩,⟨⟨Z370,Z3602,Z370,Z370⟩,(R u21 Z1141 21),(R u37 Z1970 37),Z2649⟩,⟨⟨Z551,Z3909,Z551,Z551⟩,(R u92 Z1428 92),(R u121 Z2109 121),Z2798⟩,⟨⟨Z755,Z4000,Z755,Z755⟩,(R u96 (R u92 Z1638 92) 96),(R u37 Z2278 37),(R u121 Z2934 121)⟩⟩,⟨⟨⟨Z174,(R u96 Z3300 96),Z174,Z174⟩,⟨(R (R Z1010 u28 28) u148 148),Z4132,(R (R Z1010 u28 28) u148 148),(R (R Z1010 u28 28) u148 148)⟩,Z1849,Z2466⟩,⟨⟨(R u1 Z414 1),Z3645,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1188,Z2011,Z2665⟩,⟨⟨Z621,(R Z3928 u12 12),Z621,Z621⟩,(R u85 Z1481 85),(R Z2168 u110 110),Z2832⟩,⟨⟨Z804,Z4026,Z804,Z804⟩,(R u101 (R u65 Z1703 65) 101),Z2339,(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3036 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z809 96),Z4032,(R u96 Z809 96),(R u96 Z809 96)⟩,Z1726,Z2344⟩,⟨⟨Z182,(R u96 Z3310 96),Z182,Z182⟩,⟨Z1016,Z4137,Z1016,Z1016⟩,Z1866,(R Z2484 u110 110)⟩,⟨⟨(R u65 Z437 65),Z3666,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1203 u32 32),Z2021,Z2676⟩,⟨⟨Z647,(R Z3933 u12 12),Z647,Z647⟩,Z1500,(R (R Z2191 u59 59) u171 171),Z2841⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z3137 121),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4054 u27 27),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1757,Z2391⟩,⟨⟨Z288,Z3412,Z288,Z288⟩,⟨(R u85 Z1064 85),Z4155,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1896 101),Z2579⟩,⟨⟨Z495,Z3773,Z495,Z495⟩,(R u121 Z1277 121),Z2045,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z687,Z3952,Z687,Z687⟩,(R u96 Z1542 96),Z2226,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨Z87,Z3193,Z87,Z87⟩,⟨Z928,Z4087,Z928,Z928⟩,Z1787,Z2414⟩,⟨⟨Z343,Z3517,Z343,Z343⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z3868,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,(R u92 Z1372 92),(R u57 Z2067 57),Z2776⟩,⟨⟨Z729,Z3977,Z729,Z729⟩,(R u96 Z1588 96),Z2262,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3258,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z980,Z4113,Z980,Z980⟩,Z1821,Z2435⟩,⟨⟨(R Z377 u136 136),Z3610,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1157 85),(R Z1983 u167 167),Z2654⟩,⟨⟨Z558,Z3916,Z558,Z558⟩,(R u92 Z1444 92),Z2130,Z2804⟩,⟨⟨Z772,Z4010,Z772,Z772⟩,(R u96 Z1646 96),(R u37 Z2296 37),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z3040 121),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z813 96),Z4037,(R u96 Z813 96),(R u96 Z813 96)⟩,Z1732,Z2349⟩,⟨⟨Z190,Z3319,Z190,Z190⟩,⟨(R u92 Z1026 92),Z4142,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1870,Z2488⟩,⟨⟨Z455,Z3690,Z455,Z455⟩,(R u96 Z1217 96),Z2026,Z2683⟩,⟨⟨Z654,(R Z3937 u12 12),Z654,Z654⟩,Z1517,Z2201,Z2851⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z3150 121),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R Z4058 u27 27),Z883,Z883⟩,Z1761,Z2398⟩,⟨⟨(R Z297 u69 69),Z3430,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1076,Z4161,Z1076,Z1076⟩,Z1905,Z2591⟩,⟨⟨Z501,Z3813,Z501,Z501⟩,Z1293,Z2049,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z700,Z3957,Z700,Z700⟩,Z1573,Z2234,Z2888⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3208 u110 110),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z932,Z4096,Z932,Z932⟩,Z1797,Z2418⟩,⟨⟨(R Z349 u69 69),Z3524,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1128,(R u101 Z1941 101),Z2642⟩,⟨⟨Z543,(R Z3895 u12 12),Z543,Z543⟩,(R u92 Z1376 92),(R u57 Z2080 57),Z2791⟩,⟨⟨Z735,Z3984,Z735,Z735⟩,Z1595,Z2267,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z141,Z3262,Z141,Z141⟩,⟨Z985,Z4121,Z985,Z985⟩,(R Z1839 u164 164),Z2450⟩,⟨⟨Z401,Z3632,Z401,Z401⟩,(R u85 Z1167 85),(R u101 Z1988 101),Z2658⟩,⟨⟨(R u92 Z601 92),(R Z3920 u12 12),(R u92 Z601 92),(R u92 Z601 92)⟩,(R u21 Z1456 21),(R (R Z2141 u58 58) u170 170),Z2813⟩,⟨⟨Z777,Z4017,Z777,Z777⟩,(R u96 Z1656 96),(R u101 Z2322 101),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3106 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z817 96),Z4043,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1749,Z2382⟩,⟨⟨Z247,Z3325,Z247,Z247⟩,⟨(R u21 Z1046 21),Z4146,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 Z1885 37),Z2537⟩,⟨⟨Z476,Z3746,Z476,Z476⟩,(R u96 Z1223 96),Z2031,Z2689⟩,⟨⟨(R Z665 u69 69),Z3942,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1521 u32 32),Z2217,Z2856⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3167,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z898,(R Z4062 u27 27),Z898,Z898⟩,Z1770,Z2402⟩,⟨⟨(R Z323 u5 5),Z3470,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1081 21),Z4167,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1909 37),Z2600⟩,⟨⟨Z506,Z3820,Z506,Z506⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2053,Z2766⟩,⟨⟨(R Z720 u110 110),Z3963,(R Z720 u110 110),(R Z720 u110 110)⟩,(R (R Z1578 u27 27) u32 32),Z2250,Z2902⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3225,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z946,Z4103,Z946,Z946⟩,Z1801,Z2425⟩,⟨⟨Z359,Z3551,Z359,Z359⟩,(R u21 Z1132 21),(R u37 Z1960 37),Z2646⟩,⟨⟨Z547,Z3901,Z547,Z547⟩,(R u96 (R u92 Z1425 92) 96),(R u121 Z2100 121),Z2795⟩,⟨⟨(R Z748 u143 143),Z3994,(R Z748 u143 143),(R Z748 u143 143)⟩,Z1599,Z2274,(R u121 Z2931 121)⟩⟩,⟨⟨⟨Z160,(R u96 Z3294 96),Z160,Z160⟩,⟨Z992,Z4126,Z992,Z992⟩,Z1845,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z405,Z3639,Z405,Z405⟩,(R u85 Z1171 85),(R u101 Z1998 101),Z2662⟩,⟨⟨Z613,(R (R Z3924 u12 12) u27 27),Z613,Z613⟩,(R u21 Z1467 21),(R Z2165 u110 110),Z2824⟩,⟨⟨Z792,Z4022,Z792,Z792⟩,(R u37 (R u1 Z1678 1) 37),Z2333,(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3118 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z822 96),Z4049,(R u96 Z822 96),(R u96 Z822 96)⟩,Z1753,Z2387⟩,⟨⟨Z284,Z3352,Z284,Z284⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4151,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1891 101),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z481 u12 12),Z3757,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1235,Z2035,Z2699⟩,⟨⟨Z674,Z3948,Z674,Z674⟩,Z1536,Z2221,Z2869⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,Z4080,Z922,Z922⟩,Z1774,Z2409⟩,⟨⟨Z333,Z3500,Z333,Z333⟩,(R u85 Z1103 85),(R u37 Z1913 37),Z2613⟩,⟨⟨Z511,Z3825,Z511,Z511⟩,(R u92 Z1326 92),Z2057,Z2770⟩,⟨⟨Z724,Z3971,Z724,Z724⟩,(R u96 Z1584 96),Z2255,Z2908⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z969,Z4108,Z969,Z969⟩,Z1814,Z2429⟩,⟨⟨Z371,Z3604,Z371,Z371⟩,(R u21 Z1142 21),(R u37 Z1971 37),Z2650⟩,⟨⟨Z554,Z3910,Z554,Z554⟩,(R u96 (R u92 Z1431 92) 96),Z2117,Z2799⟩,⟨⟨Z757,Z4002,Z757,Z757⟩,(R u96 (R u92 Z1639 92) 96),(R u37 Z2284 37),(R u121 Z2935 121)⟩⟩,⟨⟨⟨Z176,Z3304,Z176,Z176⟩,⟨(R (R Z1011 u28 28) u148 148),Z4133,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,Z1850,Z2468⟩,⟨⟨(R u1 Z415 1),Z3651,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1189,Z2016,Z2666⟩,⟨⟨Z634,(R Z3929 u12 12),Z634,Z634⟩,(R u85 Z1487 85),(R Z2169 u110 110),Z2837⟩,⟨⟨Z805,Z4027,Z805,Z805⟩,(R u101 (R u65 Z1704 65) 101),Z2340,(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3037 121),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z810,Z4033,Z810,Z810⟩,Z1727,Z2345⟩,⟨⟨Z185,Z3311,Z185,Z185⟩,⟨(R u92 Z1017 92),Z4139,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1867,(R Z2485 u110 110)⟩,⟨⟨(R u65 Z440 65),Z3668,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1206 u32 32),Z2022,Z2677⟩,⟨⟨Z648,(R Z3934 u12 12),Z648,Z648⟩,Z1506,(R (R Z2193 u59 59) u171 171),Z2842⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z3138 121),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4055 u27 27),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1758,Z2392⟩,⟨⟨Z291,Z3420,Z291,Z291⟩,⟨(R u85 Z1066 85),Z4156,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1898 101),Z2588⟩,⟨⟨Z496,Z3774,Z496,Z496⟩,(R u121 Z1280 121),Z2046,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z690,Z3953,Z690,Z690⟩,Z1546,Z2228,(R Z2882 u184 184)⟩⟩,⟨⟨⟨Z88,(R Z3205 u110 110),Z88,Z88⟩,⟨Z929,Z4088,Z929,Z929⟩,Z1788,Z2415⟩,⟨⟨Z344,Z3519,Z344,Z344⟩,(R u85 Z1110 85),(R u101 Z1935 101),Z2630⟩,⟨⟨Z539,Z3870,Z539,Z539⟩,(R u92 Z1373 92),(R u57 Z2070 57),Z2777⟩,⟨⟨Z730,Z3979,Z730,Z730⟩,(R u96 Z1589 96),Z2263,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3259,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z981,Z4115,Z981,Z981⟩,Z1822,Z2437⟩,⟨⟨(R Z379 u136 136),Z3611,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1158 85),(R u101 Z1985 101),Z2655⟩,⟨⟨Z560,Z3917,Z560,Z560⟩,Z1447,Z2135,Z2806⟩,⟨⟨Z773,Z4012,Z773,Z773⟩,(R u96 (R u92 Z1649 92) 96),(R Z2299 u173 173),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3041 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z814,Z4038,Z814,Z814⟩,Z1734,Z2351⟩,⟨⟨Z191,Z3321,Z191,Z191⟩,⟨(R u92 Z1029 92),Z4143,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u37 Z1873 37),(R u57 Z2490 57)⟩,⟨⟨Z459,Z3694,Z459,Z459⟩,Z1218,Z2028,Z2685⟩,⟨⟨Z657,(R Z3938 u12 12),Z657,Z657⟩,Z1518,Z2203,Z2852⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3155,(R Z61 u130 130),(R Z61 u130 130)⟩,⟨Z894,(R Z4059 u27 27),Z894,Z894⟩,Z1762,Z2399⟩,⟨⟨(R Z298 u69 69),Z3445,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u21 Z1077 21),Z4162,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u37 Z1906 37),Z2592⟩,⟨⟨Z503,Z3816,Z503,Z503⟩,Z1294,Z2050,Z2753⟩,⟨⟨Z705,Z3959,Z705,Z705⟩,(R (R Z1574 u27 27) u32 32),Z2235,Z2889⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3209 u110 110),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,Z4098,Z936,Z936⟩,Z1798,Z2420⟩,⟨⟨(R Z352 u69 69),Z3525,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1129,(R Z1957 u110 110),Z2643⟩,⟨⟨Z544,Z3896,Z544,Z544⟩,Z1384,(R u57 Z2083 57),Z2792⟩,⟨⟨Z736,(R Z3985 u27 27),Z736,Z736⟩,Z1596,Z2269,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z147,Z3263,Z147,Z147⟩,⟨Z988,Z4122,Z988,Z988⟩,(R Z1842 u164 164),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z402,Z3633,Z402,Z402⟩,(R u85 Z1168 85),(R u101 Z1995 101),Z2659⟩,⟨⟨(R u92 Z603 92),(R Z3921 u12 12),(R u92 Z603 92),(R u92 Z603 92)⟩,(R u21 Z1458 21),(R (R Z2143 u58 58) u170 170),Z2814⟩,⟨⟨Z779,(R Z4018 u27 27),Z779,Z779⟩,(R u37 (R u1 Z1666 1) 37),(R Z2325 u110 110),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3111 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z818,Z4044,Z818,Z818⟩,Z1750,Z2383⟩,⟨⟨Z262,Z3327,Z262,Z262⟩,⟨(R u21 Z1050 21),Z4147,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u37 (R Z1888 u5 5) 37),Z2541⟩,⟨⟨Z478,Z3749,Z478,Z478⟩,Z1224,Z2032,Z2695⟩,⟨⟨(R Z669 u69 69),Z3943,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1524 u32 32),Z2218,Z2858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3168,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,(R Z4063 u27 27),Z899,Z899⟩,Z1771,Z2404⟩,⟨⟨(R Z326 u5 5),Z3471,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1083 21),(R u37 Z1910 37),Z2604⟩,⟨⟨Z508,Z3821,Z508,Z508⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2054,Z2767⟩,⟨⟨(R Z721 u110 110),Z3964,(R Z721 u110 110),(R Z721 u110 110)⟩,(R u96 Z1580 96),Z2251,Z2904⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z957 u27 27),Z4105,(R Z957 u27 27),(R Z957 u27 27)⟩,Z1808,Z2426⟩,⟨⟨Z360,Z3598,Z360,Z360⟩,(R u21 Z1133 21),(R u37 Z1961 37),Z2647⟩,⟨⟨Z548,(R Z3902 u27 27),Z548,Z548⟩,(R u96 (R u92 Z1426 92) 96),(R u121 Z2102 121),Z2796⟩,⟨⟨Z751,Z3996,Z751,Z751⟩,(R u96 (R u92 Z1633 92) 96),Z2275,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3298,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z995,Z4127,Z995,Z995⟩,Z1846,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z406,Z3641,Z406,Z406⟩,Z1180,(R u101 Z1999 101),Z2663⟩,⟨⟨Z618,(R Z3926 u12 12),Z618,Z618⟩,(R Z1470 u157 157),(R Z2166 u110 110),Z2829⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4024,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,(R u101 (R u65 Z1692 65) 101),Z2335,(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3124 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u96 Z823 96),(R Z4051 u27 27),(R u96 Z823 96),(R u96 Z823 96)⟩,Z1754,Z2388⟩,⟨⟨Z285,Z3375,Z285,Z285⟩,⟨(R u85 Z1060 85),Z4152,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1892 101),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z486,Z3765,Z486,Z486⟩,(R u57 Z1242 57),Z2042,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z683,Z3949,Z683,Z683⟩,(R u96 Z1539 96),Z2222,Z2872⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,Z4082,Z924,Z924⟩,Z1775,Z2411⟩,⟨⟨Z334,Z3501,Z334,Z334⟩,(R u85 Z1106 85),(R u37 Z1914 37),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,(R u92 Z1328 92),Z2058,Z2771⟩,⟨⟨Z725,Z3972,Z725,Z725⟩,(R u96 Z1585 96),Z2256,Z2909⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3245,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z971,Z4110,Z971,Z971⟩,Z1817,Z2430⟩,⟨⟨Z372,Z3606,Z372,Z372⟩,(R u21 Z1144 21),(R u37 Z1972 37),Z2651⟩,⟨⟨Z555,Z3911,Z555,Z555⟩,(R u96 (R u92 Z1432 92) 96),Z2122,Z2801⟩,⟨⟨Z763,Z4004,Z763,Z763⟩,(R u96 (R u92 Z1643 92) 96),(R u37 Z2285 37),(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z177,(R u96 Z3305 96),Z177,Z177⟩,⟨(R (R Z1013 u28 28) u148 148),Z4134,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,Z1851,Z2479⟩,⟨⟨(R u1 Z420 1),Z3661,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1194,Z2017,Z2667⟩,⟨⟨(R Z640 u5 5),(R Z3930 u12 12),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u85 Z1490 85),Z2170,Z2838⟩,⟨⟨(R u96 Z806 96),Z4028,(R u96 Z806 96),(R u96 Z806 96)⟩,Z1712,Z2341,(R u121 Z2981 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
