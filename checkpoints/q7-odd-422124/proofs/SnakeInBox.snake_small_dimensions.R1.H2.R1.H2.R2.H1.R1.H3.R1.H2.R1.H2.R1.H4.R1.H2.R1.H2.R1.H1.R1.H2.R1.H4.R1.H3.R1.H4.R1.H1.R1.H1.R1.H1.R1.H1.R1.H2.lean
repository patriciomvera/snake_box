import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570541 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1432179320012783646) (lf 132506789404901) (lf 3473789)) (node (lf 14161207443) (lf 14027432133) (lf 132506789224625) (lf 126457259802696)) (node (lf 29139809902597) (lf 1108007568553951382) (lf 8389615675) (lf 29139809902597)) (node (lf 12819226791) (lf 140202833862815) (lf 3162411) (lf 12819226791))) (node (node (lf 7231862348606289805445) (lf 55531042054213) (lf 136905372803241) (lf 136349106503696)) (node (lf 117110136283269) (lf 16040714439) (lf 13651140118577370775602) (lf 139652339056726)) (node (lf 56627600613383) (lf 14967070931) (lf 9445872513900345131228) (lf 56627600613383)) (node (lf 3959857203) (lf 140752589652176) (lf 3244363) (lf 3959857203))) (node (node (lf 13490004103) (lf 56630687899719) (lf 139104396091597) (lf 117658348077086)) (node (lf 1228936) (lf 132505178579145) (lf 16712114405) (lf 139654889193596)) (node (lf 97318121824421) (lf 139103322218709) (lf 141304359002361) (lf 97318121824421)) (node (lf 1098981675319574692) (lf 9003074083391570215076) (lf 3514795) (lf 1098981675319574692))) (node (node (lf 918828891648401540) (lf 110514274869385) (lf 132507192058031) (lf 123157382692916)) (node (lf 846763051944411276) (lf 1744981) (lf 17114800375) (lf 846763051944411276)) (node (lf 15906250925) (lf 53332690001951) (lf 17249018081) (lf 15906250925)) (node (lf 12685107381) (lf 57731273498665) (lf 3359091) (lf 12685107381)))) (node (node (node (lf 9798992004) (lf 17114325167) (lf 136905372803303) (lf 3383707)) (node (lf 10537312403) (lf 15906480325) (lf 9445818464107209818288) (lf 125358553464916)) (node (lf 99517145063557) (lf 5839167561) (lf 16980599003) (lf 99517145063557)) (node (lf 8781505959783715618958) (lf 122609976598687) (lf 3375413) (lf 8781505959783715618958))) (node (node (lf 10134560903) (lf 125907840344261) (lf 8855486620552901755048) (lf 109961632350236)) (node (lf 14429642899) (lf 1712209) (lf 2007251) (lf 136354475212896)) (node (lf 95668787273862) (lf 68725987057749) (lf 9335178535360133824700) (lf 95668787273862)) (node (lf 1482805) (lf 55531981545509) (lf 3473749) (lf 1482805))) (node (node (lf 110512261111941) (lf 12027664488512367419398) (lf 1080994217999302828) (lf 131951999451166)) (node (lf 50029859676187) (lf 123709085524113) (lf 16980549845) (lf 50029859676187)) (node (lf 128104984289417) (lf 139103322218653) (lf 17249067257) (lf 128104984289417)) (node (lf 1098981675319459988) (lf 108203214782563847118798918) (lf 3424613) (lf 1098981675319459988))) (node (node (lf 113811198713999) (lf 1044949476249747652) (lf 1080995317645164718) (lf 1736788)) (node (lf 855771350710796430) (lf 121510330671253) (lf 17114783959) (lf 855771350710796430)) (node (lf 12684992653) (lf 69825364451359) (lf 3293443) (lf 12684992653)) (node (lf 12685058221) (lf 66527500755017) (lf 3408249) (lf 12685058221)))) (node (node (node (lf 10000343173) (lf 17248526513) (lf 136904835915945) (lf 3506559)) (node (lf 10537312389) (lf 8707854109071898083468) (lf 974947) (lf 138552693194836)) (node (lf 125906229502117) (lf 8120885321) (lf 2072701) (lf 125906229502117)) (node (lf 11879702697) (lf 1843297) (lf 3506485) (lf 11879702697))) (node (node (lf 11208417415) (lf 125907571875973) (lf 62129722662989) (lf 125354795368476)) (node (lf 118208171532435) (lf 62127843385361) (lf 2023635) (lf 131956697071716)) (node (lf 1384489) (lf 68725718556749) (lf 14093884496544902529086) (lf 1384489)) (node (lf 11363464596172608782356) (lf 13134568226422339960868) (lf 3424599) (lf 11363464596172608782356))) (node (node (lf 7379454313395251101828) (lf 118210990497927) (lf 69826572574823) (lf 1376296)) (node (lf 981886983952629915) (lf 1728595) (lf 16443416757) (lf 981886983952629915)) (node (lf 1044931881915957384) (lf 9298167940976811344028) (lf 141304224751857) (lf 1044931881915957384)) (node (lf 12685107355) (lf 128108608413863) (lf 3359079) (lf 12685107355))) (node (node (lf 792713258540826760) (lf 1044949476249747592) (lf 13577312605488510992464) (lf 1884262)) (node (lf 999903581552427150) (lf 1098995421161226388) (lf 1153058410315284712) (lf 999903581552427150)) (node (lf 3288719399) (lf 123710025195735) (lf 3383707) (lf 3288719399)) (node (lf 16980091053) (lf 62129454227529) (lf 3506553) (lf 16980091053)))) (node (node (node (lf 13221601413) (lf 17181425840) (lf 136904835899593) (lf 116557896908816)) (node (lf 14295408773) (lf 14966989007) (lf 1007667) (lf 126458199326806)) (node (lf 1026915284316102788) (lf 8120967241) (lf 1711436586065690684) (lf 1026915284316102788)) (node (lf 11879686289) (lf 123709958095056) (lf 3211591) (lf 11879686289))) (node (node (lf 40134926016521) (lf 954875284611965060) (lf 68726792429645) (lf 138548935098396)) (node (lf 10067542152) (lf 114912858284177) (lf 1859795) (lf 136355548954736)) (node (lf 31339370061861) (lf 123709890977949) (lf 9445881521099734106302) (lf 31339370061861)) (node (lf 103915996995749) (lf 9003074085041039229124) (lf 3318163) (lf 103915996995749))) (node (node (lf 95117487743109) (lf 1035941177416278150) (lf 69826572574767) (lf 131952670539816)) (node (lf 85837127663781805736280084) (lf 14698586323) (lf 8121147479) (lf 85837127663781805736280084)) (node (lf 1532077) (lf 1826911) (lf 17249050865) (lf 1532077)) (node (lf 68723570860085) (lf 9076870067985174806694) (lf 3408241) (lf 68723570860085))) (node (node (lf 1204243) (lf 1794253) (lf 13577312604388730732592) (lf 2080894)) (node (lf 53328528777233) (lf 103367511432038389123694614) (lf 140754200477928) (lf 53328528777233)) (node (lf 7449468967) (lf 140202833862871) (lf 3490077) (lf 7449468967)) (node (lf 9298010295745849426076) (lf 57731139051561) (lf 3375485) (lf 9298010295745849426076))))) (node (node (node (node (lf 1106053) (lf 12819325087) (lf 136904835916005) (lf 3506557)) (node (lf 7748434236364146507923) (lf 14832771277) (lf 9445818464107210014928) (lf 131954818023496)) (node (lf 55528894308389) (lf 1108003719927611542) (lf 8523833435) (lf 55528894308389)) (node (lf 16040452263) (lf 140202699612375) (lf 3195179) (lf 16040452263))) (node (node (lf 1105927) (lf 55531042086981) (lf 132506789159081) (lf 139647641436176)) (node (lf 7822230220957683957892) (lf 13893165199) (lf 2023669) (lf 125359358771296)) (node (lf 96218610196615) (lf 9224371956933029675162) (lf 9445872513900345131196) (lf 96218610196615)) (node (lf 3557187603) (lf 6913040483) (lf 3293515) (lf 3557187603))) (node (node (lf 9731907717) (lf 56629748359175) (lf 139104127590605) (lf 123155906297886)) (node (lf 1212552) (lf 132506252353741) (lf 16712114389) (lf 1212552)) (node (lf 92919941079177) (lf 123709890928797) (lf 141304359002353) (lf 92919941079177)) (node (lf 1098981675319574676) (lf 9003074085041038983332) (lf 3539297) (lf 1098981675319574676))) (node (node (lf 918828892453707908) (lf 128107132035271) (lf 140203907735759) (lf 136351522422836)) (node (lf 990878240020267148) (lf 5704933445) (lf 16712130791) (lf 990878240020267148)) (node (lf 12684992677) (lf 69825498701903) (lf 17248952545) (lf 12684992677)) (node (lf 12685107357) (lf 66528037642343) (lf 3391859) (lf 12685107357)))) (node (node (node (lf 1089541) (lf 17114325151) (lf 132506789404873) (lf 3408255)) (node (lf 12147925139) (lf 13758931085) (lf 9445818464106941382832) (lf 126458065109076)) (node (lf 125906229469349) (lf 8120885333) (lf 16980598971) (lf 125906229469349)) (node (lf 1450033) (lf 140202699579551) (lf 3391797) (lf 1450033))) (node (node (lf 11208302727) (lf 112713432342661) (lf 9150634525732254580904) (lf 116558702215196)) (node (lf 10671546503) (lf 62128917192781) (lf 2007219) (lf 138553498501216)) (node (lf 126455515512999) (lf 53332555767837) (lf 9445872510601273245884) (lf 126455515512999)) (node (lf 33538930286643) (lf 13134568226422340206660) (lf 3490133) (lf 33538930286643))) (node (node (lf 11342585993) (lf 118211393167559) (lf 1135039063399170220) (lf 136350046027806)) (node (lf 87421711769747) (lf 132506252353681) (lf 16980549813) (lf 87421711769747)) (node (lf 792726454291169416) (lf 139103053717709) (lf 141304358904033) (lf 792726454291169416)) (node (lf 66524279119913) (lf 108203214782563847118798886) (lf 3457381) (lf 66524279119913))) (node (node (lf 113810124955783) (lf 936859236700815496) (lf 1144046262788145326) (lf 1753174)) (node (lf 999886538786652302) (lf 1098999269653364932) (lf 16577781975) (lf 999886538786652302)) (node (lf 15906349229) (lf 69825364418639) (lf 3416479) (lf 15906349229)) (node (lf 12685058205) (lf 66527500754985) (lf 3424633) (lf 12685058205)))) (node (node (node (lf 11074084997) (lf 12752224432) (lf 128108608430249) (lf 3539327)) (node (lf 12147990677) (lf 1695823) (lf 974899) (lf 139652204838996)) (node (lf 125905692565637) (lf 6510256201) (lf 68727732019261) (lf 125905692565637)) (node (lf 11879702673) (lf 53332690051153) (lf 3522869) (lf 11879702673))) (node (node (lf 13355901063) (lf 125908377247941) (lf 62129722662957) (lf 126454307012636)) (node (lf 118208171532423) (lf 62128917192721) (lf 2023603) (lf 131956831289446)) (node (lf 26940786663461) (lf 68725718556701) (lf 14093884496544902398014) (lf 26940786663461)) (node (lf 11363446580124630417428) (lf 130307766132933) (lf 3359067) (lf 11363446580124630417428))) (node (node (lf 24740957921293) (lf 127007083520135) (lf 62129856897103) (lf 117659019165736)) (node (lf 981886983818403986) (lf 5839167571) (lf 2023543) (lf 981886983818403986)) (node (lf 1044931881915941000) (lf 9298167940976811278492) (lf 141304224751841) (lf 1044931881915941000)) (node (lf 12819325083) (lf 9076870068535266394310) (lf 3408231) (lf 12819325083))) (node (node (lf 936845489248256140) (lf 1044949476249731208) (lf 13577312605488510992432) (lf 1966192)) (node (lf 18144022470673) (lf 9003002017000365523092) (lf 1153058410315284712) (lf 18144022470673)) (node (lf 4228259887) (lf 140202833862875) (lf 3178765) (lf 4228259887)) (node (lf 16980091037) (lf 62129454227497) (lf 3539321) (lf 16980091037)))) (node (node (node (lf 11074183301) (lf 17181409456) (lf 136904835899561) (lf 123154966773776)) (node (lf 14295670933) (lf 16040730831) (lf 811091) (lf 131955757547606)) (node (lf 1026919682631049348) (lf 104576584825608357357961242) (lf 1711436586065559612) (lf 1026919682631049348)) (node (lf 16174686381) (lf 140752589668572) (lf 3227975) (lf 16174686381))) (node (node (lf 9731907719) (lf 1026932878649892996) (lf 68726792429613) (lf 139648446742556)) (node (lf 10067542152) (lf 132506252353743) (lf 1859763) (lf 139654083887216)) (node (lf 57728186064937) (lf 139103053766869) (lf 9445881521099733975230) (lf 57728186064937)) (node (lf 134702859460773) (lf 9003074085041039229092) (lf 3408225) (lf 134702859460773))) (node (node (lf 95118293082253) (lf 1035945575865442438) (lf 69826438291535) (lf 136350717116456)) (node (lf 85837127663780156267462668) (lf 14295916691) (lf 8523800679) (lf 85837127663780156267462668)) (node (lf 1532079) (lf 53332690034775) (lf 17249050849) (lf 1532079)) (node (lf 33538661785629) (lf 1908841) (lf 3441009) (lf 33538661785629))) (node (node (lf 10134659219) (lf 1794255) (lf 132507057856721) (lf 116561655005256)) (node (lf 1351717) (lf 122609976533143) (lf 140754200461544) (lf 1351717)) (node (lf 11879702695) (lf 123710025162911) (lf 3522845) (lf 11879702695)) (node (lf 1564735) (lf 66528037642313) (lf 3391869) (lf 1564735))))) (node (node (node (node (lf 1204357) (lf 17114325179) (lf 128108608659657) (lf 3539325)) (node (lf 1220629) (lf 15906513101) (lf 9445818464107210014896) (lf 136352864600136)) (node (lf 99517413531813) (lf 1108007568553853078) (lf 8523833403) (lf 99517413531813)) (node (lf 12819226767) (lf 122610245099679) (lf 3244331) (lf 12819226767))) (node (node (lf 4765048839) (lf 55531042021381) (lf 136904835670185) (lf 92369446043676)) (node (lf 1237015) (lf 16040845519) (lf 2056437) (lf 126458870415456)) (node (lf 127005338443943) (lf 1810525) (lf 9445872513900345000124) (lf 127005338443943)) (node (lf 12550840499) (lf 15504023779) (lf 3375445) (lf 12550840499))) (node (node (lf 11342520453) (lf 56630687948871) (lf 139104127590573) (lf 125354929586206)) (node (lf 1269787) (lf 123709085556881) (lf 16712114357) (lf 1269787)) (node (lf 97318121808009) (lf 139103322218701) (lf 17249067261) (lf 97318121808009)) (node (lf 1098977826827436180) (lf 1892455) (lf 3375461) (lf 1098977826827436180))) (node (node (lf 96216999387271) (lf 128106595147913) (lf 140203907735727) (lf 138550545711156)) (node (lf 990895282651824268) (lf 12544200348022960848916) (lf 16712130775) (lf 990895282651824268)) (node (lf 11611185293) (lf 69825498701855) (lf 9482770506747171700960) (lf 11611185293)) (node (lf 16980091067) (lf 62129454243913) (lf 3252619) (lf 16980091067)))) (node (node (node (lf 4630618117) (lf 140200551768223) (lf 132506789404841) (lf 3441023)) (node (lf 14295408787) (lf 15906611405) (lf 9445818463007429755056) (lf 131955623329876)) (node (lf 125905424130181) (lf 6510272585) (lf 17114816731) (lf 125905424130181)) (node (lf 62125695688745) (lf 9371954918371161129118) (lf 3424565) (lf 62125695688745))) (node (node (lf 13355786375) (lf 125908377215173) (lf 1941613) (lf 117658213859356)) (node (lf 14429708439) (lf 62128917192777) (lf 2056439) (lf 139653010145376)) (node (lf 126455112851590) (lf 68725987057741) (lf 2089087) (lf 126455112851590)) (node (lf 31339638579237) (lf 13134568226422340206628) (lf 3539285) (lf 31339638579237))) (node (node (lf 13490069641) (lf 113812943986823) (lf 1135037413527748780) (lf 139648580960286)) (node (lf 120407194837147) (lf 8855378520966094717072) (lf 16443547861) (lf 120407194837147)) (node (lf 1044931881915957412) (lf 121510330736797) (lf 17249067249) (lf 1044931881915957412)) (node (lf 1531963) (lf 108203214755541699262988326) (lf 3506533) (lf 1531963))) (node (node (lf 927837190414786694) (lf 8560226109437932765320) (lf 1144045712428351662) (lf 1835104)) (node (lf 999903581552459926) (lf 990909030104334484) (lf 2039929) (lf 999903581552459926)) (node (lf 15906218125) (lf 69825364418591) (lf 3514795) (lf 15906218125)) (node (lf 16980091061) (lf 57731273269289) (lf 3449251) (lf 16980091061)))) (node (node (node (lf 13221568645) (lf 17181425852) (lf 136905372803301) (lf 1179664)) (node (lf 14295474325) (lf 6376005711) (lf 1007715) (lf 123159664394326)) (node (lf 125906229436549) (lf 8120967253) (lf 68726792364093) (lf 125906229436549)) (node (lf 16174686383) (lf 12986944728738600452128) (lf 3211583) (lf 16174686383))) (node (node (lf 13356032135) (lf 117111747289221) (lf 68727060930637) (lf 131951865233436)) (node (lf 963857191810515078) (lf 123709085573321) (lf 2056403) (lf 136354877866086)) (node (lf 31338833174565) (lf 123709890978005) (lf 115457101795695841518534718) (lf 31338833174565)) (node (lf 11363464594523139899412) (lf 130307766132901) (lf 3391835) (lf 11363464594523139899412))) (node (node (lf 42333143965709) (lf 127008023109831) (lf 62129856897071) (lf 123156577386536)) (node (lf 981886983952621714) (lf 6107619411) (lf 8523817079) (lf 981886983952621714)) (node (lf 163831125229612) (lf 9298154428528259072156) (lf 17249050873) (lf 163831125229612)) (node (lf 1548349) (lf 9076870068535266394278) (lf 3424615) (lf 1548349))) (node (node (lf 936845489248256136) (lf 181425459019852) (lf 111225344864161882050265136) (lf 2031736)) (node (lf 53328528793629) (lf 1098999269653250196) (lf 140754200477940) (lf 53328528793629)) (node (lf 7449485359) (lf 123710025195679) (lf 3375389) (lf 7449485359)) (node (lf 139100905971885) (lf 66527500738633) (lf 3187075) (lf 139100905971885)))) (node (node (node (lf 13221666949) (lf 1613893) (lf 128108474212521) (lf 125353990062096)) (node (lf 99516339626117) (lf 14027448463) (lf 811059) (lf 136353804124246)) (node (lf 1368103) (lf 14967087323) (lf 14020088513050138345532) (lf 1368103)) (node (lf 16174686377) (lf 1153045214564942032) (lf 3408201) (lf 16174686377))) (node (node (lf 110510650499207) (lf 1026937276964839556) (lf 139104396091621) (lf 1294366)) (node (lf 1228948) (lf 123709085573265) (lf 1728691) (lf 138555109113976)) (node (lf 89464347826477860678582308) (lf 121510733455517) (lf 9445881518900173848766) (lf 89464347826477860678582308)) (node (lf 134702859460757) (lf 8707908163813707907236) (lf 3473761) (lf 134702859460757))) (node (node (lf 112710479126669) (lf 1646665) (lf 69826438291503) (lf 1474612)) (node (lf 85837127663781805736230924) (lf 14698602707) (lf 8523800663) (lf 85837127663781805736230924)) (node (lf 12483674284) (lf 69825498701915) (lf 141303956250849) (lf 12483674284)) (node (lf 68723570810925) (lf 62129454243941) (lf 3457393) (lf 68723570810925))) (node (node (lf 10403094675) (lf 14631420108) (lf 141303419347121) (lf 123158724870216)) (node (lf 29140078370853) (lf 1108007568553951430) (lf 8523849851) (lf 29140078370853)) (node (lf 12819243183) (lf 140202833862863) (lf 3408169) (lf 12819243183)) (node (lf 69823216705567) (lf 66528037642281) (lf 3416479) (lf 69823216705567))))) (node (node (node (node (lf 1204359) (lf 12819226783) (lf 128108608659625) (lf 3359103)) (node (lf 46732801187861) (lf 14832738501) (lf 8892402629997261095088) (lf 139651399532616)) (node (lf 125905692598437) (lf 6510272597) (lf 17114833147) (lf 125905692598437)) (node (lf 16040583343) (lf 140202699579599) (lf 3309867) (lf 16040583343))) (node (node (lf 9597689991) (lf 117111747322053) (lf 9150666052579048063144) (lf 1277980)) (node (lf 10671546515) (lf 14966972559) (lf 2007267) (lf 131956428636256)) (node (lf 127004935774343) (lf 68725718605909) (lf 9445872513899808129212) (lf 127004935774343)) (node (lf 12148170899) (lf 1876069) (lf 3424597) (lf 12148170899))) (node (node (lf 13490004101) (lf 56630687883271) (lf 1135039063399366828) (lf 126454441230366)) (node (lf 32437673631771) (lf 132506252353737) (lf 16980549861) (lf 32437673631771)) (node (lf 128104447385737) (lf 123709890863261) (lf 141304358969569) (lf 128104447385737)) (node (lf 9002857884217955877012) (lf 61029808365607) (lf 3391845) (lf 9002857884217955877012))) (node (node (lf 96217938927759) (lf 128106595131529) (lf 1144046262788341966) (lf 1638472)) (node (lf 1302559) (lf 121510330785941) (lf 17114783975) (lf 1302559)) (node (lf 15906218149) (lf 69825364451415) (lf 3227907) (lf 15906218149)) (node (lf 139100906021045) (lf 62129454243881) (lf 3375481) (lf 139100906021045)))) (node (node (node (lf 9463472261) (lf 1144019321196232862) (lf 136904835915977) (lf 3473791)) (node (lf 117110136283283) (lf 15906480269) (lf 1007735) (lf 136353669906516)) (node (lf 99517413499013) (lf 8120967255) (lf 17114816699) (lf 99517413499013)) (node (lf 62125695639569) (lf 9371950412022486253726) (lf 3473717) (lf 62125695639569))) (node (node (lf 13355835527) (lf 117111478853765) (lf 68727060930661) (lf 123155772080156)) (node (lf 14429642887) (lf 53331750363153) (lf 2023651) (lf 126459138850916)) (node (lf 126455515504774) (lf 68725987057693) (lf 14093884496544902529118) (lf 126455515504774)) (node (lf 11363464596172608782372) (lf 13134550210374361710628) (lf 3359063) (lf 11363464596172608782372))) (node (node (lf 13490266249) (lf 127008023060679) (lf 1957999) (lf 98967321215016)) (node (lf 837756402579759250) (lf 8855446076609906966672) (lf 16443547829) (lf 837756402579759250)) (node (lf 1044928033423917192) (lf 139103053717661) (lf 17249067233) (lf 1044928033423917192)) (node (lf 12819341499) (lf 108203214782563847118569510) (lf 3539301) (lf 12819341499))) (node (node (lf 927837191354310790) (lf 1044945627757707400) (lf 1974385) (lf 1867876)) (node (lf 999903581552459918) (lf 1098999269653364884) (lf 1693419988264484920) (lf 999903581552459918)) (node (lf 1433647) (lf 69825364353055) (lf 3547567) (lf 1433647)) (node (lf 12684992669) (lf 66528037642341) (lf 3473785) (lf 12684992669)))) (node (node (node (lf 11074117765) (lf 140750240579760) (lf 132506789388489) (lf 109960827043856)) (node (lf 12147925125) (lf 14027448519) (lf 1007699) (lf 125358687682646)) (node (lf 810742502202318980) (lf 8120868937) (lf 1711436586065690716) (lf 810742502202318980)) (node (lf 11879686313) (lf 141302345474257) (lf 3547567) (lf 11879686313))) (node (node (lf 7305658333200028598407) (lf 125908377182341) (lf 68727060930605) (lf 136349911810076)) (node (lf 10134659209) (lf 132505178595529) (lf 2056371) (lf 139653412798566)) (node (lf 31339370061863) (lf 139103322218715) (lf 9445881521099734106334) (lf 31339370061863)) (node (lf 11363464596172608667668) (lf 128108474179749) (lf 3440987) (lf 11363464596172608667668))) (node (node (lf 9887797121270329483268) (lf 127008023044231) (lf 69826572574799) (lf 126455112319016)) (node (lf 1286173) (lf 14430150867) (lf 8121147495) (lf 1286173)) (node (lf 1433773) (lf 9298167940976408625308) (lf 141304224686305) (lf 1433773)) (node (lf 33539064504349) (lf 9076843046387410583718) (lf 3375473) (lf 33539064504349))) (node (node (lf 936845489248239752) (lf 1695949) (lf 13577312605488242360368) (lf 2064508)) (node (lf 53328528793617) (lf 1761367) (lf 136905708437736) (lf 53328528793617)) (node (lf 4228243495) (lf 123710025162959) (lf 3440925) (lf 4228243495)) (node (lf 139100905971869) (lf 66527500738601) (lf 3219847) (lf 139100905971869)))) (node (node (node (lf 13221798021) (lf 55530505183301) (lf 136905372803273) (lf 131951059927056)) (node (lf 117108525670533) (lf 14966972615) (lf 679987) (lf 138552827412566)) (node (lf 56628003282983) (lf 14832853147) (lf 139104127525053) (lf 56628003282983)) (node (lf 16174686353) (lf 140752589668560) (lf 3195211) (lf 16174686353))) (node (node (lf 11342520455) (lf 1630279) (lf 132507057823949) (lf 109961766567966)) (node (lf 10067542152) (lf 123709085556937) (lf 16980582645) (lf 139654620758136)) (node (lf 89464347790445215167578120) (lf 123709890928845) (lf 9408965512754617893054) (lf 89464347790445215167578120)) (node (lf 846776247694688404) (lf 9003056068993060733092) (lf 3490145) (lf 846776247694688404))) (node (node (lf 112710479093893) (lf 99135754491495030974873608) (lf 140203907735783) (lf 109963242962996)) (node (lf 121508719730837) (lf 14430134419) (lf 7986798679) (lf 121508719730837)) (node (lf 11879686309) (lf 69825498701911) (lf 17249018097) (lf 11879686309)) (node (lf 68723570810909) (lf 57731273498697) (lf 3482023) (lf 68723570810909))) (node (node (lf 10403111059) (lf 6241787981) (lf 141303419314385) (lf 125357748158536)) (node (lf 55528357437477) (lf 999917328870719638) (lf 8389615707) (lf 55528357437477)) (node (lf 11879702671) (lf 123710025097375) (lf 3522857) (lf 11879702671)) (node (lf 69823216607263) (lf 66527500509225) (lf 3441021) (lf 69823216607263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b0e18c83150cf5 0x19ac362c30f0cd9 0xec02180088d8f 0x6fc25581c88d93) (w 0x27604e8109037f 0x572255c4fd0a65 0x22102c2050412 0xe82104c041008e)) (q (w 0x17f42e346cb8a9e 0x149a367c5d90d9b 0x70a293c52b094a 0xe1c17e452b83d6) (w 0x18242d746d189d2 0x1b4e2fe85fa8b5f 0x129c1e145bb8b76 0x114429843bd877a))) (q (q (w 0x12c425a85368787 0x1b5e00e823a8dab 0x148417582ef087a 0x10f616c84c90a12) (w 0x38c07281d101a9 0x38e1ba827c81ab 0xdcc13e41d186fe 0xbb236dc37d0db3)) (q (w 0x1482176c2f50952 0xc0217ac4c90a0e 0x1b7e05686dd89d2 0x1b8604580970011) (w 0x17e4371c6090c0d 0xdb428d85330dcb 0x22373c4fd09ba 0xc12374c0a70156)))) (q (q (q (w 0x92c17fc2ff0962 0x8bc178430586ee 0x1b4c2ec40a18142 0x1bb623885170dd7) (w 0x13ec2aa85610d55 0x13d425685208ddf 0x81c0ae46f18aaa 0xe8c1e442038406)) (q (w 0x181c30485e6840f 0x1bd604d82ee8de7 0x154c21284bf09f5 0x198432786650def) (w 0x1b02327c6630cbe 0x13e232fc5490aaa 0x128227cc4fb0946 0xe6a27dc5710bc2))) (q (q (w 0x17b42c645e18a9e 0x1af42a286be8b1b 0x109427c465f8cbe 0x19d4332c6670cc3) (w 0x10741dc46c18ca2 0x15c62b885888df3 0x16fa37dc24f07ad 0x1bf61ca85bf8b82)) (q (w 0x13d237fc24f0605 0x17b42d34701897e 0x1c0e11382ea8b4f 0x1bd2382c5070a45) (w 0x94417f46f589a2 0x1c2630485f88e0f 0x572385c41f09f1 0x89c176470d832e))))) (q (q (q (q (w 0x1c460ce821a8e1f 0xe82389c28f0a51 0x18242eb4715858e 0x19a238cc5d10e2f) (w 0x1a3a38dc65d0136 0x15e238ec6630136 0x75c0aa456d8ada 0x132434741d783b6)) (q (w 0x16e42d14579897e 0x1c7e0aa82750b0e 0x13da390c4e509e9 0x12640da4723884a) (w 0x1c9e16b82ee8e4b 0x572394c49d075d 0xe2c36f472b8a16 0xcf41a6827c8717))) (q (q (w 0x9bc1408270867b 0x1cb60af815c8dbf 0xb92397c5fd0b15 0x16aa398c1b5093e) (w 0x17b42f545ab8b82 0x1cce1b887068b83 0x1cd619f833504f9 0x174239bc37b05fd)) (q (w 0x140c29947398c12 0x1cf62c381548e77 0x1b6a39fc4e109e9 0xc941d04741868e) (w 0x1c5e38b86068e87 0xa1c13e47458a62 0xe8414f831d0e8f 0x61c2344749873e)))) (q (q (q (w 0x11a628685370a76 0xad415f827d0db6 0x1d3605480088e97 0x24c061474f815e) (w 0x108c0ce81508ea3 0x16362c685fe8ea7 0x146a3aac5ed0bfd 0xcbc28d458d8b1a)) (q (w 0x1d661a6870e8eaf 0x2643adc08d0011 0x1d7e07c83948ebb 0x19aa3b0c04d0181) (w 0x130c27b4763849e 0x199c18986688ecb 0x24404480088ecf 0x1da62a486928113))) (q (q (w 0xf443b187650ecd 0xc1c334476389c6 0x1db604880c28ed7 0x112a3b1c76b0ec5) (w 0x1d943b1476b8512 0xefa1e8c3d109c6 0x16340d74763845a 0x16c22c6c1df065e)) (q (w 0x141c29b45b18bda 0x7f40ff81548edf 0x16142f285668ee3 0x59c22545858002) (w 0x5723b9c3b9077e 0x146a0f3c1e703ea 0x146a3bac56b0bf6 0x110c1dc47778b76)))))) (q (q (q (q (q (w 0x58423e876a8ef3 0x42c1dd8153077e 0x1dae081813c88fb 0x1dee08183f9075d) (w 0x19ca10bc1d5042d 0x5723bec66f085e 0x93c333450f8a1e 0x1e0626284f28eff)) (q (w 0xee22d3c5a70bfd 0x10bc34147838982 0x88433347858cfe 0x15bc2bf47878cde) (w 0x1e260d380088aff 0x5522b7c56f0b25 0x12541d545858b0a 0x1e2e2d082748b27))) (q (q (w 0x17723c6c1e102b9 0x1e3e2de85dd8bbe 0x185a0b1c1630385 0xeea3c8c2ad0566) (w 0xaa41394793888a 0x1e5e00a80088f2b 0x223ccc237077d 0x126428d479b803e)) (q (w 0x17ec3cfc1b10f3b 0x1e7a2b5c56b0b16 0xbba2c5c6030b22 0x12fc33b4603869e) (w 0x1e8e21785168f43 0x1e9621b81dd0a31 0x13da3d3c04f0185 0x29c06947a9898a)))) (q (q (q (w 0x1e32077c0f101de 0x1c5c239478d83d2 0x87417647ab8a5e 0x1ebe16b82f08f5b) (w 0xeb2248c4910755 0x1ece0d987b1893a 0x121624582850909 0x11d23dac15f0231)) (q (w 0x7b415486770efa 0x7c00981c304d6 0x1ede33981190036 0x19dc27e877d0a31) (w 0x86a3dcc1d503da 0x7043db87bb82be 0x19e42ff85db0f72 0x6c3dd81188f6f))) (q (q (w 0x1d1423947b98386 0x8540c9878c8e8b 0x12c417547bb8432 0x7023dec34109ea) (w 0x12b42598523076a 0xed626284f909ea 0x148c25b815f0381 0x114429747bf82c2)) (q (w 0x31c064871e8f83 0x14bc38b8476818f 0x1f0e2f6860c8e2f 0x15843e2c4c309e9) (w 0x1f261d283d68f8f 0x1c823e5c4c50cb9 0x1f3e26287cd8ac2 0x14643e8c7550b91))))) (q (q (q (q (w 0xddc17e47d38762 0xb741b882fc8fab 0x86c0af81be8faf 0x78c0f7815c8fb3) (w 0xe061c0853a8fb7 0xf2c28c87090ba1 0x702384c3a3085e 0x1f760ac81a50232)) (q (w 0x1c7a3dcc7b90381 0x13da3efc45b08ba 0x17b42ed47e1881e 0x176e1e585d508e6) (w 0x1c2627e84510e11 0x176a392c7250a39 0x176e1d18451085e 0x25c06180130389))) (q (q (w 0xeb436784728fc7 0x1f962b084f88d9f 0x21c0ef83330e61 0x1f9e1ba80d28e63) (w 0xd143f4c2bf0741 0x5fc0e880ee8fd7 0x3be0ae82030432 0x14720bfc0c90635)) (q (w 0x17222d3c2e50b4e 0x1f441d647ed8bda 0x3fe21d80ff0a3a 0xb9400680f300ad) (w 0x15d42d280db01b2 0xbc41db81c4801b 0x10bc09a86ce80af 0x36e22883a30bb6)))) (q (q (q (w 0x75c13a80c901b1 0x16e42f285870b42 0x407985690ace 0x82402680790c2a) (w 0x874111822504d6 0x189c169808705ca 0xd041a4863d0cd2 0xe7c1d081d1064a)) (q (w 0x11d432e811f0552 0x15dc3db85a90796 0x17b42ef85d30bb2 0x171c2e485cb0bfa) (w 0x114433783a30262 0x63f586790ce6 0xeb203cc1ed0f71 0x197408183a30002))) (q (q (w 0x6337813100f2 0x14d40da85710c0d 0x5543b885050342 0x16cc304800c826b) (w 0x9d428180c902fe 0x17d42dc85730b46 0xdb409a85810b0e 0x3bc16980870c7a)) (q (w 0xc941a083370cd2 0x189c0ae86f102de 0x7c40f981e50892 0x134c251856103aa) (w 0x139433584e10cf2 0x342168522801b 0x12b400084310866 0x1144272866b09a6))))))) (q (q (q (q (q (q (w 0x40c3f586790ce6 0x12cc27080790cba 0x19bc09885610946 0x19bc33980db0cee) (w 0x91c3338419083e 0x19e433582450482 0x134c3f283db047e 0x199a000c4e509c2)) (q (w 0x1c6c20f80ef8612 0x46406d81c50ce6 0x1ee403c81e90cee 0x1584098865d0fc6) (w 0x1e61d3867907b6 0x127c0d0817f0fbd 0xf2428e81b50872 0x174c2ff85b70b1e))) (q (q (w 0x172c2fe85ed0bbe 0x13f41d185c70b92 0x16cc3048574826b 0xb54064817f01b2) (w 0x18343b885348193 0x17542dc85ed0b0e 0x1f7c13a83c90b46 0x18540e680f30192)) (q (w 0x12240cd819f03f2 0xa4c15d839f054a 0xbac19f833504fa 0xebc2168439043a) (w 0xe8c07f8135075a 0x13f428881030352 0x35e1b680d703aa 0xbac17782c30dad)))) (q (q (q (w 0x5fe25884a30742 0x30c17880150475 0x189a0ebc4b10946 0x18f419280df01ae) (w 0x9f415d839f03a2 0x35e042833f066a 0xf2429a87c30ba9 0x3241d684390fbe)) (q (w 0x3fc0e680f3026a 0x67c0ef820f0c2a 0x86c31381fb02fa 0x21406b8343042a) (w 0xd640e8863d03ae 0xcd413e82bb073e 0x19a40bf8325067e 0x19cc20f86670612))) (q (q (w 0x12c41ed84fd01b6 0x15841d183a70cf2 0x139433580790206 0x128c25984d309c2) (w 0x19a41a0817e8193 0x19ac20f86670612 0x9f207fc3a709ca 0x1bc400683370526)) (q (w 0x10b421884330a46 0x174430485c5075a 0x10a422887eb0792 0x32433b80ff0ce6) (w 0xe9c1d180790206 0x1f941ed85610262 0x134c25984ad0946 0x19ac27086790002))))) (q (q (q (q (w 0xd641cf400189ca 0xc24334400d8552 0x15a064c34100f3 0x197418486690e36) (w 0x15e25984b10946 0x182c23b800d0a5d 0x19a2006c4fd0bb2 0x77c31383090686)) (q (w 0x342fe85fb0a36 0x32433b84fd00ae 0x134c1ed8561064a 0x106433384e50cd6) (w 0x19e420a867308a2 0x13f438b400d89c2 0xecc3de807880af 0xaa402b86770de2))) (q (q (w 0x341cd83a106b2 0x1054333867308a2 0x19ac000866f0832 0x1f941ed85610cf2) (w 0x139427084d30946 0x363e584f48003 0xddc1cf40c98ac2 0x73613e81358576)) (q (w 0x74616183470741 0x75e1b883390735 0x19ac0e6c1d1039a 0x163c39883090c4e) (w 0x1dec2e585df0b52 0x1d0a112c2210206 0x89433742478552 0x896098825d0852)))) (q (q (q (w 0x19dc11283a30cdd 0x13d426084bf0192 0x1f9433480c98ac2 0x158400084f50986) (w 0x19cc20f8666844b 0x9ac17d825a85a7 0x28c13b822b0006 0xc7403d80df06aa)) (q (w 0xe7c1d080c10186 0x1db206fc2c9009a 0x136c06d422b808e 0x77c043872481b7) (w 0xd1c2ff858f0c4e 0x1b6c19285ed0bbe 0xe7c1d085c90b96 0x1974081874b075a))) (q (q (w 0xe8c21780db0cf2 0x131426087a10cde 0x19a4237856109ea 0x894169846f0852) (w 0x427a84c10986 0x158409887e507b6 0x36e21785188003 0xf62000c0010ce1)) (q (w 0x97c08e844f047e 0xe4158813f08ea 0x145c12384788073 0x1d041d0413f89fa) (w 0x113c29b4225873e 0xaa416284750db6 0x185409f8679044a 0x163c39886270072)))))) (q (q (q (q (q (w 0x16742ec85ff0b52 0x17f42f685df0afa 0xec42e385c90b96 0x19cc33387870efa) (w 0x197433781030cd2 0x100c20483db0f42 0x129c25284f9081e 0x158427a84c50986)) (q (w 0x10bc3e9403989c6 0x163c398413f8442 0x177c2e542258b52 0x30400880bc848f) (w 0xac626084f684bf 0x13e2169c4e30806 0xf662ae82d58812 0x30405e808b0d91))) (q (q (w 0x601c80008807 0x1e34101817b0431 0x664101403983d2 0x622204c2150436) (w 0xe4101819300ce 0xe620481e90f1a 0x19e22481610435 0x1e6a0c4c7550bd5)) (q (w 0x10c617782ed0102 0x10ce0088013037d 0x11d61ff83eb0d01 0x1d3c18b80470ccd) (w 0xbc2282c30b0cd6 0x14d625e81a70f2e 0xf5a2aec17d0e59 0x6942ae4567805a)))) (q (q (q (w 0x72610d81c30392 0x19aa2b4c09b05e1 0x199a2b8c74f0616 0x15d61048573862e) (w 0x15de0e184330f11 0x1c6a2bec0010ce9 0x30406180970ae2 0x1f8c08c45718352)) (q (w 0x19a42688535038a 0xa405b81e90a0a 0x161e18586688b03 0x1d3c268859d8cd6) (w 0xa405b84330aee 0x168618886668aef 0x19ac04082f1045a 0x14d43f1874f0012))) (q (q (w 0x160426785050cd2 0x2de05b80290aee 0x141625384bb0381 0x15de26882d70ad1) (w 0x12241d0828d0899 0xb2c1638050889b 0x65410c8187089a 0x160614283a0889b)) (q (w 0x169620b82c70915 0x1cc244828f00c5 0x61c2d280510596 0x16960ca8219030a) (w 0x36406e8053018d 0x2dc05e405381e6 0x85205bc5710262 0x1c6a063c1d503f6))))) (q (q (q (q (w 0x15c405b808b0aea 0x3662be80b78352 0x15c61fe83f70d61 0x1b2435d818f0c45) (w 0x15f626286748aeb 0x11322d9c7210ce9 0x80c05a80050b4a 0x7a40f581ed0f1a)) (q (w 0x86c10c85b30052 0x1882226c57d0186 0x1ae402185a5831e 0xa405487210012) (w 0xccc373864a8b67 0x1afc34e868f0406 0x189a2dbc1fb0c6e 0x18242fc851b0666))) (q (q (w 0x19cc22885310c0e 0x19e42e3c66909fa 0x13d426984e30ce2 0x15f42d981fb0b6e) (w 0x86c0ea81eb03d2 0x4c40c5844d0432 0x1ca2d9c0d90186 0xcd4031827d057a)) (q (w 0x7143108431067e 0x14d40c781850fc6 0x7ac10c86b90f1a 0xa40c5821b03d2) (w 0xedc08c44318186 0xbc43f181c5076f 0x13e427a84b10966 0x86c0f481310862)))) (q (q (q (w 0x8142d944318316 0x4c4226857d0862 0x62c10d81e90432 0x3bc335443181b2) (w 0x19a427c844d883e 0x15f626985c68a6b 0x138c33885350cf2 0x19d439084f509c2)) (q (w 0x754218809b037a 0x8640fd821b03d6 0x19a2218c0d90316 0x13e4390809b089a) (w 0x19d40c5821b037a 0x113606c8431017a 0x100e35c84030b49 0x15d4338809b0af9))) (q (q (w 0x100c27a84e109c6 0x30404581bd089a 0x7ac0ea8431017a 0x62c10c81fb0436) (w 0x86c0f6867701b2 0x19d206cc0d90316 0x2de05b80d90ac2 0x9c206cc3a30795)) (q (w 0x58c0e241bd84a6 0x100e1bc86dc82c7 0x10c600280030169 0x113612083a30799) (w 0x113202bc36d00ad 0x143c29c444d89be 0xbc411681188a6b 0x102c1384575838a)))))))) (q (q (q (q (q (q (q (w 0x63c30e457d858e 0x80c10c45a58d62 0x16de2f685d48b67 0x5722e3c34105dd) (w 0x7e22e4c1f103ca 0xbc20adc15702b6 0x17ae06181f9802a 0x12c425185f58132)) (q (w 0x4fe27e813e8bf7 0x1974303c1cb0ce9 0x1d40c285c88c47 0x103c02682c901be) (w 0x158427c821b0432 0x1d4153873481bf 0x13416483a1073e 0x1ac605b865c854f))) (q (q (w 0x19e433b80d705e1 0x138407f817f043a 0x171427a877b0962 0x174433486090986) (w 0x137c120844d0612 0x19c41d1841f0cce 0x13e420a866f07b2 0x35e05b86230ac2)) (q (w 0x1c8406484c30cd1 0x199c06b866b09ca 0x4ec1ec841f0ce2 0x40c5821b026e) (w 0x2dc311856109f2 0xb8406f80ee8193 0x19cc0c786150316 0x2dc31180010192)))) (q (q (q (w 0xecc29040d78d62 0x3fe26183410f7a 0x3fc33b84fd0a61 0xf3c2ea85ed0c1a) (w 0x19c421484510482 0x134c27084e30cf2 0xa9c27a8667095a 0x4c406b86690986)) (q (w 0x7ec27c81370276 0x18542b0818b0432 0x40648673031e 0x35e35880b70c46) (w 0x81411281ef0c4d 0x4fc2e586790bbe 0x37c3c386670762 0x130c337877d0cd2))) (q (q (w 0x19ac39087a10982 0x19cc0c7861501ae 0x86410d81d50192 0x62c09c813b0ac2) (w 0x2dc31186b10002 0x2de129857c8003 0x14f429d84650a1d 0xffc1fe86828193)) (q (w 0x7b40e4821481af 0x3fe0d380b481bf 0x4de00b81650231 0x14aa09cc4e50ec9) (w 0x13343b1413b8126 0x5fe2638792827f 0x15a20e4c4cd0f31 0xf7c22642a789a2))))) (q (q (q (q (w 0x7d60fa87be87b3 0x176a1efc4c50ddd 0xf74384444d87ba 0x11f6262847c89a7) (w 0x9d20aac58302a9 0x168c13a450f8b3e 0xc6e2da831a84eb 0xc6a250c5e30941)) (q (w 0x17f4250431b8bfa 0x14ae2cb857a8943 0x143a0aac5f702a9 0x17942cd450f8bee) (w 0x9d62dc82748a7b 0x11320fac4cb03e9 0x136c269444d89b6 0x10f613c843c89a7))) (q (q (w 0x1eca23ec41b08f9 0x40c1d845698206 0x40c39481ae8763 0x2de02080b68af7) (w 0x19fa2bec22f0011 0x16122c1c3ff07ee 0x4042cbc1a30342 0x4622cdc1b70362)) (q (w 0x167e0e281630026 0x15ee39786cd0af5 0x15bc3f687b1035d 0x10bc28c86050bfe) (w 0x14922d1c10307e6 0x46a2dac44902d6 0x7122dcc14f02be 0x9c22e5c10b034e)))) (q (q (q (w 0x19fa2e8c2c70846 0x199a2eac3ef07f6 0x14821fac66f07ea 0xb6c00445b58b6a) (w 0xa242da45db8dea 0x91c1d645df85d6 0x168c0d784950b1e 0x1264217810307e6)) (q (w 0x6c0e045a38b46 0x5743ee81a50bc7 0x86c10a81f502fa 0x125428b45e581be) (w 0x17b636686d3075a 0x70414681670891 0x12b425985230a4a 0x14940b0872a8bef))) (q (q (w 0x13943e245fd8a4e 0x47c09085848c13 0x1616283853a8243 0x17960f684cb0bc9) (w 0x64e0cc819302b9 0x1cea311c1fb0425 0x12d418146b186ba 0x1b261c1827c8d77)) (q (w 0x9aa367c28b00c5 0x92c36846d7849a 0x1b9e1a587028dbb 0x1bbe1d184510791) (w 0xeaa059c0b30e0d 0x6411d46f1885e 0xe2417f428b8516 0x1c1e11782728713)))))) (q (q (q (q (q (w 0x14c2050c4d10141 0x1c120b9c17302ea 0x93c17e41758a8a 0xb5c180470589d6) (w 0x19dc2ac86728e13 0x1c9612783d28e2f 0x1462179c2d705e5 0xb5c37f47298b26)) (q (w 0x14ce1b185328e57 0x69c04781630ae9 0x3222bac0a109a2 0x14d2064c54d040a) (w 0x15340cd8195040a 0x1cb6284827c8a6b 0x14d4205845f0909 0x1c12205c54d08be))) (q (q (w 0x93c138448585ae 0xadc160827c8a6b 0xbc4143823a8e0b 0x14047873185de) (w 0xbbc3a382f08e6b 0xd8c1ae878a8e77 0x1d0e1a5827c8e83 0xe43dd81870f19)) (q (w 0x92c13e40398812 0x10263c78394830f 0x8743ca474788f2 0x1b7c11e826e8e97) (w 0xf4c0c181288eab 0x54134412987ae 0x178c0e1426984e2 0x1d8e014826a8bc7)))) (q (q (q (w 0xbd23b8c2df0011 0xeaa220c4410696 0x92210fc21f0872 0xe0c17e4025804a) (w 0xd5c13c83508493 0x107c2af84f886a3 0x1d4007806286af 0xad41cf400f80e6)) (q (w 0x1bb203ac37f00c7 0x1b23c4c45109fa 0x1b607680eb030a 0x136c22884fd0f55) (w 0x1e2e19b827c81db 0x1cfa380c5530e01 0x130c178478f8a8e 0x10bc27e87448f27))) (q (q (w 0x1e5602080088e8b 0x1e6602380970185 0x153c10281e90fb1 0x156c26580de8f43) (w 0x125424d85a681bf 0xb9424b851c8b4f 0x173412385ab0c02 0x16ac17243ab8756)) (q (w 0x14760168258892f 0x9f221bc4370e3d 0xac2b345ab8586 0x173619f827c8acf) (w 0xe5239fc5490e7d 0x1dd430545bb8b76 0x1eae02180c28eeb 0x1ec625f855509e9))))) (q (q (q (q (w 0x9623d9c4190561 0xb7c1818301053e 0x2ac06047b789ca 0x3023dec03b0f73) (w 0x1f0e01d87bf815e 0x30a00fc01f076d 0x30a1dbc0bd0052 0x58c08c47d3802a)) (q (w 0x70a3eec1c50fb3 0x138c27947df89a2 0xf4c1e883d489e7 0x1fbe26e84aa87a3) (w 0x1f023f8c2d70605 0xe8c37847c189b6 0x7e0b1801e8de3 0xeb20b1c22d05d5))) (q (q (w 0xe7a3f9c3a307ba 0x15841cd47f5858e 0xbac00e82ee8fef 0x1db23fdc4c30ff3) (w 0x69c3cd47fd808a 0x14da3cdc1bf0386 0xe2a3ffc4e708be 0x17c06a438b85ae)) (q (w 0xe7c14e80f080bf 0x172e26785ca81ab 0x13ba400c4eb0605 0x59c08b48038bd2) (w 0x1bfe27586fe900b 0xbc2403c1f30a49 0x7c42914809845a 0x7c622284c70a0e)))) (q (q (q (w 0xc0a2e3c4c90b8d 0xc02405c301053e 0xa1c178480d89ca 0x954368480f85de) (w 0x204e26281c29023 0xc0240ac33f05d9 0xb5c40bc2fd0066 0xb7413e481989ca)) (q (w 0x1b7c18182ff0532 0xac01884e504e2 0xc601f81508057 0x1b9a138c4cd1011) (w 0x202616b86e78992 0x180e26480950c05 0xe6a129c25304dd 0xafc1cc481b8ab6))) (q (q (w 0xafc114826a8733 0x207e11682ec903b 0xb7c04148218136 0x20e054808b034e) (w 0x1cce182873304f9 0x5360a681810431 0x1cca0bec17d0911 0x1040578251103a)) (q (w 0x207616d82708303 0xa1417584b50a41 0x9aa411c4c90502 0xb7440b4825808e) (w 0x20a620884f6904f 0xf5a37fc2df0dfd 0x93c27281290056 0x4c4215402b881e))))))) (q (q (q (q (q (q (w 0x10414c826a8253 0x1c9a215c0af05fe 0xb7418047278136 0xefc40283b89057) (w 0x9ca402c4a90972 0x23440e482d858e 0x20be02080c0903b 0x150625f854109e9)) (q (w 0x20c604d84d10389 0x5600a801d017d 0x45a419c2790719 0x95c3b8416582ca) (w 0x1dc627582ff0602 0x20d608581a50381 0x13da386c1910e19 0x8f241bc4e3097e))) (q (q (w 0x1caa41cc01d05d2 0x1564293472b89d6 0x74c069455983e6 0xad415f827c81a7) (w 0xfa41fd86b283a7 0x165e2cb81b087d3 0x92627482dd0491 0xbc2069c0d301d5)) (q (w 0x20ee25884a3011a 0x1d5e27e81df0ead 0x1f2241ec1dd0a35 0x15c41f586b3049e) (w 0x1c0a06bc3db01ae 0x10bc1d64571867e 0x1f2625e81c48e07 0xd161a284490a45)))) (q (q (q (w 0x1c82392c3a50e49 0xa2411c483f898a 0x13f41af852e8473 0x210e04d87a69083) (w 0x20d22bac2db0ae9 0x13ba422c4cf03c2 0x5b4224484787fa 0xd24292428f851e)) (q (w 0x1eb604287ac9093 0x30a425c2990741 0x2a437f484d808a 0xbb4266828a8dff) (w 0x20e2145c2ef01ca 0xb5c4064287850e 0x7c62a281f0901b 0x1c9a2a0c4e10a81))) (q (q (w 0x138c1e8472789a2 0x1f8627187e087a3 0x208a0b1c4cd02c5 0x13142f148238506) (w 0x20de20788368bc7 0x10f241ac4cf1069 0xf74377443d8676 0x1cd626887348ddf)) (q (w 0x35a3dbc0070f6d 0x128c2fb40d787fa 0x102e273840a8bef 0x5323e9c01d0fa5) (w 0x136c377414d8322 0x1cd616d87348ddf 0x1d5226ec4dd1081 0x1aba41cc26f003a))))) (q (q (q (q (w 0xeba420c3eb07ee 0x392427c3a30206 0x20c2147c527051e 0x12c425982a7003e) (w 0x2200fc09b09ea 0x9041e44527807e 0xb1c1a183a090a3 0xc05148538ac6)) (q (w 0x25c3d54855800e 0x2a404580bc8f57 0x13443ec883090af 0x26c42647d98136) (w 0x216e386821890b3 0x21761b283610d41 0x2174320835f0c99 0x193626a86788c83))) (q (q (w 0x2242ec4d90cd5 0x217433a40318062 0x1d0e19d874290bb 0x22091c1230295) (w 0x51c061414b814e 0xc242fc09b028f 0x514061403190b2 0xc4027873490c3)) (q (w 0x26c430810b02a2 0xc40a180c28063 0x48c0ae403190be 0x69c004803f0e1a) (w 0x6fc0e281e903c2 0x48e42c809b09a2 0x48a0a1c3b70011 0x1a0a018c09b0062)))) (q (q (q (w 0xe6a091c2b3055e 0x5e423b42af9096 0xdf41ce417182e2 0x82c1c0439d856a) (w 0x212e36685688703 0x23e04785cb0e69 0xa6014802d05fd 0x1f5a016c6f309dd)) (q (w 0x1c7a2e5c4eb049e 0x14821b3c36706d6 0x19c21b5c5b5088a 0xe32222c4f709c6) (w 0x101439244f7863a 0x90e12183cc8de7 0xf36212804f02a5 0x57e0b3815f090d))) (q (q (w 0x6ca243c03f0181 0x135c35b41b38206 0x16403846b789aa 0xef2392c0430326) (w 0xa5423847358226 0x179c37184570a5e 0x1e7a14ac5ef0bba 0x1b4c3978333010e)) (q (w 0x8bc04c82ec88af 0x30403d80c28f3f 0xccc21783aa90b3 0x13f41e143ab83be) (w 0x1d1622887448787 0x13e23d9c4e50f65 0x2a405e485f8832 0x8fc3774861811a)))))) (q (q (q (q (q (w 0x1f6605087d890c7 0x1942432c0990185 0x23405f48678002 0x1f400448698152) (w 0x22405d407d803a 0x132416b87f890d7 0xcc12d486d8682 0x1d161ee874490df)) (q (w 0x21c60d081a30241 0x13fe27f83270a2d 0x2f2439c4fd0a31 0x97c3b84875812a) (w 0x40c0d74877815a 0xbe017825890f3 0x1c0e1d181030e05 0x14ba43dc1a1035d))) (q (q (w 0x14621b1c36308b6 0x1f0222dc50103b2 0xb4255450189fa 0x9fc23844ab89aa) (w 0x17a436984350a2e 0x122213fc5ef0bba 0x12541e542cb8596 0x125604a87a68913)) (q (w 0x36243ec099017d 0xafc36c40d98266 0x4ce1ce86cb0736 0xe760f6855b0435) (w 0x18a2365c1f30c4d 0x21ea36cc67d0692 0x5c0b241d983b2 0x6da0b2c3c1002f)))) (q (q (q (w 0xee20edc0fd03b6 0x1e8410a44018802 0x10061d284008f43 0x197209dc4cf0275) (w 0x21c313487b837e 0x20b2440c65d10ff 0x812416c04f0846 0x220e10a821b032e)) (q (w 0xd1242dc20510b5 0x1c342fe88450a16 0xe74388819103ea 0xeb20c8c4cb03da) (w 0x34c07841f58746 0x6ba035c0ab00d6 0x1742069c51b0932 0x17422441af809e))) (q (q (w 0x16e072852900b6 0x220c0f181ef10b5 0x12dc085805a80bb 0x132c0fb81c3037e) (w 0x78e150853680b7 0x1c4a0f7c45508ed 0x16c0828061096e 0x132c0df80e50386)) (q (w 0x1ec004405b813a 0x1ee2ad819080c3 0x27601f80ab0171 0x212205cc45908e5) (w 0x104427940e58aa6 0x64637580da820b 0x9f21a2c46107a9 0xd1c13e42c5858a))))) (q (q (q (q (w 0x5fe0bf815c873b 0x5fa1eac30b0ce9 0x5ec0f388350a0a 0x1ee20bfc14f02a6) (w 0x164c3d141e7807e 0x118611e827288b3 0x5ec41c8035025d 0x10941e6814f038a)) (q (w 0x1c8c27184b3009e 0xa5c230412f898a 0x3020bdc75504ee 0x1d540bd825b0066) (w 0x13e423e812f0212 0x1482230c4af09c6 0x5fa23ec5b50b02 0x13c230417f8216))) (q (q (w 0xb8407784250e46 0x11da230c4c505ee 0x175c0c583af0e96 0x174c39c81510d9a) (w 0x8fc12d86ef006a 0xe8c228875502f6 0x1a9435380fb0212 0x154409786a30d5a)) (q (w 0x20dc330817f0aa6 0x15043338425009e 0xb84183830908c2 0x2e2097c3d505ee) (w 0x154427c40b982e6 0x138c414417b8842 0xeec00e8238875f 0x12bc25981c5077e)))) (q (q (q (w 0x8e621a8436803b 0x5421cec3390739 0x216400443bb8b72 0x4be097865c886b) (w 0x106c085801d0f01 0x10fc11483bc803b 0x76262801c8217 0x11e221bc24d04f9)) (q (w 0xa5c12d44618552 0x19b2262c26f04e6 0xc9c38f44cb8ac2 0x106c15843278662) (w 0xcc60ea86228563 0xb1c0d787491059 0xb0e16183a0835f 0xeaa279c41109f1))) (q (q (w 0xeae19981df0b4e 0x13e2282c6610cfd 0x1416282850b8836 0x14a61cd80750f15) (w 0x150635487eb0d09 0x1b641d384ad08f9 0x198428284f50cfa 0x13843804505897e)) (q (w 0x164e10182148b03 0x199c271840f09e1 0x105433944f18ce2 0x1b2c07245b98cde) (w 0x12fc256866d0c4e 0x199c20c866e81cb 0x7c60f882048ba3 0xa942c245d38a76))))))))) (q (q (q (q (q (q (q (q (w 0x19722c2c5070a72 0x91c2b445fd83da 0x15a62d685a90ade 0x21422d4c1db0b35) (w 0xed42f245ad89be 0x1ee0f6855500f6 0x1a8a1dac1cb0ca1 0x1aca311c6a707de)) (q (w 0x14a32bc65707fa 0x35202ac0dd00aa 0x8a43bc40d586fe 0x7d61f081f481bb) (w 0x1fac33685290c79 0x6c1df45298cda 0x6e02382310176 0x150429282af0e59))) (q (q (w 0x1b3a2a0c6a90692 0x139438040198032 0x1b3e27586f28d97 0x213a085c4170215) (w 0x153c1c046d987c2 0x7e261801e8703 0xf0a375c4db0e89 0xf7438143c389b6)) (q (w 0xd8e26d83628ddf 0x1e82379c37b10ed 0x1c03547038a9e 0x16e0fb805a800f) (w 0x14940b5870b0891 0x13e41d987fb0476 0x148425882eb0512 0x12fc3e284ad0682)))) (q (q (q (w 0x77c22b406b8aa6 0x1e13d800682d7 0x1a8a0fbc5510e15 0x38c29443b387ba) (w 0x11f203ac0750fd6 0x1d2071c509066e 0x19c291407581ce 0x14c026861480cf)) (q (w 0x1b6410e822304d6 0x163c2c882470ada 0x7542e481b702de 0xad41cf829f00ce) (w 0x38c192827d0526 0x107c25680e50b6a 0x1f943d8863d0fd6 0x194427880750206))) (q (q (w 0xe9c4338555097e 0x197418483070cda 0x1f92033c3090cce 0x19b403380e58ba2) (w 0x17da033c3070612 0x155420c84f503da 0x144433e81f707be 0x1ec1838309097e)) (q (w 0xc1c336406780ce 0x5bc2a9866482df 0x4ba033c0670612 0x1a94353817f0766) (w 0x6a437b8425009e 0x4be1d7817b0cce 0x9aa0bfc20d01e1 0x19d20f6c0c3050e))))) (q (q (q (q (w 0xdf4031406780ce 0x12cc2cf80c283ef 0xe3a106c4bf0e02 0x199c38a807501c6) (w 0xd24157839b0722 0xc2425f855305ee 0xad6043863280eb 0x5bc03380751101)) (q (w 0x214106816f0b02 0x217a03ac06702de 0x1d418486670aa6 0x7cc147407582de) (w 0x1a141a483a1058e 0x21c31b83090ab6 0x5bc03380850cc6 0x5bc2ad85e500ea))) (q (q (w 0xc240f98540841b 0x19c33180870c6e 0x834263816f0722 0x19c04280df00ea) (w 0x1d60b7855b02de 0x193c04385550a09 0x1444183830902f6 0x37e03a813100ce)) (q (w 0x37c1838309025d 0x1a1206fc075097e 0x1d406f83090f4e 0x1962033c067010a) (w 0x19ba03ac3e307d6 0xf8c34040df87ee 0xc2c033412f8d06 0x7ce397884a82f7)))) (q (q (q (w 0x4fa106c5090b69 0x9ca147c3a5080a 0x15540824349857e 0xdf62078764820b) (w 0x1c21d7c23304f9 0x10f42d5406580ca 0xd0438a83a1055e 0x1eb40db40718aae)) (q (w 0x5ec33443b38af6 0x107e187867487bf 0x10f625884b30fb1 0xbaa00fc01f09f1) (w 0x132419d844985b2 0x11f6027875288af 0x13c60ab8159041d 0x201a282c1d50a45))) (q (q (w 0xec2291c4c9069e 0xc4433e4529843a 0x15461b987fe8a83 0xe84071882304f9) (w 0x192071c3410992 0x2340c980090076 0x640f285c9059a 0xdac0b187f905de)) (q (w 0xb6422b85250a46 0x208c264827d0a12 0xaba00cc3410742 0xfa409740658682) (w 0xd0415780e2825f 0x796187854081c7 0x1ce0398169001d 0x9aa0b4c04d04e5)))))) (q (q (q (q (q (w 0x26c32e436b886e 0x114c122820687d3 0x10de04a82ec848b 0x1972229c0a5017d) (w 0x107413940318062 0x372291c22d009e 0x107409f45258972 0x19cc1fd8666827f)) (q (w 0x9f429286e687f7 0x148c22b826f052e 0x149611684c9009e 0x20122a0c0710d89) (w 0x156c07145538132 0x62071c5410d8a 0x1b14071855b00ca 0x8dc1e040198a82))) (q (q (w 0xc343424065822a 0xc3433340e38d52 0x1e5a2abc66d0a83 0x21f22bdc0c3076e) (w 0x6242774581808e 0x16ae25482fc8313 0x57a2dac2690011 0x55c13b82c108da)) (q (w 0xbb42a982ea82bf 0xcde19b881a8aa7 0x15e22e4c81704b1 0xbf2033c69d00ce) (w 0x18a2bcc3770496 0x15cc33a406386ee 0x174636586690ae7 0x9f22f2c0af0011)))) (q (q (q (w 0x12fc39045f7852e 0x15ce2ad85730c9f 0xb321a0c3410ba1 0xb1433480711046) (w 0xe841cd82af06e2 0x1c62ad85730682 0x199c157c3170cd1 0xcde1b88336858b)) (q (w 0x9f21a0c4a30b55 0xcdc03887eb00c6 0x12b435d40718ab6 0xc0c190838c866f) (w 0x3641d6432185fe 0x182c30686cd0b6e 0xe8c280845101da 0x12f417e40d9885e))) (q (q (w 0x124427740ed8966 0x200a1c6c5c10fda 0x1ca428c86cd091e 0x19aa1c6c38d0bfe) (w 0xe1c36443ad87be 0x1354016853087bf 0xd1c1cc402d89fa 0x1b415180ea8733)) (q (w 0xcfc3f4406d85fe 0x3661f080d881d7 0xf862a78379073d 0x961e580250791) (w 0x19821e4c3b50b45 0xa0c1cd44918ac2 0x13f40c884728a63 0x64621783dd08a2))))) (q (q (q (q (w 0xdc42adc3350735 0x168e05687368ae7 0xf5c1e9818308d5 0x8542ae821a8b57) (w 0x9fc0bb8366842b 0x1a1b3c3cf0786 0xddc40b400786fe 0xf3e1b8881686ff)) (q (w 0xa1408b801304d9 0x9b63b983b902ce 0x1f7a2aec09905e1 0x151c09945c18136) (w 0x1b4c3ce88788267 0x1b4c06945d18e5e 0x138c1be40d38e5e 0x9c4116880486fb))) (q (q (w 0x19661c2882a8bff 0x1e4a331c49901b5 0x10943b2467d85ae 0xcd419f85f68d07) (w 0xbf234ec39b073e 0xf4e27583d3054a 0x1aee27582550fa9 0x9f2161c33f0585)) (q (w 0x15ce09a82c30ae6 0x6d2364c3711055 0x91c2b786010cc6 0x180621787f30b9e) (w 0xbba2aec22f0ab9 0x1ac33b4663812a 0x9dc13d835280d7 0x1c0614c82ce8def)))) (q (q (q (w 0x1baa119c2331029 0xf0a063c191018e 0x7540fd85190dca 0x31c0c5821b0432) (w 0x17a063c4fd085e 0x2ea02fc279068e 0x73c10741918122 0x83e2618448839f)) (q (w 0x143c3a085030f81 0x11b21a3c5990a7a 0x6562468483032a 0x1b8c012c3470049) (w 0x103c27c43478e72 0xebc21f8400881f 0x92441382588803 0x10fe16b82fc8493))) (q (q (w 0x1b42224c6bb04f9 0x11b614d82970daa 0x1612159c2b30ebd 0x174a0f8c4e903e2) (w 0x7c2241c54509d2 0x60c1eb41f18a8a 0x13ac12783a5080a 0x9aa0c1c46708d6)) (q (w 0x9dc41943d78082 0x11ae27480c888cf 0xb2a12bc2571001 0x7e20cfc19f0ac6) (w 0x1c6423841f98132 0x2064030880c8597 0xbac03e832280c3 0x11062a1844080fb))))))) (q (q (q (q (q (q (w 0x17e002809100bd 0x1472048c0ad0181 0x996405830304ca 0x9ca0b2c1650521) (w 0x12fc03342c18582 0x1d603a865680cf 0x38a082c4bf0209 0x155432740e383ca)) (q (w 0x123627287a883cb 0x3720acc1590e49 0x158c0d740dd898e 0x1962678064835f) (w 0x11b21e7c2dd079d 0x137c122446d870e 0x95612a83d2848b 0x154a1e4c1310791))) (q (q (w 0x3cc02a43d3899a 0x3ce2b187f480ab 0x15420bdc17b0ced 0x194225fc54b0a1a) (w 0x9dc1aa41af835e 0x131e1ff866686ab 0x1e0206dc4fd01b5 0x1e8a281c4210abe)) (q (w 0x25c426450f89fa 0xe9420286fa8a3b 0x25c0df453d89d6 0x13a41bc8816837f) (w 0x15461ba855a8a87 0x19722a9c5c90681 0xa7c43740398072 0xe8406081ed05f6)))) (q (q (q (w 0x217c164804d073e 0xd541c741ed881e 0xb261cf83a1063a 0x6421aac49b092d) (w 0xe640c34191808e 0x33419c8322871f 0xb6419a8162819b 0xa3c116826c8673)) (q (w 0x1bd2136c4cd074a 0x1f22147c2d9066a 0x134404d81f90026 0x7e6057882e8137) (w 0x1e640fc88570011 0x2a416f84028733 0x100e04a80c285bf 0xf2e22a811f0795))) (q (q (w 0x14da11ac23505d9 0x12a42a94455894a 0x944026886a892f 0x1014136455385fe) (w 0xa0614082ec84db 0xba234c27b08d1 0xa142fb402f8546 0xa8e20e86f904de)) (q (w 0x9f22adc78d0cb9 0x14ea1bfc3cf06fe 0x1a42273c4e70a1a 0x21b43ad453b8656) (w 0x8d22c2c2d70b8e 0x2bc12b4599867e 0x199c1ab86728b8f 0x174e02087b88b93))))) (q (q (q (q (w 0xe0c234464f8296 0x1a4610e86d88caf 0x332015c4a70055 0xd0c1cd40cd86ea) (w 0x145429482ec8687 0xf5c0044375864a 0x2ea1ebc6ff049e 0x1c3a28ac1910f2a)) (q (w 0x62443946d1867e 0x135c34c418983be 0xc741d044d989b2 0x133417946d5873e) (w 0x7f40ff871e85e7 0x43e08781be83fb 0x7fe194832f0c55 0x802008c0110011))) (q (q (w 0x139a0aac1550b2a 0x1dfc2d5420186e6 0x137433582550626 0x113c28785f90dc6) (w 0x19b41e886690652 0x129c25484c30cf2 0x111433b85490ac2 0x138c1e2810509e6)) (q (w 0x19cc169866f0822 0x7cc0428374820b 0x95608186cd0bda 0x1f821b9c561081d) (w 0xdcc077402b8056 0xe821b9c3070cda 0x86c192818b08c2 0x6dc24f81d505ca)))) (q (q (q (w 0x173c2b0856f0366 0x7cc2b483b10bb2 0x6ce21783f30206 0x6cc0f9c7cf0cb9) (w 0x1b2c33b88670ca2 0x17c22441b38cde 0x1f3400481d70952 0x2f41db80a90ac2)) (q (w 0x6cc04287cf1102 0xac3c386730de6 0xb4c08283730cd6 0x6ce0f2867680bf) (w 0xac02f87670cd9 0x41417083730cd6 0x2a42fa80088057 0x19a416b84c3015e))) (q (q (w 0x1d6c398405f8056 0x26433e410585ae 0xb4c12b8105002a 0x17c16b837d0986) (w 0x19aa00ac02b0cd2 0x19b400a805f861a 0xac334837d0cce 0x138c01586690f8e)) (q (w 0x40c39783b2802b 0xac19285d08057 0x16441aa877a8057 0x21c11281b7048e) (w 0x416199810303be 0x542af82d50029 0x1b343698458802b 0xcf411a41d7885e)))))) (q (q (q (q (q (w 0x52c05e422584fa 0x6d41d485a6846b 0x18142fc856f09f6 0xccc04381df0a36) (w 0x95e3e8850e836b 0x22169c531073d 0x17943b842d58f86 0xb84054877085c3)) (q (w 0xb96056838885c3 0xd5612f875b0179 0x7ac42b84330285 0x6f21b9c7510126) (w 0x204c32e41bd8ace 0x1ef43d5823486eb 0x9a60e98268846b 0xdf639884bd0fb9))) (q (q (w 0xe72091c1230c3d 0x7de2a3813303ee 0x12941a081e3092d 0x1b9406d41e386f2) (w 0x1584063439d8a02 0x83e19a820e8753 0xd1a07bc0f70729 0x1e8c37685f90556)) (q (w 0x136c228842f07ba 0x92155c4fd0746 0xaac19683930596 0xe8c26d850106c6) (w 0x114421784fd07ba 0x3ec0c583cc804b 0x1b342ee87f308e6 0xaae1ee860b0c1e)))) (q (q (q (w 0x53c0c5811d0899 0xb2e0278425079a 0x13e427a84c10851 0xc2ff432d802a) (w 0x12c410487a9098a 0x8b420c80150f26 0x13943eb4347903a 0x5860b0873486c7)) (q (w 0x11a21c9c37104f9 0x1f417743b189d2 0x1f6284833b0992 0xbaa0f5c1eb0cb9) (w 0x9e410643b3875e 0x4440f481c0841b 0x7e00f865c8223 0x143a0e0c3dd0de1))) (q (q (w 0x832012c0250dca 0xa0c3cf420d8676 0xf3605680bc84f3 0xb921e8c0950eb1) (w 0x92c21542e58496 0xfce2e5826887bb 0x14e21e9c22d07a5 0x19720bec46502fa)) (q (w 0x61c1c440938126 0x9221c4c65904fa 0x1972124c27b0706 0x1b943ab41a7834e) (w 0x1334200440f8a02 0x104604c85988803 0x10ae1f0854f08d9 0x1972222c0af0e55))))) (q (q (q (q (w 0x70c32e41c5838a 0x7860f0865c8387 0x19720f4c1e90cb9 0x6a405141c7838e) (w 0x22e045865c8147 0x197204bc0970cb9 0x133c32e444d89a2 0x426084865c88b3)) (q (w 0x19720dcc1b90cb9 0x45432e41a5834a 0x45e0d48116822b 0x197208dc1a90235) (w 0x10cc32e41bb8376 0xa9e153865c8867 0x1972230c5770cb9 0x1eec32e44658fc6))) (q (q (w 0x56e0d4815a892f 0x197224fc5db0cb9 0x167c32e40ff81fe 0x13162ba865c894f) (w 0x1972050c0a10cb9 0x208432e44cf8f32 0x138e2f1865c89a3 0x1972279c79b0cb9)) (q (w 0x20fc32e40838106 0x1426370865c89f7 0x2012287c8310cb9 0x1c9c32e45318352) (w 0x151e42b865c8a73 0x19722b3c7ab0cb9 0x6a442a408f811e 0x15d6421865c8ad3)))) (q (q (q (w 0x19722bbc7030cb9 0x16c32e413b8276 0x7600e865c80b7 0x197203dc07b0cb9) (w 0x10f432e45958b82 0x196032865c887b 0x5a246c48d0cb9 0x140c32e40178352)) (q (w 0xeee0d483ba8a07 0x19720b2c1a902c9 0x147432e428f851e 0x9b60d4826c8a3b) (w 0x19720dfc1bf0cb9 0xe6432e409b8136 0x43e087865c8733 0x19721b9c3730cb9))) (q (q (w 0xdf432e4235846a 0x446088865c86fb 0xe7a0d4c1a907a5 0xda40fe43d38ac2) (w 0x3f40db41fd86de 0x1c7c11181d686d3 0x10bc36984ff064e 0x34618f80d083af)) (q (w 0x1fd40e985cb0761 0xeca111c379073e 0x122218fc2d7099a 0x20941eb4327891e) (w 0x16ec3ab436f849e 0xb5c36e43b1865e 0x9443b187f08767 0x1b443cf875a87af)))))))) (q (q (q (q (q (q (q (w 0xb5c2b884a307ae 0x1cca15fc2bf044e 0x1e7c0468009015e 0x15f417643d7857e) (w 0xf5c17784a306fe 0xc8a1bfc2bf05ae 0x9f41b8882b00fe 0x128c252857906fe)) (q (w 0xb5c15f83d705de 0x13bc2b585e880ff 0x19dc12b81c0857f 0x95e33c866f0ce6) (w 0xcd413e80a90609 0x421bfc07f067e 0x46174826b0052 0x44178822f0bc9))) (q (q (w 0x61c18283770682 0xcd416b827d03a6 0x461bf807f067e 0x174c32785090179) (w 0x34c2f44029899e 0x1fe0ef81cb09de 0x13a428683830a6d 0xc161f1802c85d3)) (q (w 0x7121a0c0190759 0x17820e2c4a30966 0xdfe1bc83e10506 0x2ee02080af0175) (w 0x1cc20e2c1c50019 0x13e21d6c0950ffa 0x921ebc55f0842 0x97a210c3290626)))) (q (q (q (w 0x106402844898862 0xedc0e284a70026 0x12cc27c87cb0186 0x147c225400d801a) (w 0x13fe04a8270894f 0x142605f820b0861 0x44c1e0816d0041 0x44e284853e8043)) (q (w 0x19d40b6c0190cd5 0x76441e83668a13 0x19dc17c845109fa 0x17cc2b7866b0ce2) (w 0x1ce42d785e90da6 0xb4427785e70dc6 0x19e433a845305ae 0xc9422583c101f6))) (q (q (w 0x217426684b90042 0x19cc284860705ae 0x44c11f83db0ca2 0x207c25884b505ae) (w 0xa7c126875d0012 0x101413b826b0542 0x148c1398419082e 0x44e116881d0412)) (q (w 0x45403284a7038d 0x2440f80210226 0x133413b824d0eba 0x105c13584b9097a) (w 0x8b440e820904e6 0xcc1f480be80cb 0x101416b806504b6 0x824116826b04e6))))) (q (q (q (q (w 0xb9c05f4113903a 0x101416b825b0066 0x824116826b04e6 0x14620e3c81d00ca) (w 0x96e0d886770932 0xa7e31381df0ced 0x17cc2b7808504b6 0xed427785e90da6)) (q (w 0x110c33a82d709b2 0x207c0b28437085a 0x19413e8113038e 0x9cc1ed8419080a) (w 0x12e411684cd0a46 0x19640e820905b2 0x14c4089c4190ce9 0xd4a0b2c22d0132))) (q (q (w 0x1bf42c541c78506 0x192c30380f506c2 0x96e19781df0dd2 0x74c0e38165103d) (w 0x112a0b2c2d900ca 0x1be40838705050a 0x12e411684cd027e 0x19d2083c06505b2)) (q (w 0xb5c0b28095068e 0x14fc3504107820e 0xc6c101835b06ba 0x5c428982390862) (w 0x38409e8479018a 0x754328818f0a2a 0x76430a80d30ce6 0x17bc2bf856f0bba)))) (q (q (q (w 0xed427785f30bd2 0x5c07d84d907b6 0xf1c28984a0802f 0x77423c847710e2) (w 0x15fc06985dd027a 0x211c2f985e90bde 0x1a94353861b031e 0xf6c1da80170caa)) (q (w 0x2e07d800b09b2 0x5e34f830f0d55 0x8422583c10016 0x82416884b50962) (w 0x71c17383250552 0xae414d829303a6 0x8b425c87730532 0xadc14b826d099a))) (q (q (w 0x207416c828304fa 0x50c08382d700ca 0xf2a005c81d05ce 0x76c0d8859b093a) (w 0x17cc2f3856f0e72 0x1a9c317884703be 0x861da86550d4a 0x40424e83cb0b2d)) (q (w 0x3160db81b101fa 0x18b2069c18d03dd 0x15bc06281df061e 0x13bc2f387390be6) (w 0x77c197856a81c3 0x1894070863481f7 0x13bc2f480fb0c66 0x5c26c83b50042)))))) (q (q (q (q (q (w 0xf6c20b84050046 0x6a421b8009010a 0x8b4005879f103e 0xb6403281d305ae) (w 0xa8a005c107103a 0xb6425c822d099a 0x5e032881d0412 0x12e413780dd0bed)) (q (w 0xd7c204847681bb 0x3e4070c18f08a2 0x1ae435a86210c6e 0x3f6335865b0d52) (w 0x41e35f865f0edd 0x2c06e84190a11 0x19410482d7045a 0x2e00b881d05b2))) (q (q (w 0x14441a780fd020d 0x4ec0e340dd864a 0x37615480dd020f 0x3743358019020d) (w 0xa6413783db080a 0xadc14d82b9052e 0xfa4141834704fa 0x74c00b800b09a2)) (q (w 0xb6416b820900ca 0x207411684b1097a 0xb3c0b686f68017 0x3ec34f40178506) (w 0x1aaa032c6950c5a 0x1d0c032830f0042 0x5c135824d0043 0xed427785e90046)))) (q (q (q (w 0x74c1b5401789b2 0x58c1168339067e 0x157440e80090082 0x1b5a06ec4cd0016) (w 0x17a401080fb8572 0x21426c801709de 0x5e1da80410046 0x71a010c40504a5)) (q (w 0xbfc1358743063a 0x104057825107ba 0x41c03a8016820f 0xcc3b082ce802f) (w 0x9bc37b82830067 0x1d620e85250a46 0x8413882a7002e 0x207400480dd0082))) (q (q (w 0x13fc0b184cd0aba 0x1d200bc22d0016 0x207400480dd0082 0x13fc0b184cd0aba) (w 0xca03ac22d0016 0x207400480dd052e 0x58c14184cd0aba 0x96c3b040338016)) (q (w 0xaa43a182cf0d7a 0x196c31b86a90506 0x4ae0bf812a8277 0x34c02a81d502e9) (w 0x16f4216852b0bba 0xd841ca87470b86 0xda069c0f9031e 0x34c32586e90256))))) (q (q (q (q (w 0xa7431080fd0d7e 0xa4c15c82990dee 0x1ad431b865b0276 0xf6c20c86a90d72) (w 0xa9c154803304de 0x841928271010a 0x41c00b866b0082 0x157440e800901ba)) (q (w 0x2c27f8163099a 0x9ca019c075045a 0x10400b80330226 0x1574116881d0012) (w 0x9ca00bc00b099a 0xd5c00b40338f2a 0xd423e40378cea 0x10400b841704de))) (q (q (w 0xfac4014035845a 0xc3c329869900ca 0xd433683b509b2 0x84137833b04a2) (w 0x21427f804104fa 0xb1c0b1828304e2 0x157420b8033056e 0xdc00b881d099a)) (q (w 0x24116800b054e 0x133440e800b0aba 0x5e01e80fa8017 0x962010c0ad0711) (w 0xce2728363079e 0xd61318291030d 0xce00a827b0065 0x57201bc10910f5)))) (q (q (q (w 0x3e13b800f00d2 0x90a01ec44304f9 0x68c08080c50242 0x6dc249849d0342) (w 0x18e2032c3ed0362 0x146a034c1ff0a76 0xaa03ac32503be 0x9443f840c587f2)) (q (w 0x131405080090e9e 0xb5c2ba800b087a 0x11342f587308143 0x19ac05082d707d2) (w 0x78406880828143 0x1134279800903d6 0xfa41e684610a72 0x3461f483b68107))) (q (q (w 0x34404182370141 0x13ea050c66b08c2 0x54c32840d38a92 0x7cc18b867481bb) (w 0x133c07cc6690cce 0x3ee050866b0cda 0x3ec07ec5470011 0x139c23440fb8cd6)) (q (w 0x3e2080c4e908d6 0x28407d866d03f2 0x1bfc00440a18cd6 0x3ee18c866681f3) (w 0x3ec020804701f9 0x19c207ec0a10cd6 0xc5438d410787d6 0x7a40874109817e))))))) (q (q (q (q (q (q (w 0x2bc2678008821f 0x28433581090152 0x135c338410981fa 0xfa408486c28227) (w 0x1e4409141098142 0x3f408480c28243 0x4261b2863c81fb 0x121a08ac115037d)) (q (w 0x24c02d4123815e 0x54012868080b7 0x9634286870cfe 0x10bc18987890d15) (w 0x97c293412b855a 0x4ac18986888277 0x12341ed80150062 0x4ac18987688257))) (q (q (w 0x1a3a095c03109f6 0xc4012812b0626 0x19ac05080fd0732 0x1724189868c804b) (w 0xc407e80250d72 0x139415840258142 0x3f401286750257 0x79433a40258cd6)) (q (w 0x19ac07e80250cee 0xcac02d8636804b 0xc9401881e50d1e 0x16c1b9806880b7) (w 0xc407e866b004a 0x139428140258142 0x3f433580250cea 0x16e07e8674804b)))) (q (q (q (w 0xb52034c0d10105 0x1d9a041c5470ace 0x992034c0690732 0x541ba80bf097a) (w 0x9aa068c48d09ca 0x4f617d84670e02 0x4f407683230069 0x10a42238137019e)) (q (w 0x34425b84bd034a 0x138c08a81bf0866 0x140418015091a 0xd4404b83cd021e) (w 0xdcc0f287d308c2 0x3b2002c4fb0abe 0x112c13b846704b2 0x10a425d81b90782))) (q (q (w 0xf34002839908ca 0xc04b810f0fa6 0x12343e5855f00d2 0x16c00a81e509f6) (w 0x2841c8866b004a 0x140698674800b 0x2f2002c0fd0cd6 0x30a012c143014e)) (q (w 0x19d2012c0250866 0x152410a403586ea 0x21ec01a81a50cea 0x142bb86c4806b) (w 0x1b140024035806a 0x1a600a867080b7 0x14041c5870ce9 0x46427882128143))))) (q (q (q (q (w 0x3fc0e184590f6a 0xedc06180bd0026 0xd443d800505ee 0xdd42ca80a08027) (w 0x2401f80c2806b 0x4c01b8035034e 0x107c0024013804a 0x2426280a0804b)) (q (w 0xd63d383b7099e 0x13401a85610019 0x1e2006c7a70186 0x199c2b08035803e) (w 0x1ca01bc00d000a 0xbc440783af057a 0xa3c28781bb0232 0x125c0c280830ace))) (q (q (w 0x3fc040855b0326 0x7ac00282f7016a 0xdc00981e103d2 0x1ce11a80bd076e) (w 0x1a3a040c3d50009 0x28600280370b0e 0x30c04d83b700a1 0xdc1ea80a080a3)) (q (w 0x1cc050c051000a 0x340504073801a 0xe5c007827c8143 0xec1be849f0466) (w 0x1134061828f0086 0x84405083d50cd2 0x7ac002803700e6 0x3400981e103d2)))) (q (q (q (w 0x23c04d8526801f 0x142b080830186 0x71201bc00f001a 0x19a201dc7e5028e) (w 0x5142d980b5011e 0x156a039c1e905ee 0x23c041409b829a 0x80c00282f7016a)) (q (w 0x1cc04d81490432 0x141db80c3017a 0xdc01d808103d2 0x36009800d001e) (w 0x3e04087cb0e7d 0x4c0f482050431 0x7c3628674806f 0x1c3400680050cd2))) (q (q (w 0x4c007803703c2 0x19d4006805a801f 0xd7c3bb82b2806f 0x1a4c30c81ff09fa) (w 0x7c012403b8c56 0x754002803b0062 0x19b42fe867703d6 0xee006866c804b)) (q (w 0x340028025060e 0x1fba012c013001e 0x190433c84fd0eea 0x16e33682f70652) (w 0x12c071801f0cf5 0x19b418680c3009a 0xe424b81fb00b6 0x19dc0ea8005004a)))))) (q (q (q (q (q (w 0x3c00680130bfa 0x1724186866c801f 0x34002800f006e 0x3c2a48036801f) (w 0x242628540803f 0xec01883b70912 0x19c2012c00505ee 0x146c2fc86e30f82)) (q (w 0x940ff867909fa 0x7542378565002a 0x342fe867703d6 0x7c3208013001e) (w 0x4e00282f70076 0x4c339855f0ce9 0x1401d830f001e 0xa411a8050801f))) (q (q (w 0xa433d4013801e 0x14009830d060e 0x14740a54013801e 0x4c007809d017a) (w 0xe72006c00d0cda 0xfa42c3400f86da 0x19d2009c005001a 0x19d200fc0130f1e)) (q (w 0x19e4009801f0f96 0x1403c85c8803f 0x1c72012c00d07d2 0x34002802507aa) (w 0x4c33a40258026 0x3a40f087e68027 0x444101859301e2 0x174c0608429004e)))) (q (q (q (w 0xf1404980ab03ce 0x22c012800908de 0x12cc3f2800d012e 0x4c2b087cb09ea) (w 0x158401a8004804f 0x7433740298026 0x341f486670052 0x1ec33b83a90ac2)) (q (w 0x76012801f0026 0x19442d280570c89 0x7433081ed10be 0xf6c01382c90552) (w 0x1f9433b85610752 0x11bc228801300f6 0xbdc00f852d004a 0x137c00683e90126))) (q (q (w 0xc1c38d401d800a 0x3400e80050cda 0x3601f8650800b 0x1600280690025) (w 0x21fc14f80550c4d 0x7dc19286150c7a 0xf2c09981ed0702 0x14ac39c866d048a)) (q (w 0xe8c37785cf0b8a 0x13842a48511000a 0xcb4337806909be 0x129423784e10ca2) (w 0x13e41ed873f0982 0x17242a486650a92 0x18c2009c309060e 0x76319863b018e))))) (q (q (q (q (w 0x19e433880c701c9 0x54077825d0b92 0x4e183866d0026 0x4e009856102dd) (w 0x7e054826510b1 0x40c0ef80870c01 0x1b04313885f0cde 0x172400286710cce)) (q (w 0x9600a84ed0a92 0xcb40fc822b0011 0x12a400f802500ba 0x542a4873f09f2) (w 0x11bc009866b09ca 0x1084336401f8b92 0x19c433783a9004b 0x7c33c80150f66))) (q (q (w 0x199c009866b0b92 0x9e1b283b0803f 0x1ba014c313003d 0x6640ac8077053a) (w 0x1ab2018c04302ae 0x19b201ac5610a92 0x7c12e84e503c6 0xa401a8721002a)) (q (w 0xd633c80130cd6 0x41413e81d10c4d 0x19b44338033026a 0x7c12e80050442) (w 0x19ac2af83d70ca2 0x13e423785b90026 0xce00f83130abe 0x158433980250ce1)))) (q (q (q (w 0x139400a8131065a 0x7c12e80130cd6 0x4ea012c033006a 0x5405680910f6e) (w 0x5405487b6806f 0x190c1d486488073 0xeaa01dc0150c8e 0x243fe801d056a)) (q (w 0x142b083a90246 0xe401a852d002a 0xe9c009866b04ba 0x10bc01286510442) (w 0xc4c336801f07e2 0x760198673003e 0x7e09580370c89 0x1304012c7cd0cd9))) (q (q (w 0x7401480338cde 0x19aa009c0130cd6 0x4e009817b0366 0x5405682650121) (w 0x177c290401d89ca 0x6cc2ab866a8053 0xaa4070403580d6 0x93400b826b0c2a)) (q (w 0x19e441d80090082 0x5e00a867109c2 0xde14382670185 0x2407a85d30c79) (w 0x189c01b883b002e 0x180c035866b0cda 0x17242ae84f907b6 0x9f4330865104ba)))))))))) (q (w 0xa4192820d0dce 0x12c401a83570016 0x19c2aa87b1095a 0x19a433b81b309da) (w 0x178026 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15099961385),(2,52),(3,1013423726283423879),(5,15369674953),(6,9195020328),(7,314474553079777633937241112607),(8,123709488275657),(9,2039893),(10,2040039),(11,2039932),(12,139102516093015),(13,73753035317191153860919429),(14,1121524414750015647),(15,9187446932589746356254),(16,1108003719524982943),(18,136905573982304),(19,314474552489378214395135647773),(20,5192923331761572848961158626582738),(21,8458292204962251379404155581276201),(22,38388007003778938716012600),(23,126457260597391),(24,6383285097968618750085),(25,136903626883168),(28,136903627702419),(29,616566680943039407821396115486),(30,1139541013222342862),(41,47189460025189667374672626098035130385),(47,14362091593),(48,9187478466036428349572),(49,1153045214095073481),(50,487335527000788921866500850143328215572500),(52,2039910),(54,67103315804720627518144646),(56,16980386007),(58,14020520860264572559389),(62,9335052420825128517766),(63,2535600817613114880779129767362589),(68,10537312390),(72,14429708424),(81,7822122130718134927413),(89,999917328266420359),(91,1085494518890438791),(92,7748791630851748451635522859499567),(93,118210990080135),(98,8458292204962140572838923757592617),(100,1148553161084747948),(102,9224385467181551575197),(106,9445746389467654250646),(107,74357793311820262300000297),(108,314474553264290111771061764137),(109,14020097521898996146236),(110,1044931881580167208),(111,125352446599209),(114,136904297971784),(117,1153045213960839369),(121,132506252460233),(123,106389051217826614903824401),(124,1040449724912550020),(125,13422764129),(128,77380661294733387281973420),(131,126451958226985),(132,86869942214751),(133,1085493418036633764),(137,15436030071),(139,774711505958502453),(141,1026915284114505781),(144,1080973871396167761),(148,9150634525732254580777),(149,136904567349417),(151,1080990367828877417),(156,136904768676053),(170,283758665448914974),(173,1135011021691519029),(175,628946386297930151885490462885),(176,8560320682279919001733),(180,1044949476249731217),(181,15385147554160190070813),(185,14093884496544902029359),(190,633902378359595188228338614447),(192,1031448024156020871),(193,76775645059170552631640265),(195,981902929958609095),(196,2576175541247943450299891802611741),(200,110511455912069),(202,633902075796053850299794325710),(207,1085498367919530129),(215,132506252288040),(218,20771662180297450013018200686637498397),(222,74357498236005668173193351),(224,13134644792563942072388),(227,9298167940976811319452),(228,8560320698775009263749),(230,1153054010859249821),(231,1144019321397559454),(233,123709689569481),(235,69288544861295081010345010651770241068),(236,11363757331797856657444),(248,1148557008570081487),(250,13134568225872583925796),(254,4685900878472496381983),(256,9445881510652964200638),(258,17114325164),(259,108203214782563847118823494),(260,13490077833),(263,1121520016971964612),(267,140750240481341),(271,107599010100150317097787465),(273,1153061707440644297),(274,8043739796118229385349),(281,1031448024021835924),(291,3481957),(292,9408947489558740263112),(298,69290329743051972336763571926949339177),(299,76776087785531364015308868),(308,8560302679977648242821),(314,222657145061452),(316,959381633353982085),(319,113945870734198511432958029),(320,990909030037299348),(325,66498779337645890406162580),(330,933445177517486532621052477519),(335,138548934582325),(341,7768779433092911835847965144834149),(343,14228070473),(344,136905708314793),(345,106389641527148872808505361),(351,2535600817613114880782979064832020),(352,8892375591354986168456),(353,1153054010859233485),(354,14228717689),(357,5050817694288225641233514119356517),(361,140752589668557),(367,140202833797267),(368,127008492937348),(370,118211393167519),(372,1153061708313092311),(374,120960574849172),(377,8449599695888791928980),(378,9445881522748330311893),(383,122060220711062),(386,314474553374970580061743726648),(399,8449599697538193727694),(400,628947897159989211547749826710),(403,13208422760010325221414),(408,11811676221),(411,138003139313814),(414,121510330744989),(416,139102583201879),(417,1153045214564884637),(418,74357830281905344559308966),(420,8560302672830822645896),(426,14295416966),(436,93089501971846010809688084),(439,1040449725382860996),(447,140202833797325),(453,140202162692255),(454,309521583812353561069726695480),(455,68010268689594547875405981),(457,1013432526134952140),(470,73752887671172173986603165),(471,1031444175731146949),(473,1148536116775346377),(475,1212551),(477,70126110014145709307101237),(478,1062977070777794724),(481,14093884498193834369086),(484,37783396483985286678093865),(488,117111747322013),(489,136904298971344),(491,16712081577),(492,13208332683068834390054),(494,968387732828618887),(495,140202699579596),(496,140202833797328),(500,14295408692),(505,70126220946838673094656133),(506,125357748330601),(509,131954818097257),(512,72846304058987637320040653),(513,14295474312),(517,1148550411634450633),(519,314474553079777631738687561757),(520,123709353992325),(533,140202833797327),(538,9127903364),(539,120960574849181),(543,1108007568553976006),(544,1148557009375371469),(546,1040449725718405255),(548,8523409191831168762060),(550,16443416628),(554,9445881518900643741918),(555,139102919499972),(557,1711436585125765173),(563,1144037465621373086),(566,1153061706769506511),(570,1035937873579024425),(577,9408979025751919280343),(578,1040453574143418569),(584,136904298799273),(586,117111478624413),(597,38388007003775639510040632),(607,1148550411634614491),(611,109959283810345),(613,17249017952),(617,38388006967746293205008422),(622,14093884498193632993367),(635,9371954918371362455710),(636,17181909224),(640,14093884498193834369118),(642,9445872513900345131069),(645,140754200338601),(660,107601666449312979251273769),(665,115457101795695840645996606),(666,8560329699926614810760),(670,1040457422434017446),(673,1148541614467727495),(680,1153045214363558047),(681,8191322753158381486225),(684,1139543212715376797),(686,1098995421161267333),(692,954848892909838389),(694,3514653),(695,3547445),(697,1153054010859249877),(701,13221658770),(703,3547433),(704,117111478468741),(705,1026930674324283433),(706,1139534415213011078),(710,309521885637763895933809229853),(717,6247130727656345772875137815838726),(718,14363033721),(720,13422764119),(721,123709488152735),(724,6247130727656345772873487743090694),(726,108202919607636519910301769),(728,3449175),(730,8560226109437932355718),(731,3449191),(732,136904834941028),(735,3514721),(739,127008023134343),(740,16711024712),(741,1040455223679312073),(742,1013431426824708302),(746,1026930674324349033),(750,3481969),(765,16577634437),(768,309519165776233357734404456468),(772,140754200223957),(785,8855464099249048592480),(806,17046642807),(811,77380661402831324217827543),(817,1098999269653364893),(830,1121514519011033236),(833,1121531561441304745),(840,13134969046239419998249),(846,1153045214564884679),(856,14093884494344469831742),(859,139653412757623),(861,1040455223410835663),(867,15034138745),(868,1108009218089869462),(870,3416421),(871,1071983720276877513),(873,3416445),(874,140752589643984),(876,13134545706772720951337),(877,140202833862860),(879,1044947826982305928),(881,3383679),(884,10671546500),(887,107599010140683813456879657),(889,127008694263967),(895,127008023060627),(899,8560248631284561150085),(900,1108007568553975958),(906,1153054010859290825),(907,17247993968),(917,1040449725718405270),(920,73752887671172173986431108),(924,3383655),(925,9002993009801110864020),(926,222105241501740),(927,17114800372),(929,139103053717710),(934,118207634522244),(935,14429642884),(938,70126110207819738898301060),(939,14020097521897922011165),(941,117107988676740),(942,14295408774),(946,136905708339413),(947,14228717665),(949,732891939054749636707565772838),(950,10537205893),(952,1040453574142902404),(958,131956697178221),(961,9187541525778134745284),(962,8855464086055177527368),(975,120960574890117),(977,14020088513050473963612),(978,14020088513050473570349),(983,1098996520874180756),(991,14429520007),(992,14093884496544566927454),(994,140754200477909),(1005,12685000861),(1010,16712007905),(1016,1108003720128938134),(1019,136904298971356),(1023,9445881521099398504670),(1028,1139528917520589001),(1029,1108003719927685270),(1031,1098995421161300116),(1032,1148544913002610895),(1035,1108007568553951367),(1053,135803981824147),(1056,1035953266741813289),(1059,13872496543863264444457),(1062,11342610565),(1065,1085491219550249117),(1068,1204360),(1070,16644751479),(1072,14430150803),(1073,13208765042928458195045),(1074,14295302277),(1075,15100870713),(1076,118211795378312),(1081,1711437685778645052),(1082,14295474326),(1087,85767611654165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570541,get4 s2570541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xf0a009c0130cd1 0xaac26981410662 0x47422880170596 0x1a0c258855d0776) (w 0x2c02784250986 0x198a01ac0050026 0x1d5c28b8631064a 0x1a8c26e860b0da6)) (q (w 0x13f42618005006a 0x12440058451002e 0x4e433586830962 0x18c201ac013084a) (w 0x182c3698757092a 0xd421786a309ba 0x109424881390cd6 0x4c00b80050016))) (q (q (w 0x48407b403588a2 0xc94025863f0c2e 0x15ec17780c3014e 0x1e0c3148875012a) (w 0x16fc25784b10eae 0x1844158841b0da6 0xd7c26e867f0c16 0x4c2618005061a)) (q (w 0x10b401a845108de 0x18c201bc017085e 0x182c3698757075a 0x7c16b83650a02) (w 0x1401b866b0256 0x10bc01a80130986 0x11bc3be4037802e 0x132c2854043802e)))) (q (q (q (w 0x1a8a01bc0370086 0x158433f8471055a 0x1d943e282b107b6 0xbbc10e84b10382) (w 0x4c261801705da 0x18bc2b0821a8087 0x11c423982ad0316 0x10c04a862907ca)) (q (w 0x145c0ea81df064a 0x17e42e285d70a32 0x10e0098005002e 0xec3f2841b0c89) (w 0x137406080ab0c86 0x184004866b007e 0x4c00b808d0132 0x1cc42b0850a8077))) (q (q (w 0x2405382db0c86 0x130c42683b7017a 0x218c17e403f8026 0x19ac272801f05ae) (w 0x4c01d803f06be 0x14041ac873908de 0xd401b80430dc6 0x7e00b84fd08a2)) (q (w 0xd941b680250cd5 0x10c3718501003e 0x4c2618035006e 0x7e228801709fa) (w 0x9600984c30049 0xcd413e86e901a9 0x1fdc16985fb0c7a 0xdb433685610f8a))))) (q (q (q (q (w 0x7ec1ac80250cd6 0x4c00b83c30a02 0xc9414f851a804b 0x14442b087f70686) (w 0x19b40098005002e 0xd600b84fd06b2 0x2f414f808500c9 0x126c17c80a510ea)) (q (w 0x219c07282410b5a 0x4c28880350cda 0x15bc1f3845109b6 0x18342db85b10c26) (w 0x7c32886cd0dde 0x9430586d30f4a 0xd6002801709fa 0x1bbc01a80330cd5))) (q (q (w 0x14012860b0d9a 0x9600f8651002e 0x2bc33e82370011 0x2c43a80950072) (w 0x1b4c3ab866f0c4e 0x42428080d90c16 0x1416b8139003a 0x194426d8013002e)) (q (w 0x199a00ec025003e 0x364019c66f0016 0x74335835f061a 0x136c00f8651004a) (w 0x543388013002e 0x2542fd8730802b 0x10543e284b10986 0x76009855f09f2)))) (q (q (q (w 0x4c2af860900bd 0x5433980150b92 0x1544003827c803f 0x67c30a40078586) (w 0x87c08f842d00a6 0x91c2b683d903ea 0x16242c785910e72 0xe8c081863d036e)) (q (w 0xaec1e982a50b72 0xc94003827d0526 0x20ec17580850012 0x17ec11d8731041e) (w 0x189c33682c310ce 0x130c00f8005002e 0xf5c328825d003a 0x10541ed87c50962))) (q (q (w 0x157c304866b09f2 0x542e480690026 0x1444002801d053e 0x542e4825d002e) (w 0x1cfc33c80150ce6 0x22003c0130986 0x1942009c8690f7e 0x1f40c34015829e)) (q (w 0x5e12882d71012 0x194200ec3410cd5 0x13a432b401f8846 0xd604f8224804b) (w 0x92201bc2770801 0x141c241403989d2 0xc600180308077 0x40201fc4d50311)))))) (q (q (q (q (q (w 0x1c33a4043840a 0xa62648028800f 0x1942025c2550055 0x674328404d832e) (w 0x14e203865080a3 0x194202ac41d0ca1 0x104c3284057881a 0x13e027865080b7)) (q (w 0x1942022c0450ca1 0x49c328405d824a 0x186086865080bf 0x1942024c0490ca1) (w 0x4c4096406582a2 0x1a6098811680cf 0x1a2035c131084d 0x1be1df83b902ce))) (q (q (w 0x14d2039c04f04dd 0x1144324077858e 0x1ee228830480f3 0x1e42e388610011) (w 0xc5c0e5866905ae 0x206217804a80fb 0x16d2041c00d0025 0xe940c1829b037a)) (q (w 0x93c27586cf080a 0x2042f48846810f 0x9f2045c3f70396 0x1840e4408f9012) (w 0x9aa029c053074a 0x6ac3004093838e 0x8dc3d74097835a 0x27600680c08137)))) (q (q (q (w 0xbe17f802f01e1 0x1a2041c0030105 0x13408d406982be 0xb0200ac065002a) (w 0x21a026c229082e 0x3404440658dfe 0x1daa043c0bd0182 0x164018408987ee)) (q (w 0x118c236848a8063 0x15c02e834480b3 0xe0c01e82f480af 0xee0f8803b0e86) (w 0x9f201ec4a308a9 0xc2012c02506fe 0xb3410080430416 0xf841bf82e104fa))) (q (q (w 0x92021c3790856 0xe413e40258856 0xcd40e940398856 0x3ac36d839f0736) (w 0xe84146827c80bb 0x22031c0630daa 0x19b2006c00d008a 0x943354045862a)) (q (w 0x96022854f0616 0x16c039823101f1 0x27e29e805f049e 0x10e2a782230085) (w 0xc2c3358045004a 0x12d42868448804b 0x29626b82be8143 0xe2012c0250cd1))))) (q (q (q (q (w 0x942a5837f0446 0x1ffc1bf80a08073 0x9401c854b06f2 0x19a4022830b0cd6) (w 0xf7c00b82fc804b 0x5e16b84e91012 0x1d74054800d0185 0xb5c27480830602)) (q (w 0x18406e4039804a 0x19b2022c04900aa 0x1df4238404981f6 0x81429f844f0cee) (w 0xaa414182cf0062 0x1ac25282730ce6 0x1e7c2ae822f008e 0x1241d980170016))) (q (q (w 0x35c27785ef0bba 0x205c05480670012 0x13a4276838b0602 0xe40e5802505ae) (w 0x133404d40178226 0x5c24280fa8063 0x16200bc66d004a 0x1cea02cc2590252)) (q (w 0x117c408803d05d2 0x1534064819b00b2 0x2a400480990062 0x13b421f8301102e) (w 0xe401282d709d2 0x81c3374059802e 0x157401e844f0ce2 0x1ce405480090a9a)))) (q (q (q (w 0x210411f84ef0bce 0x1c2440b82fd0226 0x13a402c84850016 0x5c01c81cb05ae) (w 0x19da00bc005004a 0x5c16b85430b0a 0x152c1a1403d804a 0x2040628673053e)) (q (w 0x2404c80310cde 0xb5c2a1800105be 0x12fc02140598a22 0x104408986bb04fa) (w 0xb7c2f4800909de 0xb5c2a1800100b2 0xffc01e8025002e 0x4433380050072))) (q (q (w 0xa2000c025002e 0x11041a585450076 0x19dc00bc2d70a0e 0xe1c1c1827d004a) (w 0xebc17940298002 0x21d401a874c8073 0x41bc866c806b 0xb5c1f4880e8077)) (q (w 0x5f43ed403d889a 0x203c1458289094a 0xa042a6809505da 0x19b2021c34d012a) (w 0x41bc80598632 0x1a0419780a480cf 0x2bc18182510c52 0x23404c80090b8e))))))) (q (q (q (q (q (q (w 0x9416b84e9010a 0x1e141c6408d80ce 0xbb410e82270cfe 0xe0c13e80250072) (w 0xe60338001070e 0x16043cf82fb0125 0x26e03386668127 0x13c43480930011)) (q (w 0x20c01a809b044e 0xe0c13e8379004a 0xa42888001070e 0x124c247858c806b) (w 0x11d401b85828127 0xdbc13c8008806f 0x89c16b85c70dfe 0x5a4159861c8143))) (q (q (w 0xe42f881c70b7e 0xcbc26b808d09de 0xd641e486310d5e 0xf4411381cb06f2) (w 0xe0c13e80a100d6 0x940058001070e 0x135c045403989da 0xe40ef86310c66)) (q (w 0x26c00583d10142 0xe0c13e80170ce6 0xe60128001070e 0x19fc081809300fd) (w 0xcbc046880f099a 0x13a4021862903be 0xe1c1c1827d05ae 0x940e580670002)))) (q (q (q (w 0xac33740438072 0x72c08984ef0bd2 0x2c1e8840b053e 0xd401480390086) (w 0xe1c1c1827d002e 0x210200bc0250002 0x19cc01b800b0816 0x9f4012801707fa)) (q (w 0xd400083870706 0xe0c13e8025007a 0x601d8001070e 0x12b406640178cf2) (w 0xda2012c2dd0d92 0xddc18f402983ba 0x1e43ad403586e2 0x158c2b940378106))) (q (q (w 0xee2b181cc8073 0x1141de81610895 0x93c1f9403d80aa 0x9e07a80268087) (w 0x1a2018c0990061 0x105c026810b008e 0x1d3c006876c808b 0xd2006c0870152)) (q (w 0xba01ac3770b9a 0x2741aa404d83f6 0x1762a7805c80cf 0x8c403083490079) (w 0x5c335403d80aa 0x77421d8872802f 0x7600e867680ab 0x2240bc81770059))))) (q (q (q (q (w 0x1b8c2f9857f02e6 0x72c26a84ef0bce 0x14d2016c4fd000e 0x1a62e5806183a6) (w 0x14ba03fc69105d5 0x21e22e811f064e 0xfa012c025071d 0xfe003842f07de)) (q (w 0x22633580110cd1 0x1b8c3d281fd0f81 0x17a42f3827f0da6 0x11441f1807b09de) (w 0x22e27e800709aa 0x10e4358853304e9 0x12c0ec81550e7a 0x13543378103005a))) (q (q (w 0x17cc2b785e909fa 0x1c06f85e70dc6 0x32c058806c805b 0x19ac03b866c8097) (w 0x1d52036c04f07b6 0x93c2e5801104d2 0x13c036869b0d4e 0x19c400383f507b6)) (q (w 0x8640e7821a80db 0x1de37980510ac6 0xe9402b80070002 0xdc401a405789d6) (w 0x19ca01ac05305c2 0x19ac036866d00ae 0x13c03440538ce2 0xf6c2ea86230d2e)))) (q (q (q (w 0x15e00383ef08de 0x15c335809f07f5 0x15e003805308de 0x604038803d0869) (w 0x1a64357812f009e 0x11bc1f780570d4a 0x86a029c00700a6 0x1442b1807702b6)) (q (w 0x144400380010076 0x15e038867680a3 0x16c030405180a2 0x1443394061809e) (w 0xc5c34540518cd6 0x6bc2b185730d02 0x19ac00380510d66 0x172c03040518cda))) (q (q (w 0xb5c01b828a80c3 0xc940ea81d70cd2 0xa5422d80b90c4e 0x1df401f87a301b6) (w 0x1b8c23780610cde 0x1e942f785dd0bce 0x13bc2f486d309fa 0x14c02b800709aa)) (q (w 0x199a01bc0510cd6 0x19ac030803700fa 0x1c00b8671000e 0xb1400340378cda) (w 0x19ac01b809f006a 0x19a01ac66d0ce2 0xde31e80790dd2 0x30c3ae805f0029)))))) (q (q (q (q (q (w 0x1684027805b00f2 0xc2c3348035000e 0x1a00ac007006a 0x54005803f8b42) (w 0x16740034015806a 0xd417b801500a3 0x8bc07c40158ce2 0x16c127844500e6)) (q (w 0xf141878014806b 0xc3c0034053800e 0x17e07d800680b7 0x19aa030c3c5002a) (w 0xd60298061006a 0xd4029c3150cd1 0xd600383c5002a 0x174030c6c7000d))) (q (q (w 0x176335803f0cf2 0xdc019829f001d 0x5433681af0ce6 0x6402e840300b6) (w 0xfc027825d000e 0x1443358007003a 0x4a006c00d001f 0x19a416b84c90aba)) (q (w 0x1c007804f062a 0x561c880070092 0x19cc00f87070025 0xc54154840f0cd2) (w 0x189c31e802706ca 0x19e4027800d0122 0x19c4003800f0002 0x12400a8677006a)))) (q (q (q (w 0x6d2009c391000e 0x95c3be809705c6 0x28c045803d0cde 0x19cc43f83330c7a) (w 0x4404880c310b2 0xbdc02781af0112 0x1c401a86710d6e 0x433c805709fa)) (q (w 0x19b40068627000e 0x19a006c00f0026 0x3c04180790e9a 0xc5c0068666801f) (w 0x36003800f0cd2 0x1e7c135829909ed 0x3e1278485045e 0x3e2008c04701f1))) (q (q (w 0x15a405f40138086 0x2c0298006802b 0x166a00fc66d0033 0x12ac01481fb042e) (w 0x11ec27b85590cee 0x9ac1ee847f0902 0x21404a8755047a 0xc2f9856f0176)) (q (w 0xd6423380410046 0x13bc12880af05fe 0x4326800d0396 0x19ba013c01f000e) (w 0x1ebc10e80298db2 0x1c5c2824035801a 0x1d5c2d4842d0cee 0x19bc313810303ea))))) (q (q (q (q (w 0x214003800d0396 0x15bc3f884a3006a 0x19b42f486d30d9a 0x7c19b80230be6) (w 0x179c39c86e3010e 0x193400681cb09de 0x2bc17f83590002 0x9c00a800704a2)) (q (w 0x179c3718739010e 0x340e5864d09de 0x2bc17f83590082 0x11bc003800104a2) (w 0x19c400382f7002e 0x19c4014800c802b 0x54035826f043a 0x13b40208251003e))) (q (q (w 0x193427785e90d9a 0x1c00681cb0002 0x9ac023874e802b 0x128c12582b71016) (w 0x1d7421b87af067a 0x7e003805305ae 0x19a4264875d0f5d 0x189c3ab83150cee)) (q (w 0x19bc36c821d003e 0x17a436986cd0032 0x72c000864d09de 0x1a00cc007001a) (w 0x132401a401f862a 0x7c334875d0016 0x19cc31e808b0cee 0x13bc2f486cd0032)))) (q (q (q (w 0x340e580010c9a 0x1c17b8017000e 0x2e33680150ce2 0xa941ee86cf0479) (w 0x11143b8832108ce 0x93c2758003015e 0x56029866c8007 0x4437f8009001e)) (q (w 0x1c000800b0006 0x1c5403a86268017 0x17a4369803b0ac6 0x72c000864d09de) (w 0x3e0058007001a 0x19cc31e808b0ce1 0x72c33b84fd001e 0x2c038800d000e))) (q (q (w 0x6600382f7002e 0xdbc337877d0a51 0x15c27e800f00ca 0x193427785e90d9a) (w 0x1c00681cb0002 0x2c00c85cb03a6 0x2e00382f7002e 0x3e003800d020e)) (q (w 0x4413782310cdd 0x1bfc12780030012 0xfdc1ed8001001e 0xe003800d0016) (w 0x18c0ca80b70025 0x3cc2b182c706ee 0xf6c1fe86730006 0x1c000800d0016)))))))) (q (q (q (q (q (w 0x1bc13080908007 0x12bc1c2801b05fe 0x105c010827d0946 0x1c000800d008a) (w 0x2e00182e5015a 0xc543348457011d 0x3e00182e5000e 0x15418a802d0cd1)) (q (w 0x1b6410e800f0cee 0xc073866f0ce2 0x17a4366800b0da6 0x432681cb09de) (w 0x3e336800d000e 0xcc3a184c900fd 0xb9412e800d05ae 0x1b3433b80530006))) (q (q (w 0x340e584ef0bd2 0x4600380010c9a 0x2cc2a9804b0011 0x140431383590322) (w 0x19c433680110eae 0xc056800f0ce6 0x179c37185e90da6 0x193400681cb09de)) (q (w 0xbdc00b80070002 0x1cac00a4009800e 0x1c00180ad0012 0x3e1bd80248013) (w 0x189c02b816b0111 0x17a400485a3001e 0xbdc00681cb09de 0x43268003015a)))) (q (q (q (w 0x2c4204009800e 0x1c00683fd0ce6 0x8410486de8017 0x2c27586ff049e) (w 0xe004800307b6 0x15c02c40098ece 0x2e0018667000e 0x19b2007c00300bd)) (q (w 0x22c339800f0072 0x72c00086790016 0x19c431e8007001a 0x19b401d86268023) (w 0x17a4334800902d6 0x72c000864d09de 0x44009c007001a 0x18f4005808b0ce6))) (q (q (w 0x433c800d0396 0x19ca008c671000e 0xbc2b181fb00f6 0x19b42d1837b0d3a) (w 0xc00681cb001e 0x19c400380010cf2 0x560058011015a 0x19cc1bd804d0785)) (q (w 0x5400480130cda 0x179c37180030016 0x340e5864d09de 0x19c400380010cf2) (w 0x4a004c011015a 0xb82008c00b0072 0x1d7401882330726 0x2042e386bb0cde))))) (q (q (q (w 0x193427785e905ae 0x1c00681cb0002 0x44339800b0012 0x1c007866d055e) (w 0xc26380030cce 0x74000c007001a 0x40304003800e 0x2e18880068013)) (q (w 0xcc429829f0055 0x17a4004800b0cce 0x72c276885d09de 0xc2888007001a) (w 0x2633980010cd6 0x2404083110065 0x13bc2f480030cd6 0x72c00084ed10ba))) (q (w 0x1c2ce8007001a 0xffc01940038002 0x34003800307ee 0xc000859c8007) (w 0x5000e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h32 h44 h58 h64 h80 h91 h92
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3924 u12 12) u27 27) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u96 := (R (R (R Z4050 u27 27) u32 32) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2570541 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1574 u27 27) u32 32),Z2674,Z3877⟩,⟨(R u65 Z447 65),(R u101 Z1932 101),Z2904,Z4107⟩,⟨Z897,(R Z2219 u108 108),(R u57 Z3112 57),Z897⟩,⟨(R u85 Z1166 85),Z2418,Z3517,(R u85 Z1166 85)⟩⟩,⟨⟨Z87,Z1726,Z2691,Z3915⟩,⟨Z505,(R u101 Z1996 101),(R (R u57 Z2929 57) u58 58),Z4132⟩,⟨Z946,(R u101 Z2313 101),Z3205,Z946⟩,⟨(R u57 Z1242 57),(R (R Z2487 u80 80) u108 108),Z3665,(R u57 Z1242 57)⟩⟩,⟨⟨(R u76 Z176 76),Z1773,Z2793,Z3971⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z2049,(R u121 Z2974 121),Z4167⟩,⟨Z1016,Z2367,Z3291,Z1016⟩,⟨(R Z1336 u92 92),Z2592,Z3763,(R Z1336 u92 92)⟩⟩,⟨⟨(R Z296 u69 69),Z1848,Z2839,Z4041⟩,⟨(R Z718 u80 80),Z2117,(R u121 Z3026 121),(R Z718 u80 80)⟩,⟨(R u85 Z1106 85),Z2389,(R u96 Z3309 96),(R u85 Z1106 85)⟩,⟨(R u96 Z1527 96),Z2651,Z3833,(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u96 Z1588 96),Z2678,Z3881⟩,⟨(R u76 Z486 76),(R u101 Z1937 101),Z2909,Z4116⟩,⟨Z923,(R u44 Z2225 44),(R u121 Z3137 121),Z923⟩,⟨Z1180,Z2426,Z3563,Z1180⟩⟩,⟨⟨(R u65 Z116 65),Z1750,Z2696,Z3949⟩,⟨(R u76 Z542 76),Z2011,(R u121 Z2933 121),Z4138⟩,⟨(R (R Z983 u81 81) u91 91),Z2341,Z3209,(R (R Z983 u81 81) u91 91)⟩,⟨Z1288,Z2551,Z3712,Z1288⟩⟩,⟨⟨Z183,(R Z1787 u33 33),(R Z2802 u117 117),Z3977⟩,⟨Z622,Z2055,(R u121 Z2978 121),Z622⟩,⟨Z1034,Z2371,(R u96 Z3297 96),Z1034⟩,⟨(R Z1340 u92 92),Z2615,Z3778,(R Z1340 u92 92)⟩⟩,⟨⟨Z336,(R Z1865 u108 108),(R Z2855 u117 117),(R (R Z4054 u27 27) u91 91)⟩,⟨(R Z771 u80 80),Z2161,(R u121 Z3037 121),(R Z771 u80 80)⟩,⟨(R u85 Z1110 85),Z2398,Z3325,(R u85 Z1110 85)⟩,⟨(R u96 Z1537 96),Z2655,Z3859,(R u96 Z1537 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1647 96),Z2682,Z3885⟩,⟨(R u76 Z496 76),Z1957,(R u57 Z2920 57),Z4122⟩,⟨Z927,(R u44 Z2231 44),Z3158,Z927⟩,⟨(R u96 Z1213 96),Z2435,Z3569,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1754,Z2765,Z3953⟩,⟨Z551,Z2030,(R u121 Z2937 121),Z4144⟩,⟨Z989,Z2346,(R Z3233 u64 64),Z989⟩,⟨(R Z1311 u58 58),(R Z2567 u58 58),Z3719,(R Z1311 u58 58)⟩⟩,⟨⟨Z190,Z1800,Z2811,(R (R Z4018 u27 27) u91 91)⟩,⟨(R Z668 u69 69),Z2064,(R u121 Z2982 121),(R Z668 u69 69)⟩,⟨(R Z1040 u92 92),Z2378,Z3301,(R Z1040 u92 92)⟩,⟨(R u85 Z1481 85),Z2630,Z3784,(R u85 Z1481 85)⟩⟩,⟨⟨(R Z400 u80 80),(R Z1869 u108 108),(R Z2880 u64 64),(R (R Z4058 u27 27) u91 91)⟩,⟨(R Z775 u80 80),(R Z2167 u108 108),(R Z3099 u108 108),(R Z775 u80 80)⟩,⟨(R u21 Z1130 21),Z2409,Z3341,(R u21 Z1130 21)⟩,⟨(R u96 Z1541 96),Z2659,Z3863,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2687,Z3907⟩,⟨(R u76 Z500 76),(R u101 Z1986 101),(R u57 Z2925 57),Z4126⟩,⟨(R Z932 u81 81),(R u44 Z2240 44),(R (R Z3180 u58 58) u64 64),(R Z932 u81 81)⟩,⟨(R u96 Z1222 96),(R (R Z2483 u80 80) u108 108),Z3644,(R u96 Z1222 96)⟩⟩,⟨⟨Z160,(R Z1760 u97 97),Z2770,Z3959⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z2044,(R u121 Z2942 121),Z4162⟩,⟨Z1000,Z2359,Z3259,Z1000⟩,⟨Z1319,Z2588,Z3756,Z1319⟩⟩,⟨⟨Z285,(R Z1814 u97 97),Z2815,Z4030⟩,⟨Z694,(R u121 Z2096 121),(R u57 Z3002 57),Z694⟩,⟨(R u85 Z1062 85),Z2382,(R u96 Z3305 96),(R u85 Z1062 85)⟩,⟨Z1507,Z2646,Z3827,Z1507⟩⟩,⟨⟨Z406,(R u101 Z1891 101),(R Z2885 u64 64),(R (R Z4064 u27 27) u91 91)⟩,⟨Z792,Z2196,(R (R Z3103 u92 92) u108 108),Z792⟩,⟨(R u21 Z1142 21),Z2414,Z3456,(R u21 Z1142 21)⟩,⟨Z1551,Z2663,Z3873,Z1551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1582 96),Z2675,Z3878⟩,⟨Z455,(R u101 Z1933 101),Z2906,Z4110⟩,⟨Z898,(R Z2220 u108 108),(R u57 Z3117 57),Z898⟩,⟨(R u85 Z1168 85),Z2420,Z3519,(R u85 Z1168 85)⟩⟩,⟨⟨Z88,Z1729,Z2692,Z3917⟩,⟨Z510,(R u101 Z1997 101),(R u121 Z2930 121),Z4133⟩,⟨Z968,Z2325,Z3206,Z968⟩,⟨(R u57 Z1245 57),(R u57 Z2490 57),Z3668,(R u57 Z1245 57)⟩⟩,⟨⟨(R u76 Z178 76),Z1775,Z2796,Z3972⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z2051,(R u121 Z2975 121),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,⟨Z1018,Z2368,Z3292,Z1018⟩,⟨(R Z1337 u92 92),Z2593,Z3764,(R Z1337 u92 92)⟩⟩,⟨⟨(R Z298 u69 69),Z1850,Z2840,Z4047⟩,⟨(R Z719 u80 80),(R u44 Z2119 44),(R u121 Z3027 121),(R Z719 u80 80)⟩,⟨(R u85 Z1107 85),Z2390,(R u96 Z3310 96),(R u85 Z1107 85)⟩,⟨(R u96 Z1529 96),Z2652,Z3835,(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1589 96),Z2679,Z3882⟩,⟨(R u76 Z488 76),(R u101 Z1938 101),Z2910,Z4117⟩,⟨Z924,(R u44 Z2226 44),(R u121 Z3138 121),Z924⟩,⟨Z1182,Z2427,Z3564,Z1182⟩⟩,⟨⟨(R u65 Z117 65),Z1751,Z2697,Z3950⟩,⟨(R u76 Z543 76),Z2025,(R u121 Z2934 121),Z4139⟩,⟨(R (R Z984 u81 81) u91 91),Z2342,Z3210,(R (R Z984 u81 81) u91 91)⟩,⟨Z1289,(R Z2562 u58 58),Z3713,Z1289⟩⟩,⟨⟨(R u76 Z184 76),Z1796,(R Z2803 u117 117),Z3978⟩,⟨Z645,Z2057,(R u121 Z2979 121),Z645⟩,⟨(R Z1036 u92 92),Z2372,Z3298,(R Z1036 u92 92)⟩,⟨Z1409,Z2616,Z3780,Z1409⟩⟩,⟨⟨Z344,(R Z1866 u108 108),(R Z2856 u117 117),(R (R Z4055 u27 27) u91 91)⟩,⟨(R Z772 u80 80),(R Z2164 u108 108),(R u121 Z3039 121),(R Z772 u80 80)⟩,⟨(R u85 Z1111 85),Z2399,Z3331,(R u85 Z1111 85)⟩,⟨(R u96 Z1538 96),Z2656,Z3860,(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2683,Z3886⟩,⟨(R u76 Z497 76),Z1958,(R u57 Z2922 57),Z4123⟩,⟨Z928,(R u44 Z2234 44),Z3167,Z928⟩,⟨(R u96 Z1216 96),Z2437,Z3570,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z129 65),Z1755,Z2766,Z3954⟩,⟨Z556,Z2031,(R u121 Z2938 121),Z4150⟩,⟨Z990,Z2348,(R Z3234 u64 64),Z990⟩,⟨(R Z1312 u58 58),Z2579,Z3733,(R Z1312 u58 58)⟩⟩,⟨⟨Z261,Z1801,Z2812,Z4024⟩,⟨(R Z669 u69 69),(R u57 Z2067 57),Z2999,(R Z669 u69 69)⟩,⟨(R Z1041 u92 92),Z2379,Z3302,(R Z1041 u92 92)⟩,⟨(R u85 Z1487 85),Z2641,Z3786,(R u85 Z1487 85)⟩⟩,⟨⟨(R Z403 u80 80),(R Z1870 u108 108),(R Z2881 u64 64),(R (R Z4061 u27 27) u91 91)⟩,⟨Z779,Z2168,(R Z3100 u92 92),Z779⟩,⟨(R u21 Z1131 21),Z2411,Z3372,(R u21 Z1131 21)⟩,⟨(R u96 Z1542 96),Z2660,Z3864,(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2688,Z3909⟩,⟨(R u76 Z501 76),(R u101 Z1987 101),(R u57 Z2926 57),Z4129⟩,⟨(R Z934 u81 81),Z2299,(R (R Z3181 u58 58) u64 64),(R Z934 u81 81)⟩,⟨(R u96 Z1223 96),(R (R Z2484 u80 80) u108 108),Z3645,(R u96 Z1223 96)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1761 u97 97),Z2771,Z3960⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z2045,(R u121 Z2943 121),Z4164⟩,⟨Z1007,Z2361,Z3260,Z1007⟩,⟨Z1332,Z2589,Z3759,Z1332⟩⟩,⟨⟨Z287,(R Z1817 u97 97),Z2823,Z4031⟩,⟨Z696,(R u121 Z2100 121),(R u57 Z3010 57),Z696⟩,⟨(R u85 Z1066 85),Z2383,(R u96 Z3306 96),(R u85 Z1066 85)⟩,⟨Z1517,Z2647,Z3828,Z1517⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1895 101),Z2897,Z4103⟩,⟨Z883,Z2214,(R (R Z3104 u92 92) u108 108),Z883⟩,⟨(R u85 Z1156 85),Z2415,Z3458,(R u85 Z1156 85)⟩,⟨Z1553,Z2664,Z3874,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1583 96),Z2676,Z3879⟩,⟨Z459,(R u101 Z1934 101),Z2907,Z4111⟩,⟨Z920,(R Z2221 u108 108),(R u57 Z3118 57),Z920⟩,⟨(R u85 Z1169 85),Z2421,Z3521,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1732,Z2693,Z3943⟩,⟨Z512,(R u101 Z1998 101),(R u121 Z2931 121),Z4134⟩,⟨Z969,Z2329,Z3207,Z969⟩,⟨(R u121 Z1268 121),(R u121 Z2516 121),Z3707,(R u121 Z1268 121)⟩⟩,⟨⟨(R u76 Z181 76),Z1782,Z2797,Z3973⟩,⟨Z618,Z2052,(R u121 Z2976 121),Z618⟩,⟨Z1027,Z2369,(R u96 Z3294 96),Z1027⟩,⟨(R Z1338 u92 92),Z2594,Z3775,(R Z1338 u92 92)⟩⟩,⟨⟨Z332,Z1854,Z2841,Z4048⟩,⟨(R Z723 u80 80),(R Z2142 u58 58),(R u121 Z3028 121),(R Z723 u80 80)⟩,⟨(R u85 Z1108 85),Z2392,Z3311,(R u85 Z1108 85)⟩,⟨(R u96 Z1530 96),Z2653,Z3854,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1599,Z2680,Z3883⟩,⟨(R u76 Z489 76),(R u101 Z1939 101),Z2911,Z4120⟩,⟨Z925,(R u44 Z2228 44),(R u121 Z3143 121),Z925⟩,⟨Z1189,Z2432,Z3566,Z1189⟩⟩,⟨⟨(R u65 Z118 65),Z1752,Z2753,Z3951⟩,⟨(R u76 Z545 76),Z2028,(R u121 Z2935 121),Z4140⟩,⟨(R (R Z986 u81 81) u91 91),Z2343,Z3211,(R (R Z986 u81 81) u91 91)⟩,⟨Z1290,(R Z2563 u58 58),Z3715,Z1290⟩⟩,⟨⟨(R u76 Z185 76),Z1798,(R Z2804 u117 117),Z3980⟩,⟨Z648,Z2060,(R u121 Z2980 121),Z648⟩,⟨(R Z1037 u92 92),Z2373,(R u96 Z3299 96),(R Z1037 u92 92)⟩,⟨Z1447,Z2618,Z3782,Z1447⟩⟩,⟨⟨(R Z349 u69 69),Z1867,(R Z2858 u117 117),(R (R Z4056 u27 27) u91 91)⟩,⟨(R Z773 u80 80),(R Z2165 u108 108),Z3052,(R Z773 u80 80)⟩,⟨(R u85 Z1112 85),Z2401,Z3337,(R u85 Z1112 85)⟩,⟨(R u96 Z1539 96),Z2657,Z3861,(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2684,(R (R Z3902 u27 27) u91 91)⟩,⟨(R u76 Z498 76),(R u37 Z1960 37),(R u57 Z2923 57),Z4124⟩,⟨Z929,(R u44 Z2235 44),Z3178,Z929⟩,⟨(R u96 Z1217 96),(R Z2459 u64 64),Z3608,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1756,Z2767,Z3957⟩,⟨(R Z564 u91 91),Z2042,(R u121 Z2940 121),Z4151⟩,⟨Z991,Z2356,Z3237,Z991⟩,⟨(R Z1313 u58 58),Z2580,Z3735,(R Z1313 u58 58)⟩⟩,⟨⟨Z262,Z1808,Z2813,Z4025⟩,⟨(R Z670 u69 69),(R u57 Z2076 57),(R u57 Z3000 57),(R Z670 u69 69)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2380,(R u96 Z3303 96),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1500,Z2642,Z3787,Z1500⟩⟩,⟨⟨(R Z404 u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2882,(R (R Z4062 u27 27) u91 91)⟩,⟨Z781,(R Z2169 u108 108),(R (R Z3101 u92 92) u108 108),Z781⟩,⟨(R u21 Z1133 21),Z2412,Z3451,(R u21 Z1133 21)⟩,⟨Z1544,Z2661,Z3866,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1712,Z2689,Z3910⟩,⟨Z502,(R u101 Z1988 101),(R u57 Z2927 57),Z4130⟩,⟨Z936,(R u101 Z2304 101),(R Z3183 u58 58),Z936⟩,⟨(R u96 Z1226 96),(R Z2485 u80 80),Z3653,(R u96 Z1226 96)⟩⟩,⟨⟨Z174,(R Z1763 u97 97),Z2790,(R (R Z3965 u27 27) u91 91)⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z2046,(R u121 Z2944 121),Z4165⟩,⟨Z1011,Z2362,Z3262,Z1011⟩,⟨Z1333,Z2590,Z3761,Z1333⟩⟩,⟨⟨Z288,Z1818,Z2824,(R (R Z4034 u27 27) u91 91)⟩,⟨Z697,(R u121 Z2102 121),(R u57 Z3011 57),Z697⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2385,Z3307,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1518,Z2648,Z3829,Z1518⟩⟩,⟨⟨(R u65 Z437 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2900,Z4105⟩,⟨Z894,(R Z2217 u108 108),(R u57 Z3106 57),Z894⟩,⟨(R u85 Z1157 85),Z2416,Z3509,(R u85 Z1157 85)⟩,⟨Z1569,Z2665,Z3875,Z1569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1587 96),Z2677,Z3880⟩,⟨Z478,(R u101 Z1936 101),Z2908,Z4113⟩,⟨Z922,(R u44 Z2224 44),(R u121 Z3132 121),Z922⟩,⟨(R u85 Z1170 85),Z2425,Z3524,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1749,Z2695,(R (R Z3945 u27 27) u91 91)⟩,⟨(R u76 Z539 76),(R u101 Z1999 101),(R u121 Z2932 121),Z4137⟩,⟨Z972,Z2335,Z3208,Z972⟩,⟨(R u121 Z1271 121),Z2541,Z3710,(R u121 Z1271 121)⟩⟩,⟨⟨(R u76 Z182 76),Z1785,(R Z2801 u117 117),Z3974⟩,⟨Z621,Z2054,(R u121 Z2977 121),Z621⟩,⟨Z1031,Z2370,Z3296,Z1031⟩,⟨Z1339,Z2607,Z3776,Z1339⟩⟩,⟨⟨Z334,Z1860,(R Z2853 u117 117),(R (R Z4053 u27 27) u91 91)⟩,⟨Z724,Z2150,(R u121 Z3036 121),Z724⟩,⟨(R u85 Z1109 85),Z2394,Z3321,(R u85 Z1109 85)⟩,⟨Z1533,Z2654,Z3858,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1605 u91 91),Z2681,Z3884⟩,⟨Z495,(R u101 Z1941 101),(R u57 Z2919 57),Z4121⟩,⟨Z926,(R u44 Z2229 44),(R u121 Z3144 121),Z926⟩,⟨Z1201,Z2434,Z3568,Z1201⟩⟩,⟨⟨(R u65 Z127 65),Z1753,Z2764,Z3952⟩,⟨(R u76 Z547 76),Z2029,(R u121 Z2936 121),Z4141⟩,⟨(R (R Z988 u81 81) u91 91),Z2345,(R Z3232 u64 64),(R (R Z988 u81 81) u91 91)⟩,⟨(R Z1310 u58 58),(R Z2565 u58 58),Z3716,(R Z1310 u58 58)⟩⟩,⟨⟨(R u76 Z187 76),Z1799,Z2806,Z4017⟩,⟨(R Z665 u69 69),Z2061,(R u121 Z2981 121),(R Z665 u69 69)⟩,⟨(R Z1039 u92 92),Z2374,(R u96 Z3300 96),(R Z1039 u92 92)⟩,⟨(R u85 Z1475 85),Z2619,Z3783,(R u85 Z1475 85)⟩⟩,⟨⟨(R Z352 u69 69),(R Z1868 u108 108),Z2859,(R (R Z4057 u27 27) u91 91)⟩,⟨(R Z774 u80 80),(R Z2166 u108 108),(R (R Z3074 u58 58) u64 64),(R Z774 u80 80)⟩,⟨Z1129,Z2402,Z3339,Z1129⟩,⟨(R u96 Z1540 96),Z2658,Z3862,(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 (R Z1656 u80 80) 96),Z2685,Z3906⟩,⟨(R u76 Z499 76),(R u101 Z1985 101),(R u57 Z2924 57),Z4125⟩,⟨(R Z930 u81 81),(R u44 Z2237 44),(R (R Z3179 u58 58) u64 64),(R Z930 u81 81)⟩,⟨(R u96 Z1219 96),Z2475,Z3620,(R u96 Z1219 96)⟩⟩,⟨⟨Z139,Z1758,Z2768,Z3958⟩,⟨(R u76 Z593 76),Z2043,(R u121 Z2941 121),Z4153⟩,⟨Z994,Z2358,Z3258,Z994⟩,⟨(R Z1314 u58 58),Z2583,Z3737,(R Z1314 u58 58)⟩⟩,⟨⟨(R Z270 u5 5),Z1811,Z2814,Z4027⟩,⟨Z671,(R u121 Z2093 121),(R u57 Z3001 57),Z671⟩,⟨(R u85 Z1060 85),Z2381,Z3304,(R u85 Z1060 85)⟩,⟨Z1506,Z2644,Z3826,Z1506⟩⟩,⟨⟨(R Z405 u80 80),(R u101 Z1889 101),(R Z2884 u64 64),(R (R Z4063 u27 27) u91 91)⟩,⟨Z786,Z2170,(R (R Z3102 u92 92) u108 108),Z786⟩,⟨(R u21 Z1140 21),Z2413,Z3454,(R u21 Z1140 21)⟩,⟨Z1545,Z2662,Z3868,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1724,Z2690,Z3914⟩,⟨Z503,(R u101 Z1995 101),(R u57 Z2928 57),Z4131⟩,⟨Z943,(R u101 Z2311 101),Z3204,Z943⟩,⟨(R u96 Z1228 96),(R (R Z2486 u80 80) u108 108),Z3663,(R u96 Z1228 96)⟩⟩,⟨⟨(R u76 Z175 76),Z1765,Z2791,Z3969⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z2048,(R u121 Z2973 121),Z4166⟩,⟨Z1012,Z2366,Z3263,Z1012⟩,⟨(R Z1335 u92 92),Z2591,Z3762,(R Z1335 u92 92)⟩⟩,⟨⟨Z291,Z1841,Z2837,Z4038⟩,⟨Z716,(R u121 Z2106 121),(R u57 Z3013 57),Z716⟩,⟨(R u85 Z1103 85),Z2388,(R u96 Z3308 96),(R u85 Z1103 85)⟩,⟨Z1519,Z2650,Z3830,Z1519⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1907 37),Z2902,Z4106⟩,⟨Z896,(R Z2218 u108 108),(R u57 Z3111 57),Z896⟩,⟨(R u85 Z1158 85),Z2417,Z3515,(R u85 Z1158 85)⟩,⟨Z1573,Z2667,Z3876,Z1573⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
