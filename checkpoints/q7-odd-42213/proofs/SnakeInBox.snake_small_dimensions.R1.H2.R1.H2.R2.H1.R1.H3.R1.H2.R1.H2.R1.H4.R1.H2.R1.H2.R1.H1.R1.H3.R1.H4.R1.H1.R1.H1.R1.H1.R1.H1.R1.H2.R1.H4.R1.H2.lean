import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (lf 286727) (lf 8560081976655523119240) (lf 15101206729) (lf 3408193)) (node (lf 95117487743109) (lf 846777897163456660) (lf 15101321423) (lf 3416479)) (node (lf 10256777031044682629126) (lf 1432179320012783646) (lf 1941613) (lf 12080300084)) (node (lf 53328528777241) (lf 12101532530700077023240) (lf 17249050817) (lf 53328528777241))) (node (node (lf 13221568645) (lf 12685025453) (lf 136903762026649) (lf 3244363)) (node (lf 44533509398537) (lf 12416524441) (lf 9445746397716005191840) (lf 85772107743256)) (node (lf 101715631349909) (lf 1581121) (lf 1958095) (lf 16643981379)) (node (lf 123708011454623) (lf 1695939) (lf 3227907) (lf 123708011454623))) (node (node (lf 1122313) (lf 11745419407) (lf 68725718605909) (lf 3211615)) (node (lf 29139004497941) (lf 68723839311931) (lf 130857454854342) (lf 136349911810076)) (node (lf 102815008776339) (lf 565315) (lf 2072825) (lf 15301640278)) (node (lf 1351717) (lf 15906480325) (lf 3375385) (lf 1351717))) (node (node (lf 110511187370119) (lf 11879702673) (lf 123709890863261) (lf 3309933)) (node (lf 99516339658901) (lf 139100906021021) (lf 128108608659625) (lf 14228414548)) (node (lf 86441664234464075638292494) (lf 8412670170696942895236) (lf 1153058409375531192) (lf 16644923512)) (node (lf 10847144907794593103878) (lf 53331750412305) (lf 3506473) (lf 10847144907794593103878)))) (node (node (node (lf 1335429) (lf 10994736881380318609442) (lf 1744981) (lf 3522881)) (node (lf 112711552868493) (lf 12819161239) (lf 1008928926708908190) (lf 3383707)) (node (lf 10671546515) (lf 12953575599) (lf 16980484325) (lf 13087801408)) (node (lf 35736342700049) (lf 8560262142083443769540) (lf 2105569) (lf 35736342700049))) (node (node (lf 2617319431) (lf 15906218149) (lf 136903761928345) (lf 3211601)) (node (lf 7674638256168252850316) (lf 106115288703129) (lf 1876069) (lf 10201251864)) (node (lf 7969714099905612644488) (lf 1441187619047702576) (lf 16040960233) (lf 123158724870216)) (node (lf 106113677893777) (lf 1053962173398220994) (lf 3326211) (lf 106113677893777))) (node (node (lf 40133852209159) (lf 1450033) (lf 68725987057741) (lf 3440993)) (node (lf 46732801155093) (lf 68723839311925) (lf 130857387475110) (lf 13087522846)) (node (lf 981886983818403986) (lf 1613893) (lf 2072805) (lf 16643981398)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 3490073) (lf 55528088969221))) (node (node (lf 110510650499205) (lf 12953460909) (lf 9298167940976811344076) (lf 3482023)) (node (lf 99516339626117) (lf 139101174472877) (lf 16712016101) (lf 15301640227)) (node (lf 8191210140627843072142) (lf 56630151028807) (lf 208915598770236) (lf 8191210140627843072142)) (node (lf 15503581351) (lf 12396576851988690042896) (lf 3260715) (lf 15503581351)))) (node (node (node (lf 1335443) (lf 1532079) (lf 1531274456545656852) (lf 3342663)) (node (lf 43432789794823) (lf 104465954029718) (lf 12986944728738600452128) (lf 105562780467216)) (node (lf 10330320810210796666888) (lf 12953575599) (lf 16980484269) (lf 12885778496)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 141304224555201) (lf 88521357631641))) (node (node (lf 9597689991) (lf 8707709976289488437388) (lf 6376104027) (lf 3342673)) (node (lf 10134659219) (lf 136902151184537) (lf 1603340847951945764) (lf 136349643374616)) (node (lf 7969822190145161560200) (lf 106115691421857) (lf 17248936113) (lf 138551887888456)) (node (lf 123705863905425) (lf 7315529805) (lf 3457285) (lf 123705863905425))) (node (node (lf 40133852209157) (lf 35737416605713) (lf 123709890978005) (lf 3391845)) (node (lf 46732801122309) (lf 68723570810909) (lf 66527500755017) (lf 125354929586206)) (node (lf 85837127663781805736280076) (lf 55531042021381) (lf 1876149) (lf 15772418144)) (node (lf 99517145063557) (lf 14966989007) (lf 3522845) (lf 99517145063557))) (node (node (lf 92919001391241) (lf 12953460881) (lf 53332690034775) (lf 3424633)) (node (lf 1237015) (lf 139100905906333) (lf 16712016041) (lf 16643981347)) (node (lf 35736342749213) (lf 98530627489893313900199942) (lf 1153060608667254972) (lf 35736342749213)) (node (lf 57727649128485) (lf 114912858284177) (lf 3391797) (lf 57727649128485)))) (node (node (node (lf 4630683653) (lf 4094042157) (lf 123709622493385) (lf 3490121)) (node (lf 927837191354310790) (lf 12416622745) (lf 123710025179297) (lf 9664380944)) (node (lf 84122774184073) (lf 12819325087) (lf 1648378493627121710) (lf 1597526)) (node (lf 88521357598865) (lf 12175328519692063703106) (lf 17248821441) (lf 88521357598865))) (node (node (lf 11208351879) (lf 11879702695) (lf 122060556427418) (lf 3490133)) (node (lf 29138736029715) (lf 12819341499) (lf 13208364209916567142438) (lf 116558702215196)) (node (lf 102815008792731) (lf 9445602264933595545760) (lf 1071986469257216176) (lf 126458065109076)) (node (lf 303139) (lf 7315628109) (lf 3326221) (lf 303139))) (node (node (lf 40134926082057) (lf 97318524493969) (lf 123709890928845) (lf 3539301)) (node (lf 117108257235091) (lf 106115557187741) (lf 66527500738601) (lf 12886237248)) (node (lf 8117414157133615939732) (lf 112713432342661) (lf 843863) (lf 15772467302)) (node (lf 8412526037914533249156) (lf 16040845519) (lf 3227943) (lf 8412526037914533249156))) (node (node (lf 15944059559941) (lf 169328817643540) (lf 53332689936415) (lf 3539321)) (node (lf 47830836387863) (lf 9298023808193998979228) (lf 893035) (lf 11274993704)) (node (lf 53328528793625) (lf 1035941177349128326) (lf 140753462083774) (lf 53328528793625)) (node (lf 10920940892388331929608) (lf 14027432137) (lf 3522869) (lf 10920940892388331929608))))) (node (node (node (node (lf 9518817198302440767492) (lf 8560118009301034123400) (lf 123709085524113) (lf 3440961)) (node (lf 112709673787525) (lf 12819308711) (lf 15101321375) (lf 3441021)) (node (lf 10268893331) (lf 12953575611) (lf 68726792429645) (lf 123157382692916)) (node (lf 35736342732817) (lf 12101532530700077006856) (lf 2105593) (lf 35736342732817))) (node (node (lf 11074117765) (lf 15906250925) (lf 136904298930377) (lf 3293515)) (node (lf 82209907429036952849072136) (lf 16711622825) (lf 9445746397716005126304) (lf 86871619387416)) (node (lf 119307280490633) (lf 35738356260897) (lf 1958063) (lf 16644595832)) (node (lf 88521223381137) (lf 1794255) (lf 3252619) (lf 88521223381137))) (node (node (lf 13745036271623) (lf 16040452263) (lf 53332555767885) (lf 3318163)) (node (lf 46731190542357) (lf 68723570860085) (lf 130857454854310) (lf 10940039198)) (node (lf 120407194820755) (lf 581699) (lf 2040037) (lf 15435874390)) (node (lf 29140078370853) (lf 13758931085) (lf 3408153) (lf 29140078370853))) (node (node (lf 110512261111943) (lf 106114751766697) (lf 139103322218653) (lf 3342701)) (node (lf 117108525703317) (lf 106115557138605) (lf 16712016103) (lf 704547)) (node (lf 88521357615255) (lf 8412670172895966150788) (lf 2072701) (lf 16912449643)) (node (lf 11745435815) (lf 53331750395977) (lf 3522857) (lf 11745435815)))) (node (node (node (lf 1597573) (lf 1433773) (lf 186923151433796) (lf 3547567)) (node (lf 112710479093893) (lf 12752191654) (lf 1843297) (lf 83572547584016)) (node (lf 10671546503) (lf 12953575583) (lf 15906676941) (lf 116561118134336)) (node (lf 53328528744465) (lf 7969930299079227113608) (lf 2105537) (lf 53328528744465))) (node (node (lf 2617434119) (lf 12684992653) (lf 1117015867454554312) (lf 3244369)) (node (lf 7674638256168252850312) (lf 101716973658265) (lf 59930430971941) (lf 123155503644696)) (node (lf 7969822190145161576596) (lf 1441187619047702560) (lf 16040960209) (lf 125357748158536)) (node (lf 123705863938193) (lf 1679437) (lf 3350935) (lf 123705863938193))) (node (node (lf 40134925950983) (lf 35737416622121) (lf 68725987057693) (lf 3490145)) (node (lf 29139004465157) (lf 68723839311917) (lf 1908841) (lf 116558836432926)) (node (lf 981886983952621714) (lf 55530505183301) (lf 2072789) (lf 16912449622)) (node (lf 55528894341157) (lf 5436465223) (lf 3522841) (lf 55528894341157))) (node (node (lf 92919001325701) (lf 11879686289) (lf 9298167940976811278492) (lf 3252619)) (node (lf 117108525670533) (lf 139101174472861) (lf 15638241481) (lf 15435874339)) (node (lf 1318945) (lf 56630687899719) (lf 208915598639164) (lf 1318945)) (node (lf 15503515783) (lf 12396644407632502292496) (lf 3309867) (lf 15503515783)))) (node (node (node (lf 1597587) (lf 1925295) (lf 1531274456545656852) (lf 3408201)) (node (lf 87420906365063) (lf 12752044182) (lf 1585320401457250336) (lf 13087408144)) (node (lf 1261025489527685140) (lf 12953575583) (lf 15906480301) (lf 136352327729216)) (node (lf 88521357631633) (lf 8560262142083443753096) (lf 17249018081) (lf 88521357631633))) (node (node (lf 10134560903) (lf 3288719399) (lf 14967087323) (lf 3391829)) (node (lf 10403111059) (lf 136901614182553) (lf 1603338648727093284) (lf 86871887822876)) (node (lf 1269787) (lf 106115557171377) (lf 17248886961) (lf 14227783764)) (node (lf 123708011454617) (lf 5436448781) (lf 3514795) (lf 123708011454617))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 139103322218715) (lf 3424613)) (node (lf 83417800140907063963435012) (lf 95507501207548606221221916) (lf 66527500754985) (lf 126454441230366)) (node (lf 85837127663781805736230924) (lf 97926681079912863791333380) (lf 1745077) (lf 136354475212896)) (node (lf 99517413499013) (lf 14966972615) (lf 3408159) (lf 99517413499013))) (node (node (lf 110511187435657) (lf 7084346957107568115856) (lf 53332690034719) (lf 3449251)) (node (lf 17044108140563) (lf 9298023808194401697964) (lf 15638012073) (lf 16644333688)) (node (lf 53328528793629) (lf 98531217821735768159698950) (lf 17181819102) (lf 53328528793629)) (node (lf 10920688686960707141640) (lf 15101206735) (lf 3424565) (lf 10920688686960707141640)))) (node (node (node (lf 78582687194285503361908741) (lf 3288702989) (lf 136904298930389) (lf 3539273)) (node (lf 26939175837705) (lf 12953526441) (lf 123710025113761) (lf 123154966773776)) (node (lf 119307280507029) (lf 12819226783) (lf 1958119) (lf 15033983072)) (node (lf 106113677910169) (lf 1695949) (lf 3162371) (lf 106113677910169))) (node (node (lf 11208417415) (lf 12819243183) (lf 1810525) (lf 3539285)) (node (lf 46730922074131) (lf 12685107355) (lf 131407277777063) (lf 10469687324)) (node (lf 120407194837147) (lf 9445602264933595480224) (lf 1153052362329948336) (lf 15772319828)) (node (lf 319523) (lf 14832771277) (lf 3457297) (lf 319523))) (node (node (lf 84122371432583) (lf 11879702697) (lf 139103322218709) (lf 3359079)) (node (lf 99516339626131) (lf 139101174472891) (lf 57731139051561) (lf 1597603)) (node (lf 8117414157133615890572) (lf 117111478853765) (lf 2039929) (lf 136354877866086)) (node (lf 8412526040113556504708) (lf 16040714383) (lf 3408169) (lf 8412526040113556504708))) (node (node (lf 24740957921293) (lf 169328347742228) (lf 12913148743045081579550) (lf 3187075)) (node (lf 47830433718279) (lf 1564735) (lf 909419) (lf 123156577386536)) (node (lf 35736342749201) (lf 1646665) (lf 15973728446) (lf 35736342749201)) (node (lf 10920940892388331913224) (lf 15101206733) (lf 3277117) (lf 10920940892388331913224))))) (node (node (node (node (lf 1106053) (lf 8560118009301034107016) (lf 14027399313) (lf 3473729)) (node (lf 95118293082253) (lf 12819308695) (lf 14967070879) (lf 3506557)) (node (lf 10671562903) (lf 106115691405471) (lf 68726792429613) (lf 126455917625396)) (node (lf 53328528777233) (lf 119311039013063) (lf 17249018081) (lf 53328528777233))) (node (node (lf 7231862348606289805445) (lf 12684992677) (lf 123709622395033) (lf 3342667)) (node (lf 6493974569610265067656) (lf 16711622809) (lf 9445746397715736690848) (lf 98966247473176)) (node (lf 119309428007061) (lf 35738221944865) (lf 16040911055) (lf 116561655005256)) (node (lf 106113677893785) (lf 1925327) (lf 3260675) (lf 106113677893785))) (node (node (lf 22541129293831) (lf 16040583343) (lf 68725987057749) (lf 3375457)) (node (lf 29138736029701) (lf 35738221977645) (lf 127558852591782) (lf 92369580261406)) (node (lf 120409073901723) (lf 1614019) (lf 2040021) (lf 876630)) (node (lf 55528357437477) (lf 14832738445) (lf 3424537) (lf 55528357437477))) (node (node (lf 84122371432581) (lf 11879686313) (lf 121510330736797) (lf 3162479)) (node (lf 99516071190661) (lf 106115557138589) (lf 15638257865) (lf 1335382)) (node (lf 122606352326807) (lf 1630279) (lf 68726792364093) (lf 138555109113976)) (node (lf 11342766215) (lf 53331750395921) (lf 3162411) (lf 11342766215)))) (node (node (node (lf 1204359) (lf 1532077) (lf 186923151433748) (lf 3227973)) (node (lf 112711552966797) (lf 12752191638) (lf 53332690051153) (lf 86871082516496)) (node (lf 711652314142883974) (lf 1581247) (lf 15906676909) (lf 12885606464)) (node (lf 53330676293657) (lf 8560226109437932765320) (lf 17248821441) (lf 53330676293657))) (node (node (lf 4764917767) (lf 15906349229) (lf 1008925627771322520) (lf 3260753)) (node (lf 7674638256168252833928) (lf 106115288604825) (lf 59930162274341) (lf 125354526933016)) (node (lf 7969822186296669536392) (lf 1441187619047604256) (lf 16040927409) (lf 126457259802696)) (node (lf 123708011454621) (lf 5436448837) (lf 3416479) (lf 123708011454621))) (node (node (lf 13745036271621) (lf 35737416622097) (lf 68725718556749) (lf 3514795)) (node (lf 46731190509573) (lf 68723839311901) (lf 57731273498697) (lf 10603905054)) (node (lf 1286173) (lf 55531042054213) (lf 2072757) (lf 125359358771296)) (node (lf 88255274414894044026257412) (lf 6376005711) (lf 3440925) (lf 88255274414894044026257412))) (node (node (lf 110511187370117) (lf 12953460905) (lf 9298154428528259072156) (lf 3375481)) (node (lf 7822122132367603810436) (lf 103915996946589) (lf 15638241449) (lf 15436374118)) (node (lf 18144022470681) (lf 47833655336967) (lf 1711436585126035516) (lf 18144022470681)) (node (lf 8486285992611741450374) (lf 123709085573321) (lf 3326251) (lf 8486285992611741450374)))) (node (node (node (lf 873787397950718084) (lf 1053944579064430754) (lf 990910679573102740) (lf 3424585)) (node (lf 96217938927759) (lf 12953526453) (lf 1585320401323032608) (lf 109960827043856)) (node (lf 1261025489527685128) (lf 12819325087) (lf 139104127590605) (lf 138551351017536)) (node (lf 106113677910173) (lf 745549) (lf 17249018049) (lf 106113677910173))) (node (node (lf 11208302727) (lf 4228259887) (lf 14832853147) (lf 3424597)) (node (lf 84672462880915) (lf 9150449853405299277976) (lf 1062977070777794724) (lf 98966515908636)) (node (lf 17044376608787) (lf 7121298999747529801888) (lf 1153052362330144976) (lf 123159530176596)) (node (lf 123708011454609) (lf 6241755205) (lf 3547567) (lf 123708011454609))) (node (node (lf 40133852274697) (lf 11215908654132681342992) (lf 123709890977949) (lf 3457381)) (node (lf 86321931657363) (lf 95509714816837451367415836) (lf 57731273269289) (lf 136350046027806)) (node (lf 6936696433977169445004) (lf 117111747322053) (lf 991335) (lf 126459138850916)) (node (lf 6641602578041397330052) (lf 16040714439) (lf 3326245) (lf 6641602578041397330052))) (node (node (lf 110512261177481) (lf 1482805) (lf 53332690001999) (lf 3473785)) (node (lf 47830433718291) (lf 9298023808194401697948) (lf 136904835670185) (lf 109962437656616)) (node (lf 18144022437905) (lf 127007486189767) (lf 17181819070) (lf 18144022437905)) (node (lf 10920940892388331929636) (lf 14027448465) (lf 3473717) (lf 10920940892388331929636)))) (node (node (node (lf 10000343173) (lf 7315267629) (lf 123709622493337) (lf 3162443)) (node (lf 44533509398541) (lf 12953526425) (lf 141302345474265) (lf 126453501706256)) (node (lf 88520954929289) (lf 1564847) (lf 16040911055) (lf 15435874371)) (node (lf 123705863954585) (lf 1794253) (lf 3187075) (lf 123705863954585))) (node (node (lf 13355901063) (lf 11879702671) (lf 53332555817045) (lf 3359063)) (node (lf 29139004465171) (lf 104466222637210) (lf 128108608413863) (lf 123155772080156)) (node (lf 120407060603027) (lf 9445602264933327044768) (lf 1153052362061512880) (lf 136353669906516)) (node (lf 1351843) (lf 15906513101) (lf 3178773) (lf 1351843))) (node (node (lf 110510650499207) (lf 106114751783057) (lf 123709890928797) (lf 3178861)) (node (lf 117108525670547) (lf 103916399665309) (lf 66527500509225) (lf 13422362659)) (node (lf 1302559) (lf 125908377247941) (lf 25233924200) (lf 138553901154406)) (node (lf 1368103) (lf 1712209) (lf 3424553) (lf 1368103))) (node (node (lf 9887797121270329483268) (lf 1387141674136010772) (lf 15101321435) (lf 3219847)) (node (lf 47830836371475) (lf 35738356244511) (lf 1941739) (lf 126455112319016)) (node (lf 53330676293663) (lf 12101532530700077023300) (lf 2105597) (lf 53330676293663)) (node (lf 6789194545579406164104) (lf 123709085556881) (lf 3277119) (lf 6789194545579406164104))))) (node (node (node (node (lf 1204357) (lf 483375) (lf 15101206673) (lf 3506497)) (node (lf 112710479126669) (lf 12416508055) (lf 14966972575) (lf 3539325)) (node (lf 10268893319) (lf 12953575611) (lf 13429720636300764741676) (lf 136351522422836)) (node (lf 53330676293661) (lf 119311039013001) (lf 17249018049) (lf 53330676293661))) (node (node (lf 1105927) (lf 11611185293) (lf 136904298930329) (lf 3178833)) (node (lf 7674566190327676371080) (lf 106115288703145) (lf 9445746396616225063072) (lf 109961363914776)) (node (lf 6789122479188201341064) (lf 11806208975238779502624) (lf 16040911023) (lf 13422477384)) (node (lf 123705863938201) (lf 1925339) (lf 3293443) (lf 123705863938201))) (node (node (lf 22541666164743) (lf 16040452239) (lf 53332555767837) (lf 3408225)) (node (lf 46730922074117) (lf 35738221977629) (lf 1071984270166769830) (lf 105563719991326)) (node (lf 981886983952629915) (lf 1630403) (lf 2039989) (lf 1925206)) (node (lf 55528894308389) (lf 15906480269) (lf 3473689) (lf 55528894308389))) (node (node (lf 92918464454789) (lf 106114751766673) (lf 139103053652125) (lf 3285391)) (node (lf 117108257235077) (lf 106115557073053) (lf 15638257833) (lf 15033720928)) (node (lf 8191210140627843104918) (lf 47834058006599) (lf 208915598770268) (lf 8191210140627843104918)) (node (lf 15503532199) (lf 53331750363153) (lf 3244331) (lf 15503532199)))) (node (node (node (lf 1597575) (lf 1925293) (lf 186922681532436) (lf 3162439)) (node (lf 1171471) (lf 12349390998) (lf 1585320401457348640) (lf 10939924496)) (node (lf 1253401) (lf 106115691307167) (lf 16980484301) (lf 126456722931776)) (node (lf 53330676293649) (lf 8560262138234951729288) (lf 17249050849) (lf 53330676293649))) (node (node (lf 4765048839) (lf 15906218125) (lf 1117012018828214424) (lf 3293521)) (node (lf 1543675923) (lf 136902151184553) (lf 1603340847951945796) (lf 126454038577176)) (node (lf 7969822190145161576584) (lf 1441187618913386528) (lf 17248936145) (lf 136352864600136)) (node (lf 106113677861009) (lf 6241787981) (lf 3449251) (lf 106113677861009))) (node (node (lf 22541666164741) (lf 35737416605737) (lf 68725718556701) (lf 3539297)) (node (lf 46732801187861) (lf 68723570810925) (lf 57731273498665) (lf 123155906297886)) (node (lf 85837127663781805736280084) (lf 55531042086981) (lf 1876181) (lf 126458870415456)) (node (lf 99517413531813) (lf 14027448519) (lf 3490077) (lf 99517413531813))) (node (node (lf 110512261111941) (lf 11879653521) (lf 1826911) (lf 3408249)) (node (lf 7822230220957683957892) (lf 139100905971885) (lf 16712016073) (lf 1925283)) (node (lf 18144022470673) (lf 56629748359175) (lf 1711436585126035516) (lf 18144022470673)) (node (lf 1384489) (lf 14027448521) (lf 3309873) (lf 1384489)))) (node (node (node (lf 872488965) (lf 1417261) (lf 1540282755446259734) (lf 3457353)) (node (lf 113810124972175) (lf 12416622761) (lf 123710025212065) (lf 116557896908816)) (node (lf 1261025489527668744) (lf 1564859) (lf 9298226494919463764140) (lf 704579)) (node (lf 123705863954589) (lf 745551) (lf 141303956119745) (lf 123705863954589))) (node (node (lf 13355786375) (lf 4228243495) (lf 14967070875) (lf 3473749)) (node (lf 1220629) (lf 4228358203) (lf 1892455) (lf 109961632350236)) (node (lf 87421711769747) (lf 9445602264933595545776) (lf 1153052362330144944) (lf 125358553464916)) (node (lf 8264866511433774596240) (lf 7315497029) (lf 3383707) (lf 8264866511433774596240))) (node (node (lf 40134926016521) (lf 106114751783081) (lf 121510733455517) (lf 3506533)) (node (lf 99516071190675) (lf 106115557187765) (lf 66527500738633) (lf 12080930868)) (node (lf 8117288054694580748428) (lf 125907840344261) (lf 991319) (lf 136354743648356)) (node (lf 8412490009117514285188) (lf 13893165199) (lf 3211559) (lf 8412490009117514285188))) (node (node (lf 110512261243017) (lf 169328817643556) (lf 53332690001951) (lf 3506553)) (node (lf 17044108140551) (lf 9298010295745849426076) (lf 9150634525732254580904) (lf 116559507521576)) (node (lf 35736342749209) (lf 927851487757353094) (lf 17181687998) (lf 35736342749209)) (node (lf 10920940888539839889416) (lf 123709085556937) (lf 3506485) (lf 10920940888539839889416)))) (node (node (node (lf 11074084997) (lf 11879686309) (lf 119311307448473) (lf 3195211)) (node (lf 44532435656713) (lf 16711688377) (lf 9445746397716005191888) (lf 136349106503696)) (node (lf 88520954912905) (lf 1564831) (lf 16040911023) (lf 15436636262)) (node (lf 123705863954577) (lf 1925325) (lf 3195139) (lf 123705863954577))) (node (node (lf 13356032135) (lf 12819226791) (lf 68725987057755) (lf 3408215)) (node (lf 46732801122323) (lf 1548349) (lf 131407143297191) (lf 126454307012636)) (node (lf 120409073885339) (lf 9445602263833815416992) (lf 1153051262549885104) (lf 15033172054)) (node (lf 1368227) (lf 14832738501) (lf 3277079) (lf 1368227))) (node (node (lf 92919001325703) (lf 12953460911) (lf 139103322218701) (lf 3244397)) (node (lf 86321931657349) (lf 139100906021045) (lf 15638257893) (lf 13423108168)) (node (lf 52231030431767) (lf 125908377182341) (lf 17249018073) (lf 16643981419)) (node (lf 56627600613383) (lf 53331750412361) (lf 3457321) (lf 56627600613383))) (node (node (lf 86321394720901) (lf 1387141674136010772) (lf 123710025195679) (lf 3391869)) (node (lf 47830836371463) (lf 35738356146207) (lf 1958123) (lf 136350717116456)) (node (lf 35736342732825) (lf 12101532526851584983048) (lf 17249050849) (lf 35736342732825)) (node (lf 8560118009301034123428) (lf 14027432081) (lf 3350935) (lf 8560118009301034123428))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d9e2e286730c91 0x1da607481d10501 0x1dae112822702a9 0x1db618383110429) (w 0x105a328c6810ca1 0x4542e085b70c7a 0x1dbe23b84168b6f 0x18f23b8c0c904f1)) (q (w 0x1a0433f47738d12 0x159c3bbc6470eeb 0xaec0a54779891e 0x5523bdc15702b6) (w 0x9e23bec13701b6 0x3e43b7477f8182 0xc1418782148edf 0x10842148724860b))) (q (q (w 0x1cbc20f873c861f 0x109c394430f861e 0x109439747818852 0x1aaa3c0c7810ea6) (w 0x1e0435886a70846 0x1b540d087128d4f 0x1a0430047818ea6 0x1e1633e861e8f07)) (q (w 0x17ca322c6890c89 0x146c2ba45f38ce6 0x1e2618f82908f0f 0xa323c5c4f50ac1) (w 0x1a04319478d863e 0x18f23c8c6470f1f 0x79c262463d8c8a 0x192e326864a8c8b)))) (q (q (q (w 0x1e0c2f847938c0e 0x1e5e33986348f2b 0x17360a984110b9a 0xc9c30185f304fd) (w 0x1e6e27785608f33 0x10523cec2630429 0x1004253435586aa 0x16ce2d985ce8f3f)) (q (w 0x15042e7c54b0e79 0x17ac32186228f43 0xa023d1c2090732 0xc4c19e47a5839e) (w 0x16ac2f647a78336 0x87c10a45ed8412 0x1eae34085f08f53 0x1c8e37987230029))) (q (q (w 0x119e233850f0ae1 0x18e43d6c64d0bed 0x1d223d7c40f04f6 0xa423d8c7270852) (w 0xc5c10a47b383c6 0x1e563ca832e8f6b 0x1c323dbc64d0c71 0x8123dcc73f0366)) (q (w 0x19cc33847bb84da 0x196a3dec6030ce3 0x17ac104465b8d12 0x67424184a48bd7) (w 0x1efe0f3828e8d13 0xf4c21983bf0751 0x10e23e0c4a5094e 0x9b419e413d827a))))) (q (q (q (q (w 0x1b0c36480148f87 0x1b2622581528d87 0x14da3e2c1bf051d 0x1f1e27982050452) (w 0x1f26279826d0405 0x9e42f9c5f30d05 0x19cc34147cb8ad6 0x1f3e2f9856a8f9b)) (q (w 0x5ac19747d184fe 0x1e0c33f47d38492 0x17ce2f982768f07 0x17762ee86730c05) (w 0x1a8a3eac7cf04ed 0x19cc30a47d782fa 0x19ac2d046158c92 0xb7c17782148c93))) (q (q (w 0xc324862085bf 0x19fc2b542ef8732 0x1ddc2b546498b5a 0x18823ecc4950cff) (w 0x1a0430947db8cd6 0x1e4420547dd8c66 0xb8417882148f23 0x1f7e0e384b285c3)) (q (w 0x102a2d4c5ab0b51 0x7d22d5c5ad0c66 0x33c20647e1838e 0x1ddc24a47e3888e) (w 0x16bc31a840a8eef 0x12ca2d7c56b0d06 0xce231ac1c709b6 0x144c1d447e58606)))) (q (q (q (w 0xd1c29e8537079e 0x19fe33f848e8fcf 0x14d23f4c2830ae9 0x8543f5c53d0446) (w 0x12241c283a70fdb 0xf4c18b831f085a 0x1fa42b085730aea 0x6fc245840903d2)) (q (w 0x1cca1d3c4bf097a 0x1fac28b47ef8a8a 0xe143f547f18a6a 0x151439d842d042a) (w 0x15d414183170ac2 0x12f40df848b03d2 0x18621d3c3a7097e 0x16d42e546198c9a))) (q (q (w 0xcf417383048b97 0x102a39dc195067e 0x30c35a47f3869a 0x1e5e3cb86828d6b) (w 0x1dc616487cf0ee1 0x15ac34287b70819 0x1fd606484450592 0x16862d185a10005)) (q (w 0x1d022d1c2c90f95 0x8e419b47f78a86 0x136c1bf47f9847e 0x1ff609c81668ff7) (w 0x4523ffc2bf0ad5 0x1643fd480180a6 0x200e222840a8ff7 0x178a402c3b70acd)))))) (q (q (q (q (q (w 0x16d42fc45e38b6a 0x179e2f382088b6b 0x8522fcc6210731 0xb7410a42d785ae) (w 0x18541be42dd85da 0x15043984615892a 0x121409d84388c43 0x17c434085c28873)) (q (w 0x185e33486168d03 0x32435a48078b8e 0x20263c785c28d6b 0x166e2ce859b0005) (w 0x16762d686330819 0x171c2efc6690bbd 0x202e18685748c67 0x203620688090225))) (q (q (w 0x15ea404c8090819 0x1924300480f890a 0xe9e2c183a69023 0x180c2e2c6730b89) (w 0x204e14f870c8ce7 0x16419786730229 0x205602c81148ce7 0x45a40bc31f0af5)) (q (w 0x136c0fb4819818a 0x214054481b838e 0x16b42f88278903b 0x17c63d682788b5b) (w 0x201c08a47ad8b92 0x207e09b80b4900f 0x17dc13c40dd81ba 0x208e3c984949043)))) (q (q (q (w 0x29a412c55f0ae5 0xf4c412482780ca 0xd1c2c1856106ee 0xa9425f84bd007e) (w 0x160c2b04825874e 0xe9c15284291053 0x1f2a1d3c825097a 0x18e2412c2d1019e)) (q (w 0xb443f180cf0be2 0xe643c286408be3 0x904052447b88f6 0x190603f88268c73) (w 0xcba15dc2bb05e5 0xb8c16b478584a6 0xbd410682f885af 0x10ec0b584a285eb))) (q (q (w 0x1f8e25f87e885f3 0x8fc0df83170fd9 0xddc1c284230ea2 0x15842ba857307a6) (w 0x12f401f83470fc6 0xcba1c2c3a7097e 0x209225ec2cd02fe 0x160c1c244bf889e)) (q (w 0x1e5e3cb856a870b 0xef629e83bd0a6d 0x1032120c2410131 0x1fa606187e3889e) (w 0x2aa3f6c25f0679 0x140864825812a 0x1f741c14827800e 0x194e3e686528fbb))))) (q (q (q (q (w 0xa023e6c34d081d 0x852415c33f043e 0x15da16cc2d905ce 0x9a410a42e78906) (w 0x4464048110905b 0x3c407c878d0d8d 0x20be20083929013 0x1582418c4230f35)) (q (w 0xd4097483389c6 0x20de2c98560906b 0x9f606782d104f9 0xcf419f830905b1) (w 0x85416c87e49073 0x1f9641c826904be 0x129a41dc25f05ad 0x20fe22f883d87ee))) (q (q (w 0xce419f82690609 0x8e408381ec860b 0x2106145828d037e 0xc342ba84bb0515) (w 0x15b6329856c8977 0x195213ec5f504f9 0x164c41946538cd2 0xc244164833884e)) (q (w 0x20b619c833f0606 0x9f433486550c69 0x210e0e3834d0cab 0x852422c1e90515) (w 0x4e415e48478606 0x2126186828a8273 0x15ca11dc23b0f51 0x16a400147a98a36)))) (q (q (q (w 0x212e02b83828b53 0xb5a3f6c3090fd9 0x213619f833d0612 0x2aa427c09502d1) (w 0x146c0f648518126 0x214e2ba828b0a46 0xa3a3dac31d0f69 0x182242ac28d047e)) (q (w 0x1ed414646098c16 0x216620380ac90af 0x85242dc30d0519 0x1fb617482db0fda) (w 0xba617482db0429 0xbde105821105ed 0x183242ec7bd0659 0xd4e1a983990fb6))) (q (q (w 0x20b2306c1050f19 0x75a3edc84d1076 0x9020ebc023044e 0x6f40eb40398072) (w 0x9061a3837883af 0xd8a1a3c34706ed 0xd141b04363868a 0x7b60df81ec86c3)) (q (w 0x7521bbc4fd0a2d 0x6f40ec41d5837a 0x76e0de81da83b3 0x18321bcc29510b5) (w 0x6f411d45178532 0x20c62c988308477 0x782283c4f90a0d 0xd0c1b841e18376))))))) (q (q (q (q (q (q (w 0xd0e1a1837286e3 0x7321b9c4fb0a31 0x68c32041cd8372 0x146613287c689f7) (w 0x1f9a320c3450f81 0x169c00147c1841e 0x167e2cf80028b4f 0x6a001c5a50005)) (q (w 0x1794104401b8b62 0x8262f482088b4b 0xe622d8c61d0731 0x188c1cc45e58c3e) (w 0xe6631283988bd3 0x6a2ddc6690b75 0x19342e4401b8cd2 0x174630585d08b93))) (q (q (w 0x1992305c67b0c1d 0x19ec2d2460f8cf6 0x16c633d85b08b4b 0x17922cfc67d0b3d) (w 0x19ac2ec45e58cfa 0x1876333862c8bb3 0x822001c6670005 0x190c31742098cce)) (q (w 0x169e32185a68c3f 0x17522f4c6430bd1 0x17fc2dc45d58bfe 0xe861d080148b73) (w 0x521a2c3450029 0x1c6400a45ff8e12 0x189638f80148c47 0x52316c71b0029)))) (q (q (q (w 0x4c1d440158d26 0x18be36d83a88027 0xea2005c00b0751 0x1bbc317400f801e) (w 0x17fe36c85fe8753 0x1892311c6e50c45 0x1b9c31646258dda 0x5634780148c5b)) (q (w 0x9da317c1c704f5 0x19363d58643838e 0x2c00780130e45 0x194425846658ec2) (w 0x41c08187228ccf 0x142c1fd85348cd3 0x19ee3de832a8cd7 0x1e61a880790b99))) (q (q (w 0x146c2e6c1e70985 0x17d432984b08cfb 0xc46188833c8d1f 0x211a349c79504ed) (w 0xcfc19c825d04ce 0xba412e831084cf 0x1fb419c425d84ce 0xa040eb815a84cf)) (q (w 0x1b6e06184128db3 0x7d2373c473091d 0x16fa377c1bb0372 0x1032001c1010006) (w 0xa32080c4470186 0x177c33a45bf8616 0x1bbe37886ef0aba 0x5e419a830b0d99))))) (q (q (q (q (w 0x10f4373433582d6 0x2ec07981128e13 0x123c2ce86468e33 0xb5410485fa8b3b) (w 0x1c6e03f80ac85ab 0x1c7e02c834d0705 0x1e5603f80690159 0xcd23e3c05d10a1)) (q (w 0xd4400d4335852a 0x6e0e4804f018e 0x72602380f70229 0x12c60dc84b10dd1) (w 0x1c8a374c4450929 0x102a3e3c7950f8e 0x3dc17747e78682 0x45401581f685df))) (q (q (w 0xae2f185cb008e 0x189a3f6c31f0aed 0x20ee1f485b18b62 0x162c423c30d0aed) (w 0xbbe177847a909b 0x7da23dc4f90acd 0xfa20dcc1bb0372 0x187c2b385030fe6)) (q (w 0x9561e682550bde 0x141410cc2190add 0xd3430e83e88bdf 0x404169840b0bf6) (w 0x12541e687750ad6 0x19bc3c786770c96 0xd3c2d542d38aba 0x95410382d2869f)))) (q (q (q (w 0x12543ba85ef0f1e 0x19bc1a786770c96 0xd342d542078aba 0xd3430f83e884ab) (w 0x15ac160840b0bd6 0x15aa169c3cd08f6 0xb4c24a45fb8582 0x146c272853885a7)) (q (w 0xdc41b984b90dd6 0x1b74313860b0c1e 0x6e4280805907d2 0xb4c0dd80010962) (w 0x178c12482070496 0x196c328878f0cf2 0xf743ba85ef0cda 0x19dc3258495079a))) (q (q (w 0x62ae866f069e 0x102c256802b0005 0x2ec17785670e12 0x45c08a81b90036) (w 0xd3c0008053013a 0x178c2e586750fce 0x1dd423d878f0cf2 0x192c24a83cd0cde)) (q (w 0x159a000c55d0cee 0x31c08b40038a06 0x172c33c401b809e 0x27628d853c8057) (w 0x6e61cb839507d1 0x15720ddc30d066d 0x146c2bc402b8056 0xb4e02c8116840f)))))) (q (q (q (q (q (w 0xbbe16082fd0655 0x15ea10cc21d0431 0x1724089434f8a36 0x171c2ef81f886e3) (w 0xe5630c867686e7 0x15721cbc51b098d 0x2132258c32f0f7a 0x19dc325848f08de)) (q (w 0x168431544b98aba 0x14c20683e90176 0x16aa263c7e7008e 0x12b42b343ad875a) (w 0x6c26381fb0816 0x71416a44ad879a 0x7ec0fc82b7046e 0x131c08084b1065a))) (q (q (w 0xf3425687630e2a 0x6c24a848f075a 0x178c3c787750c96 0x19bc33b86090b96) (w 0xade2ae86ef0cf2 0xd342ae85ab0cdd 0xeb617f832c85ab 0x1f41f485b90c61)) (q (w 0x14842b9407d8766 0xb542a682b6895b 0xfd405442b784ea 0xec42b344c7812e) (w 0x21428882308b73 0x182e28d84c08bdf 0x1cca307c7670229 0x15543a1461d8aa6)))) (q (q (q (w 0x196e28d84c28c57 0x93c2f5466d89ca 0x7a426146758496 0x15343a5451f8a3e) (w 0x1b72377c4450dbb 0x1bbc15b848f0002 0x157433b864b04ea 0x154c399874109b2)) (q (w 0xade377861c8003 0x1d0415b84d90971 0x2c0078622856f 0x15da25cc7470026) (w 0xadc000461d8eda 0xb9413883348003 0x62c35d870d0d32 0x60008181031a))) (q (q (w 0xbba15bc1930f8d 0xc0219ac5fb0f06 0x204419743018bfa 0x1714301832a8bfb) (w 0x18762c5861c8ddf 0x1c562e386170705 0x162c134876d0ae9 0x139428d83bc8ec7)) (q (w 0xef62c5851b0ec6 0x1d9e1f783f90cc9 0x402000c0010e91 0x64c05341018f1e) (w 0xe8c04b83f508d6 0x1c6400d85a08f07 0x112c33f41c98392 0x17762ee83268f7b))))) (q (q (q (q (w 0x18ce0fc86330229 0x123a3e3c3d50af5 0x11142ce4811888a 0x21361f284948b3b) (w 0x19fa428c44b091d 0x97c10a485f888a 0x9c419f426984d2 0x62a3800090c3)) (q (w 0x861c880210711 0x15d21b1c3630711 0x9ac13082150632 0x1fc629087f08723) (w 0x15d2431c08702b5 0x25405448658a46 0xe4429e486784c2 0xd0e30883428723))) (q (q (w 0x12ba126c24d0759 0xa1a5c34b0a06 0x94419740038eea 0x184623c849284a3) (w 0x123a434c78f0fc5 0x1394260415f82be 0x139c33e486b8a36 0xd4406384128cfb)) (q (w 0x13041c284c290db 0x21be1648568870b 0x1292438c0b30295 0xf4c12043ed87da) (w 0x1db4171882a90e7 0xc3413342e38b1a 0x16be1a685ae84cf 0xdfa415c51b0ec5)))) (q (q (q (w 0xd40964875869a 0x16041334877851e 0x21e6032813084cf 0x1e9a43dc4e90ac1) (w 0x1ddc2b747a78b16 0x21f604280ac8eef 0xe9e26083a70985 0x49a43fc6530965)) (q (w 0x1b6a440c0df00ca 0xec0f646db869a 0x15842a2842c9107 0x221e11c81ec910b) (w 0x972444c4010a7d 0x864197425d836a 0x100425242198596 0xdc61b885f69117))) (q (q (w 0x60424a488d84f2 0x1f9e22287e6911f 0x3ae075835b0829 0x1302448c4070945) (w 0x1dea1bac52506ea 0xe541bf408b8116 0x14842408578872b 0x1dee06782788a43)) (q (w 0xd8a175c2eb0ae1 0x16d432c40218042 0x224e137820286c7 0x1f5244ac6870ad5) (w 0x5f424747d58592 0x2266129832c912f 0x109c15885970ac1 0x22760cf84a49137)))))))) (q (q (q (q (q (q (q (w 0xe1244fc3fb094d 0x120c44e43858a36 0xffc04380ac913b 0x228e0c3832a9143) (w 0x21da452c0610251 0x138c1c24877820e 0x1c842ac871d070b 0x19bc2ae471d8aae)) (q (w 0x1c7638e8716914f 0x782453c64d114d 0x89c0ea48a98bb2 0x89e18f829283ab) (w 0xcaa455c58b0f0d 0x1a41c548ad8592 0xe6c1f987f0915f 0xc6409c47f18b12))) (q (q (w 0x98410a82dd0273 0x21c0ab48b184d6 0x95c3ce48b388c2 0xf5401b82408f3b) (w 0x1a3245ac3890726 0x1f5a45bc18f02fa 0x3442d447d7831a 0x11142d548b9817e)) (q (w 0x22ee3da85748b57 0xbca322c4e10c89 0x19fa108c20b0422 0xa2a179c44b059a) (w 0x1bbc08948bd83ce 0x44c43485c28ddf 0x22fe2c5857490d3 0x43225dc4bb03d9)))) (q (q (q (w 0x2aa460c1e50166 0x45a461c4070362 0x111420648c580a6 0x1f0e18687c2918f) (w 0x129a3cfc4250f3d 0xe1437543d187a2 0x1bae2ab86f10ab2 0x1bc644487d3094d)) (q (w 0x4c2371c6eb0dc5 0x1292156c2ad00d6 0x1e1a375c1b1080e 0x6ac45947d38afa) (w 0xe22680029167 0x1fc2126c17b0499 0xa543ed43a5874a 0x1c7e26d871e8fe3))) (q (q (w 0x9723edc58b0fb5 0x33403c425d8b22 0x3361cd878280f3 0x16e21cfc39f0779) (w 0x1d434f43bd889a 0x18c39145b98dfe 0x110c1cc47838dfe 0x12042b9443d887a)) (q (w 0x15fc2b948c98a4a 0x22462c488908ae7 0x1fcc20788b90879 0xd8c259440f8dc6) (w 0x128c200842e86c7 0x15643ad443d8942 0x127a45cc5570967 0x3ba465c4010832))))) (q (q (q (q (w 0x102a006c00d000a 0x201420540ef8882 0x23363ba878f089a 0x1b8c2cd85bd01a5) (w 0x166e072887881a7 0x1d722dec5590d7d 0x5cc3de48798ab2 0x1d662ac875882e7)) (q (w 0x18f420b48cf8e8e 0x23462ab87528c7b 0x155c39f48d38e7e 0xf461e884a091ab) (w 0x235e1fd84610945 0x94246cc2cb0ad5 0xd6c45742518312 0x236e2bf87ec915f))) (q (q (w 0x237607c81770229 0xebe24983af091d 0x16a22cfc6e30b3d 0x1b8c2d045a98dc6) (w 0x169e37185a68b43 0x17b22f5c6e30bd5 0x1b8c2f345ed8dc6 0x169637185a48bcf)) (q (w 0x1e8a104c6e30411 0x1b8c33a47a38dc6 0x72637181c88ceb 0x14fa371c4330911) (w 0xf7c3d148df87ba 0x1d2421086a891c3 0x35406f87228843 0x156c210873281ab)))) (q (q (q (w 0x238e2a0874a8843 0x130a472c54f0ead 0x1be2270c1e709c2 0x14e2473c741038e) (w 0x18b210fc229043e 0x1d44009800b001e 0x143c1fc85348a73 0xf7c1b3837c91d3)) (q (w 0xdf60c3885086cf 0x14fa428c1a90675 0x7c0ff48eb8a12 0xa6442a401f8406) (w 0x2be05780d290ab 0x34e23a84710bf1 0x1dea476c2a30519 0x111444b477b858e))) (q (q (w 0x39c20f841491df 0x155c3a348f186b6 0x130e26f84c291e7 0x4c247ac1c703f5) (w 0x9fa47bc12f0162 0x220c14648f9838e 0x6d425348838516 0xc3427f88be91f7)) (q (w 0x20d601d8834917f 0x1d442c984070a69 0xe9e27e84ff074e 0xe9c29ac8f30ec1) (w 0x22fc109820f04e6 0x84e2ab8760841f 0x14d2139c85d0ab9 0x128a107c20f09c6)))))) (q (q (q (q (q (w 0x13fc2e643a788ba 0x83e467820f09ce 0x1f7a29ac1c70d25 0x63419645cd869a) (w 0x1d8622085668ea3 0x7ea173c31f05cd 0x19c42ae47df80b2 0x13f427f85368ce3)) (q (w 0x1d642718583041e 0x3242d6420f8e8e 0x13fe15f827889fb 0x1972077c34d01dd) (w 0x93c0fd47598b4a 0x16c41f541c5838a 0x37608480dc8b63 0xf8c1c183b50929))) (q (q (w 0x3d407d85a8876b 0x22fe14b828c90bb 0x22b2467c03d068d 0xdb42d048ad831a) (w 0x110e221849491e7 0xbaa107c20f0425 0x14ea109c59108c6 0x112442642eb880e)) (q (w 0x19ee33d855c909b 0x1e8a47ec34d0c69 0x9521f0c24d07c2 0x63c44c48ff888a) (w 0x83e10787469133 0x236a3a3c0d10b41 0x120c44848db8906 0x15e62c485789203)))) (q (q (q (w 0x240e28d8483063e 0x7dc0fd823303c1 0x6540d686ce920b 0x13e44378710920f) (w 0x71c163827e8e23 0x236646c85069213 0x72e16281cb04fd 0x215a485c5170d9d)) (q (w 0x83c14c828f037e 0x243e33a8326921b 0x14fa488c2ed0db1 0xa3a489c50909d6) (w 0x7340fa49158532 0x245e1608568839b 0x216a454c8a90bcd 0x6fc10a4919853a))) (q (q (w 0xa3414783030612 0x175c482491b841e 0x70c162827e8baf 0x10042758388858b) (w 0x137c3054389884a 0x24160d3879e8c17 0x110622684410bf1 0x179a161c2c304ed)) (q (w 0xa0248ec2fd05fe 0xf6c2bd491f8552 0x1094445492182d2 0x75601181d49117) (w 0x141a491c1bf0515 0x130a1dbc56f076e 0x12c1bf44c38a36 0x242c355492586da))))) (q (q (q (q (w 0x6cc17183389217 0x1db2171c20f0552 0x83c10a476d841e 0x19061078640842b) (w 0xb8239dc20f0e75 0x83c16e42e1841e 0xb5e10782d685bb 0x20e216cc20f05b1)) (q (w 0x83c1824839841e 0x1fc610787f0860b 0x1ed211dc20f0475 0x83c41647b5841e) (w 0xba610782e8905b 0x215a16fc20f05bd 0x83c0054857841e 0x3e107800e8017))) (q (q (w 0x1d8a009c20f0025 0x83c30e4763841e 0x9a610782688c3b 0x1f6a1c8c20f0721) (w 0x83c41547db841e 0x99e10782669057 0x9723f2c20f0fc9 0x83c45d425d841e)) (q (w 0x1e76107879c9177 0x1fc2107c20f1161 0x242c38147f18b32 0x1c7407f80ae8e07) (w 0x22c6227856e815f 0x20e2344c5890d11 0x684359490b84da 0x4420d0c9070d7a)))) (q (q (q (w 0xc0c3ce41118082 0xc42181c33f0672 0xc0c16d82e90f3a 0xa2c0b188c085b7) (w 0x58e42b8215057a 0x1a92012c07f0049 0xc0e35a86a1019e 0x7f2352c5511221)) (q (w 0xa2c3da81cf04ca 0xb743d246b58066 0x1a2a3cec31d0f6a 0x79448a468b82f6) (w 0x23062c6890a8f4b 0x241e14081cf1235 0xc5618d83150429 0xcdc12b826302c5))) (q (q (w 0x148c29d4163861a 0x3c442d88089223 0x229621288a49013 0x246e05d80c70b51) (w 0x163c493c3f30945 0x24ae2cc87e49253 0x24b618a87fd0429 0x24be00f81db03fd)) (q (w 0x242a495c1ad1255 0x6740954931834a 0x151c379419d820a 0x42439146d78dae) (w 0x30c35849338216 0x156431249358d82 0x85405982bc8c4b 0xa043b481cf0e46))))))) (q (q (q (q (q (q (w 0xa2c0f181e505ba 0x151c49bc79d117e 0x108c3c549398aae 0x24f611087b49277) (w 0xe2a49fc28b03fa 0x12ca1fbc3f706b2 0x744140893f03ce 0x22e24a0c66900d6)) (q (w 0x24d44a089438f7e 0x250605b85570a8e 0x25024a2c66910ad 0x1c1249cc0b71272) (w 0x1c163838559070a 0x155c36b89390aae 0x79435a828e9273 0x24dc06d80e90e46))) (q (q (w 0x22e235ac5570de6 0x1ac0e8893f03ce 0x250c2ab86f30cd2 0x73c0e889449283) (w 0x250414049458de6 0x1c8a4a0c557128a 0x39406b86690f4a 0x4424a0c5571282)) (q (w 0x73c3b2893f089e 0xa2c18e87b505be 0x1bcc07888b903ce 0x22e2088c9430aae) (w 0x73c3da82df917a 0x5fc37981110502 0xb7a088c5570d82 0x2c40768827063e)))) (q (q (q (w 0x4444a182df8812 0x155c35a89410d62 0x41c07641119272 0x442076c0b1000a) (w 0x1bcc49b41118a8e 0x1c8c0f288488d6b 0xb943b486b501b6 0x151c2ab87130aae)) (q (w 0x2cc48346b58222 0x79410a8723057a 0x7443b6828b03c6 0x1a143ff8281039e) (w 0x1d9422787e30f6e 0xb7a342c6f30a9a 0x2c4076872301ca 0x1c4c36086850812))) (q (q (w 0x155c38983790aae 0xb7e2ac870e81db 0x44435a854701d9 0x3b62ab87051272) (w 0x3b415182970e0d 0x113c2d740ed8aae 0x11543324111859a 0x4e609c82148d0b)) (q (w 0x120423e84610cc9 0x1da620384a68d6b 0x1ffe21384f1106d 0x209e07082dd0501) (w 0xe6241bc5a101a5 0x111440648bd9236 0x11542308012920f 0x1c5638a8114926f))))) (q (q (q (q (w 0x15ca49cc1ad1215 0x118434245738a4a 0x11f424086648d0b 0xe4c1e782409283) (w 0x11dc44b438f871e 0xf5e1eb838a879f 0x1ff23acc7590a0d 0x168448e43198632)) (q (w 0xc6e18d82928ffb 0x44c44bc4fd0b85 0x113c0b6880c9287 0x251e1fc853e928b) (w 0x199249cc29b1271 0xacc3ff494988fa 0x3e40bb89428fff 0x252e2ac86ae9287))) (q (q (w 0x5dc089494d870a 0x25462ac872c929f 0x22324a9c2fb064d 0x1eac3bd495581f2) (w 0x256609d815692af 0xcfa460c1ad1181 0x237a4adc1a505b2 0x6fc0ff48df8a02)) (q (w 0x15643a7495d837a 0x114c22f866492bf 0x258e3d488b892c3 0x1d4c39786a7107d) (w 0x259e2a4875692cb 0x58e14d816305b5 0x1e6a4a7c0f9129d 0xd343d7479b8852)))) (q (q (q (w 0x13a43aa47af838e 0x14b43b144e989c6 0x15d41ec85768ec7 0xb843da886492d3) (w 0x62c400486585e2 0x62e0c588c49003 0x220a37ec5590df9 0x1c8a3fcc28b0ff2)) (q (w 0x1eac317406180c2 0xa6c0f1892e92d7 0x1a06340827e925f 0x1cba4b6c5111175) (w 0x14da271c4e309ca 0x146c45d85110442 0x984412496f8de6 0x1860368060904b))) (q (q (w 0x1994219896d0ae1 0x146c4b7837511d2 0x10ce379857d0f52 0x1cba11cc2390a6d) (w 0x10ce27185410866 0x138e28885291175 0x22e211cc2430471 0x1af2219c4330a82)) (q (w 0x2494207452982fe 0x136c30c87b706ce 0x195c31a440f869a 0xd34390875f081e) (w 0x163c3798864881f 0x24a41e984c08c6b 0x85409f86650a3a 0x15c40ac85110a3e)))))) (q (q (q (q (q (w 0x163c379863508ce 0x18d43a9413f88c6 0x1ebc06786c1081e 0x130427185708983) (w 0x163c05b86f3027e 0x103c3a981a708c6 0x32435880cf0d82 0x1bfc4b388b90f5e)) (q (w 0x4fe21985410e0e 0x452207c3150519 0x7a418d4433808e 0xc6e04383c883d3) (w 0x254a260c9490941 0x70c13b44e38c12 0x147602d87228387 0x240228fc2970f7d))) (q (q (w 0xb7409c4635833e 0x195e2c587c28273 0x2ba383c29b1215 0xa7449840af81f2) (w 0xb6e14d82da8f87 0xd4a432c57d10c9 0x163417143418682 0xd4e14b879c85c7)) (q (w 0x195a0b1c58102c5 0x1fc49945818536 0x150433e84b28b1b 0xf54467413f827e) (w 0xf5627086450f7e 0xc5618a884f1259 0x59a09fc54d027d 0xa74133413b8276)))) (q (q (q (w 0x13061e884c084cf 0x13044b0848107d9 0x1d4c2bf872f12ca 0x61c0c686a087db) (w 0x138632685da8983 0x4fa2bfc0cf0d7d 0x1ed4145413f8aae 0x195e0d3800c8c8b)) (q (w 0x9ea35fc13f0f41 0x78213dc0f506e2 0xc344b440298052 0xae015811683c3) (w 0x1afa3cec05909ba 0x1f1420747bf8aae 0x213e04b8168881f 0x7fc00f822903b5))) (q (q (w 0x7fe1048300803f 0xd12104c2250429 0xd741d4800f0026 0xdb42db430186be) (w 0x167c2eb43458092 0xd7e07d843286bb 0x119a1a2c0fb0689 0xe7424443a990ca)) (q (w 0x24c05344338736 0x167e3d681168913 0xa9e13682a7066d 0x175e34f80550e5d) (w 0x45a467c3710c5d 0x23a616380c10d02 0x1bb21c0c8070701 0x11f43d446ed870a))))) (q (q (q (q (w 0x237602c88dc900f 0x71c47449018e5e 0xa6c0dd48e982fe 0x24a60d982669217) (w 0x1ed22b9c4810ae5 0xf7c1cc492d8fd6 0x17a433a493187c6 0x98613082149267)) (q (w 0xe4a1c5c0730715 0x21721c9c41f00e6 0x13c40c4949809e 0x31405c85a8809f) (w 0x42e085829292a7 0xa4e1f783f90015 0xa2a085c1eb0215 0x7f20f5c1e7052e))) (q (q (w 0x74441382590c72 0x1c40d1800900fe 0xc3445540098556 0x63c12984b083fb) (w 0xfbe14f85be84b3 0x20a22dfc18f0925 0x15043a4482989e2 0x6240bb868c9157)) (q (w 0x1b1c0ba869092c3 0x1afc3a4469192c2 0x1b1e23e88468d7f 0x1b1a44bc897022d) (w 0x155c37249618b22 0x1b9409f86e092cb 0x259e2ac87388dc3 0x25a63df854b0e65)))) (q (q (q (w 0x16440d823303f5 0x1ecc1744233838e 0x12ba198c29b0662 0x1b940b147b3869a) (w 0x22320b1c969027e 0x58c15f833101e2 0x5ac061854d0e02 0x1aa449c82db0d76)) (q (w 0x25a409f85910dca 0x3242a6870082c7 0x1d02198c13f05b7 0x4fc31789398a92) (w 0x1c0437c85c30f56 0x9c4475496d827e 0x23ae26584d90e82 0x1c9c20182711225))) (q (q (w 0x45c029869900b2 0x1aa4198854d12da 0x25a409f81630df2 0x1a3c31749138b22) (w 0x117c0f084b88c5f 0x25a409f859112c2 0x2ac123880a8d1f 0x1a3c2b882e90666)) (q (w 0x1d04473862f0a02 0x97420188eb1226 0x16434c8727036a 0x25b408b804100a6) (w 0x1b942c885410e92 0x1aa419881630df2 0x25a409f854d0e02 0x5b446d86cc84bb))))))))) (q (q (q (q (q (q (q (q (w 0x4fc35482130d76 0x1d02109c25d12d2 0x18ba12ec4d90a12 0x12e428a874111ce) (w 0x25842c8825d03c2 0x1aa419881630df2 0x25a409f854d0e02 0x4fc45582130a02)) (q (w 0x3243d7416392d2 0x58e494816283c3 0x25940b142138dc2 0x150410984090b9e) (w 0x84e02c860e82c7 0x1dfa12ec4570871 0xfc26142e985a2 0xa74495403f8c16))) (q (q (w 0x70e16781c28663 0x7ea167c5950fc9 0x100e12980570bba 0xb3a21cc38512cd) (w 0x20d2167c2a5034a 0x8fc0f688770cae 0x109c3ff828d051e 0x10e439944c3854a)) (q (w 0x6b416c83388873 0x14260c487848673 0x1c0228ac4f10f75 0x9b44ae45918aae) (w 0x17762c1879a8b9f 0x1bcc37685590dc9 0x18be05f87468c1f 0x20f2307c9650c1d)))) (q (q (q (w 0xabc49d465788b2 0x117420a468f8b2e 0x1b860c488c4882b 0x1bb605d80c70b4d) (w 0x23ea20ac41d0829 0x2122379c599080e 0x1d1e14a83790076 0x1dfe06b80e50c45)) (q (w 0x188a3d2c1070f49 0x188a3ddc103020e 0x15ba41ec06500b6 0x1e1243bc6010eea) (w 0x5ec1974785831e 0x112424a48c584a6 0xb2432448db87c6 0xf9c411878491d7))) (q (q (w 0x119422b800a9047 0x227e22c889e91f7 0x244e05880b302a9 0xfa2494c4350295) (w 0xfa624a848f079a 0x55e0ab82bb02b5 0xaee1668183065d 0x105243dc59310f5)) (q (w 0x162404e441581c6 0x1e8c33a83ac813b 0x1c241f183df0bd2 0x193c2fd8219092a) (w 0x17242e587750c0e 0x159a1d6c4450b86 0xf7c2fc80ef11b2 0x1e3c32f844507c6))))) (q (q (q (q (w 0x247419645678eea 0x193c30482190cbf 0x17ec33a8567092a 0x24c22b3c4450eea) (w 0x159c32384950e12 0x205407b85a70b52 0xeb40e487190036 0x1e421d6c445031a)) (q (w 0x11141de8495100a 0x1c2628989468acf 0x11ae1cd83a308d5 0x22a109c2130925) (w 0x262045c39d08c2 0x6c43b44247848e 0xfc41eb84fa873b 0x91410a43d780da))) (q (q (w 0xae429f853d045a 0xbde17b8882848b 0x256a1f8c7050e01 0xb62188c1a50622) (w 0x1cec0ca830504be 0x91e1ed8246832b 0x12602880490b41 0x146305803f068d)) (q (w 0xd0212fc59107e1 0x9c442840198032 0x16e02d8488860b 0xbaa033c0670e35) (w 0x1e8a175c2710b32 0x166444f434188e6 0xfc622b895887b7 0x1842103c58b040d)))) (q (q (q (w 0x37c045448987be 0x157227dc1a7000e 0x61c179459189ba 0x1c4159889285e7) (w 0xd1c1e987c68c23 0x3cc07b87fc868f 0xcbc08a824f0e0b 0x19ec33c86090b96)) (q (w 0x19ee26e81770b22 0x3de07980f70b41 0x1c6617f82fd0b49 0x16426e83950b21) (w 0x1c6e12581fe872b 0x1d2239dc1770d65 0xaea3b4c73d027e 0xec43d142bb84a6))) (q (q (w 0xcbc195856f046a 0x224210cc2190bf6 0x10fc47042358356 0xcae1d7848f0926) (w 0xec622884590cc9 0x14522b7c5410d7d 0x13c43084515855e 0x1e4626b88748c23)) (q (w 0x22a3e3c4871241 0x24f4122408b800e 0xc560c98314848b 0xfb23fec20b125d) (w 0x2e413d43ed8d4e 0x1a9e061886884f7 0x19ea402c18f1045 0x11ec10c467b80b2)))))) (q (q (q (q (q (w 0x29c11e80988433 0x100404e423d815a 0x103423d80189047 0x162440340198816) (w 0x10363da85768817 0x1ed2128c2cb04a1 0x233400c447b8c1e 0xa0e14185768033)) (q (w 0x15aa403c5570ec9 0xf8c22144318862 0x23428983c88887 0xa9441984c28793) (w 0x20ce14f87e48987 0x4ea428c58905cd 0x23d2434c4850322 0x9d4261487589b6))) (q (q (w 0x62431944c38a8a 0x1614173489380a6 0x21e41c288068b0b 0x21e62428576900f) (w 0x17a2120c4e50481 0xaa43ed48cd88f2 0x2386403874a91b3 0x12a436c843b05a9)) (q (w 0x151c3a4829505ca 0x7bc000873f035a 0x1c0405b84db0952 0x1c3406186bb0192) (w 0x454016891a85ab 0xe642d881890dc2 0x1864077871f0796 0x19bc33b878f0006)))) (q (q (q (w 0xd3426d855d072a 0x1c5c2a3874900b2 0x78438080010e8a 0x1c0436e85cb0952) (w 0x58c39f42e583c2 0x1d2c0f087010002 0x18ec3e643958952 0xe5438685b185ca)) (q (w 0x1fc216dc74b05b6 0x172c08b816b0dca 0x16c438687cd0c76 0x12a4000873f00b2) (w 0x1fca1cac1e10e02 0xf2c01685a10882 0x186c31d871f0ff6 0x2ec06382d505ca))) (q (q (w 0xb6c1a687450e2e 0xdbc1a588bc805b 0xd0e48d834286df 0xfac0c482530c65) (w 0xbc1a585e50c52 0x3bc1e5836f0686 0x18ec32c871f0ff6 0xb417280010c36)) (q (w 0x1c0416d839505aa 0x1d1438b805903c2 0xb61a684db0952 0x45a077c2fb0519) (w 0xcba16ac1131292 0x93c165850510ee 0xb96200868885b7 0x8be11783c706ed))))) (q (q (q (q (w 0xd0e2b586710d05 0x1ba21a5c5891195 0x72432f436f831a 0xfae0e4891c872b) (w 0x2d2130c26b04c1 0xe8c23441338266 0x18f41e744418736 0x191c221450588ee)) (q (w 0xda430a44438006 0x12341c0436987be 0x21742d48049068a 0xe642838760868b) (w 0x112c44743818cc6 0x16a612585e6891b 0x12522d8c3df0925 0xef441d45e58432))) (q (q (w 0x186e45a866a8c2b 0x143c2b8893d0a75 0x18a646c825e8a1f 0x97a319c481124d) (w 0x1f4c3a142d785ae 0x126c24b850e8c7b 0x146c2b987a90972 0x125e37287d30816)) (q (w 0x114e229845f0971 0x117e23e84810971 0x129422883f30971 0x1cca1f9c89f0942) (w 0x11dc109449b805a 0x155c39344a182f2 0x202c12184ba8a1f 0x24641458561020e)))) (q (q (q (w 0x12ee18685870562 0x1ec42ac83850e59 0x12ea2b9c55b0852 0x15cc2ca856109e2) (w 0x151c12f42b18562 0x145411f82088977 0xae412283870f92 0x173c3c5833d067e)) (q (w 0x13bc2ca82af04da 0x7f418682f68413 0x165414f8833105a 0x21cc01b882e847f) (w 0xbda01bc4010c82 0x20b42c0830d070a 0x1b7c2a0829f1066 0x248c11f42458b2a))) (q (q (w 0x82414f8541061a 0x82625d8275048a 0x1c9211fc2e90c41 0x150439885450fc6) (w 0x30411f85f70f6e 0x1ff416c890a847f 0x9b436f82750a86 0x8fc35b84f10b2a)) (q (w 0x151425f8724847f 0x170c4b5872a848b 0x1ca434a818b0a86 0x91435b81ad0352) (w 0x1bd42a287250192 0xba20c5c209047e 0x62c310423f86e2 0x3e41f786c48317))))))) (q (q (q (q (q (q (w 0x1be4064890701e2 0x241a122c6f70df6 0xae614f83211012 0x6841f780f10d4d) (w 0x233a0d0c16b0d9e 0xae43a681a101f2 0x241a0d0c0c902d6 0x3c442d42b98192)) (q (w 0x5ac0d0873f0572 0xfbc36541a1853e 0x233a15cc0f101f2 0x7f43fc42f782d6) (w 0x1eac32182bf061a 0x6a434b88010b86 0xae417b80c10d72 0x68439b87330e6a))) (q (q (w 0xa7c41888e1048a 0x62c2a0859502d6 0x6862a285430412 0xe1c295851906ed) (w 0x76c28a41a987f2 0x6da031c00500c6 0x211c16c88ed02ca 0x1a3c03a890b061a)) (q (w 0x21cc1e0838c80eb 0x8a430e837700c6 0x14f412180750a2a 0x173c13681a9003e) (w 0x150c2ca878b09de 0x6da00fc2af070a 0xcdc14982d910f2 0x18e202876d03b6)))) (q (q (q (w 0x145403182251215 0x14fc29b83870a46 0x1e2c2a08543003e 0x1a3c157826d0b9e) (w 0xac40c584ef0342 0x7e13a85950412 0xac400f894d0d51 0x11641aa401f8976)) (q (w 0x1d63c788c680c7 0x18aa0b2c29504bd 0x155c354418b8aae 0x20bc12083f68343) (w 0xe6c002842500da 0x155c35d41a986b2 0x14842ab84b8836f 0x76e2cc830d0d8e))) (q (q (w 0xce01a80330521 0x1d0a031c41900c5 0xe7c0c542098aae 0x76e28781db12ca) (w 0x97a112c55304bd 0x112c35c42438a9a 0x20ac4434245888a 0x1d02148c337054e)) (q (w 0x121409d42938aae 0x2e447983448277 0x71c33340c5818a 0xa7e1fe84a6852b) (w 0x17b2153c4630ae1 0x4fc35d42b18596 0xc7442242b98d72 0xc26184884485ef))))) (q (q (q (q (w 0x23bc19bc64d0c8d 0xcaa19fc4770592 0xbbc197824f0496 0xb521a2c47702fa) (w 0xf7c2fc8399018a 0x123c24983af087e 0xd7c1da8819106e 0x1edc22287f2818b)) (q (w 0x191c06243558bee 0x16432685c30c26 0x3160e3827b09b6 0x1282000c00104bd) (w 0x24a40aa427b81f2 0xb243e7890886b3 0xe1e0e3865486e3 0x1bc21c6c681129d))) (q (q (w 0x15ac437843b0a02 0x1eac2da86010d0e 0x22321cfc2c90802 0x19342e143af8592) (w 0xf063fa8000876b 0x10e21f7c35504ed 0x231c40343f78a8a 0x192c41043f9827e)) (q (w 0x1aa444d873e87fb 0x95612a861288b3 0x2b202dc19900b5 0xb3435d44858a62) (w 0x126c3a044a18e1a 0xa7e0d5829e8937 0x1cca287c6090ea1 0x2e402445198fea)))) (q (q (q (w 0xc4c10340b9822a 0x4fc3f18806840f 0x14ae1c286fc8627 0x220214fc461053d) (w 0xe3a298c193020a 0x121c427438f86b6 0x14de2188218890f 0x206229ec4e51045)) (q (w 0x11d42d840498092 0x153616487ac8a8f 0x97a2a9c44511d5 0x10fc33f40e181c2) (w 0x140c1f287768ae7 0x160618f887887cb 0x54a154c2a904bd 0x161e22788950ba2))) (q (q (w 0x97a176c2ed04bd 0x73c12f41d383a6 0xa06140825e839f 0x97a2d8c77d04bd) (w 0x36c12f40e981d2 0x35e06b825e81b7 0x97a072c0e504bd 0xaac12f45518aa2)) (q (w 0x7460e8825e8557 0x97a14bc29704bd 0x9d415a42998532 0x76613a81d8856b) (w 0x97a17ac27505e9 0xde412f42dd85ba 0x145e28b825e86f3 0x97a2e7c6d904bd)))))) (q (q (q (q (q (w 0x9d4108461d8fb6 0x83e107825e8423 0x322cdc59b04bd 0x215412f400d84ea) (w 0x190645f825e8c43 0x97a32ac90d04bd 0x245412f42e385c6 0xc0e13a83028cb3)) (q (w 0x97a28fc51f04bd 0x1fc412f41398272 0x198e352825e8cbf 0x97a1a9c35304bd) (w 0x7ac12f4667904e 0x26004825e83d7 0x55a338c91f04bd 0x1e9412f415784ea))) (q (q (w 0x75613a81d48d03 0x97a13ac74704bd 0xa4412f46838efe 0xa843dd812684bf) (w 0x203407883788523 0x1aa4061816b097e 0x6b40db844f0366 0x30e399816311c2)) (q (w 0x5d425c847f0d99 0x129c1e8869907f6 0x1664087843d0de6 0x148423084b886f3) (w 0xac1bc830d0d8e 0x1be402c80c909ba 0xcc438386a9085e 0x197c1bd84bf036e)))) (q (q (q (w 0x238406181db0b32 0x1b942ad873302c6 0x1a6427f83048057 0x2442061c79d02ea) (w 0x239a0bac2d90666 0x9243b187df096a 0xf1c0ea81750676 0x5d637c86e50786)) (q (w 0x56c16c85231015 0x1b3406180b702ea 0x12e446b83fb0906 0x117418686c70c66) (w 0x1be419886a90056 0x178c2cc81ad0e0e 0x24ac2ae86790b6a 0xfca061c1db0dca))) (q (q (w 0xac0d9841d08be 0xba435441758b32 0x1d2c35d817503ab 0x157433c85b502c6) (w 0x1d2c0ea86ba82eb 0x10741ed41d582c6 0x16d40ba81d50366 0xac061855d0cf2)) (q (w 0x1d0414d83d48187 0x137426b87430df2 0x76c061837b09a2 0x204a061c02b044a) (w 0x1b6c3fb41758642 0xba422785f70f6e 0x1cfa0eac7330e96 0xe1c35d40c38186))))) (q (q (q (q (w 0x1be400f8833069a 0x10e42a1874109e2 0x11642a285970976 0x43c3dc80c30e92) (w 0x58c3a583210dca 0x70414040c38e7e 0x7ae1a981ea82c7 0x1cba0a3c435028d)) (q (w 0xb0415842d385a6 0x11f422a82348563 0xc162b684ae85b3 0xa020cbc19711ad) (w 0x201a155c0e50556 0x15440004333827e 0xde60db86c08677 0x155c2ac81fd0eb5))) (q (q (w 0xd661ac815a870f 0xf421c3c3870e91 0xe6e1cd83a308da 0x15ac43783b90a0d) (w 0x11cc2f443a38592 0xee624a848f07c6 0xf0e21382a510f5 0x122c06143c78e7e)) (q (w 0x210c39943d18e1a 0x20c425d87270a8a 0x69c35d85410e96 0x1ffc37c84270262) (w 0x1aec153874a87ab 0xa9e15f82c70592 0x1d021eac2a507a9 0x1c9a1eac3d50786)))) (q (q (q (w 0x194c15288fd1062 0xf0c3a089090bea 0x39c34186bb0e66 0x1be41ea80b701be) (w 0xf0e00283d10ffe 0x5ec20182fb10a5 0x1b3447385930592 0x67425d870d0e96)) (q (w 0x109c37280c30a82 0x20f434c801d000a 0x135424583c7000e 0x1ac37c806d0e4e) (w 0xa941c287430786 0x743dd84c2803b 0x763a484bb0e92 0x1d2415987b11051))) (q (q (w 0x1d24159882880db 0x8140e087d0833b 0x1504278826f0e96 0xf0e22382c7019e) (w 0x14c405283f50071 0x2dc148802300ce 0xb2422281c10fa2 0x9bc308874b040a)) (q (w 0x1aec0d1854109e2 0x43c21080710786 0x1cfc159870d033a 0x238a011c749003a) (w 0x1cfc0878421088a 0x19e3a4819d003a 0x22ac3a582c90fb1 0xf9c386818f00ce)))))))) (q (q (q (q (q (q (q (w 0x1cfc03680230d32 0x8e3a484bb003a 0x13340e0887f04f9 0x1d0c00f8515069a) (w 0x19e0118749070a 0xab2036c9190045 0x1aec0d287c30abe 0x1b43dd806b00ce)) (q (w 0x150c399874b0e82 0x12ec37285450ade 0x1aea011c7490046 0x1eec08c80df00ce) (w 0x1b4399874b0e82 0x12ec2a2856f0a86 0x1d2a011c0230e92 0x95442540678ade))) (q (q (w 0x1d0426a83e7069a 0xe143a18543003e 0x151434c8733048a 0x7439f81a5035e) (w 0x1b63a480230df2 0xb0c32383b90ce9 0x239c326853506aa 0xd341b484bb0592)) (q (w 0x1c9c3a0844509aa 0x15142ee85430e66 0x1d14036870d054a 0x1d241c287430e2e) (w 0x8c37c801d0e7e 0x1832033c06702d6 0x19c3668749054a 0x1ccc1f7872680cf)))) (q (q (q (w 0x1cfc15285450bba 0x1d044738749003a 0x8c2b7874b0592 0x12d41df81568047) (w 0x2284285808704d6 0x1d242a1802280db 0x2963a484bb0047 0x1d2206fc4bb0e91)) (q (w 0x99c3a541198fde 0x1b9406f81190be2 0x1c34033801d0e7e 0x1b94167401d814a) (w 0x1aec3a480a50e1a 0x7f40c5401d803a 0x296386801d00cf 0x37e38681fd0c55))) (q (q (w 0x221446081d50d75 0x162c25d84f10a8a 0x1b942a0837b0d52 0x151424d411982ea) (w 0x1aa42a181190df2 0x29406f8749003e 0x37e2ab80a58e1a 0x1d2208cc8b90e91)) (q (w 0xd7c4a9419d8ab2 0x162429041af85aa 0x9161f385be83ab 0xb24197821d10dd) (w 0x9562328862843b 0x99e2ab852b0dfd 0x9f603f80e902b5 0x14da148c4bf0665))))) (q (q (q (q (w 0x62156c3cd0592 0x66199878f0eea 0xb561c183cb0f21 0x27e04f80a1065d) (w 0x1be2050c5650825 0x12241a0426784ce 0x101410f432b8656 0x13343d9421f89ca)) (q (w 0xd562a1849a8683 0x1e7a017c02f06fd 0x135c2ae43698362 0x163c24b437f8e4e) (w 0x114a1c1c01d0316 0x1e7c41f802107a6 0x13941c1854b1116 0x62c2c78401084a))) (q (q (w 0x19bc1bf801d0a92 0x8600e85490e82 0x24fc147806b0f75 0x70447382a103c6) (w 0xa9c2b8827705c2 0x103213bc4630dca 0x9dc233851108be 0x1b944ab86bb10ca)) (q (w 0x1ccc01087ab0b1e 0x8612185490a96 0x179213bc199109d 0x19bc3ba86790c12) (w 0x292153c6770c96 0x81413342e18642 0x9b61368266840b 0xcca1bfc59b0d3d)))) (q (q (q (w 0x21f409c43839006 0x18a2107c825041e 0x66e0cd8671037a 0x6ee2c582690375) (w 0x10cc21b83d90cc9 0xc1c15e85770aea 0x12ec0cd858b0376 0x19c40de82e30552)) (q (w 0xc2445c419b80ce 0xb8415486d705ae 0x19e03384bb0336 0x1c8a02fc05f04cd) (w 0x155c06b80e504ea 0x19e25d82e100ce 0x19a0cdc4f104cd 0x1ffc13341bb897e))) (q (q (w 0xb3c1c285bc837b 0x156c00e81bb0c1e 0x6ec199801c8377 0x6ee2a284390ab6) (w 0x63436682e70e7d 0x634339426982ee 0xa2c0f182dc8553 0x1b4a0f1c2971246)) (q (w 0x1b5214bc6af0a2e 0xa5c28b85550976 0x6860d086b0857b 0x5f415e82cf8976) (w 0x214489835885c3 0x1aea171c20d05da 0x1b32173c6b901da 0xb9c0b886cb01da)))))) (q (q (q (q (q (w 0x82c0e782250cce 0x156436640ed8532 0x145c0b88297039f 0x12ec1bc420b859e) (w 0x230a004c009052f 0x18b41d0826f0072 0x40c105800900e2 0x3b43da88570516)) (q (w 0xa6428b82e10c1e 0xde2004c2cf0d02 0x12ec49f828903c6 0x74403582ab024e) (w 0x1c614c816b01ca 0x5600a817b0d85 0x35c3208353052d 0x145c03880150206))) (q (q (w 0x5c434640158d02 0x183c00480150306 0x1b52004c2cf0a2e 0x1c8a00ac6cd0aae) (w 0x166c311407186fe 0x12ec03885570d32 0x1c608181070532 0xa2c44185890471)) (q (w 0x13dc04587b506ee 0x1a642a8862305c6 0x40c08382990a2e 0xde412184250236) (w 0xaf40bd8071084e 0x82c0b5860f0012 0x1c421388b9059e 0xb3c0b582bd02f6)))) (q (q (q (w 0xa2c31c888280e3 0xb8c03287b51082 0x1a6c31680e100fe 0x41c08180710d7a) (w 0x5ec14c85170c1e 0xb3c004820b057a 0xde2038c16b05c2 0x49c07086bd084e)) (q (w 0x19640f68035106a 0x2410580710c42 0x5ac17082cf0532 0xd64af873e8013) (w 0xd2016c02d0e4d 0xd6004818d10a2 0x5dc01a81cf0da5 0xd648180098012))) (q (q (w 0x554438820d1175 0xbdc33382dd03ae 0x154414c860f01c2 0xec01e84c880e3) (w 0x102c2c48071021a 0xd4004816b0a36 0xa0201dc0090cfa 0xc743da82dd0ed6)) (q (w 0x12042bd4071850a 0x22e0ac89370a4a 0x22cc348868b0d45 0x15e423e84810026) (w 0x1c404582dd0a4e 0x4405881030166 0x240b583210076 0x5c43514011806a))))) (q (q (q (q (w 0x1cec350403b82fe 0x5c41bc403b8076 0x540088009070a 0x4601a8009070a) (w 0x1f5c36781770d55 0xe140c688d2806b 0xe140d080090022 0xc5c49440718012)) (q (w 0x75c3718155069e 0x89433385cf0882 0x38417b81eb05ba 0xa6430781030486) (w 0x15440b580710a2e 0x1aca038c0110012 0x1af2045c18702fa 0x22e045870302e2))) (q (q (w 0x1c4008810f0a2e 0x130429486aa8163 0x4403880b10167 0xec48180b28023) (w 0x5dc00a403b8012 0x6840048903070a 0x682038c009070a 0x155c01640b1870a)) (q (w 0xefc012873500d2 0x3a413e81d304aa 0x21429c85b10c5a 0x1a6c3a9874d090e) (w 0xb740588189031a 0x89c09d81bf0272 0xd418f810b03d2 0xe140b5803b00e2)))) (q (q (q (w 0x4428f82670aa2 0x5ec38140258012 0xeec40e88b70d36 0x110421a803908d2) (w 0x199c331823b0ed6 0x22c12180e1044a 0x145c087851f02d6 0xa3432c860f0c42)) (q (w 0x9432a820d0532 0x24da016c0090022 0x115424e814b1192 0x199c331812b0ed6) (w 0xa6428b851f01c2 0x1954106860f0c42 0xde40b880148077 0xb401d8517070a))) (q (q (w 0x5ac0048011004a 0x1a642ab869e8013 0x1b540bb86b08023 0x1b040bf86b0802b) (w 0x4dc06d8158804b 0xee202838a805b 0x188c038c3850c49 0x2c627982668117)) (q (w 0xb92059c7e90665 0x162431940d7884a 0x386084881e81b7 0xcca072c4190cad) (w 0x136c11940e99022 0x4262ce833281db 0x1d62085c2f10bdd 0x324406410d89f2))))))) (q (q (q (q (q (q (w 0x49e26b82d48237 0x215a095c1bf04bd 0xacc13341398f8a 0x98c133413b8ac2) (w 0x55613282668297 0x99a0acc25704cd 0x13b4133417b89ea 0x60e273826682ff)) (q (w 0x99a0c4c2a304cd 0xa6c13341a1855e 0x73e1378266837f 0x99a0e8c25b04cd) (w 0x1ac133407780ee 0x74e150826680d7 0x99a0ebc1e704cd 0x794133406f80de))) (q (q (w 0x796101826683c7 0x7b20f3c20104cd 0x7bc0ec41e983de 0x7ae0f782b483b3) (w 0x13120f6c43f0dcd 0x155c31141ef83ae 0x80404587228403 0x80425d87228117)) (q (w 0x80403887228407 0x6ec2ff82030046 0x196a011c2010e46 0x13f2038c1d70306) (w 0x3241a683410142 0xcf2050c6510f1e 0x10c415341bf837e 0x12541e6866f0eea)))) (q (q (q (w 0x1e72100c6770c96 0x6ac42c41818302 0x82e0c684b08407 0x1c3a080c1010c01) (w 0x6ee1c286af0376 0x7460aa81d10429 0x176c025802f03ed 0x107c1c7402f8c26)) (q (w 0xd341824005800a 0x15f41d4404b889e 0x7a604981e883ef 0xc605680310151) (w 0x23dc09781070115 0x4bc019808a825f 0x4be18681be8067 0x1f92075c8fb01d5))) (q (q (w 0xe144af41bf853a 0x60c0f2423391a2 0x40c48c41e583ae 0x14b429985748473) (w 0x78e0f1828e8477 0x5fc28681550a7d 0x95626f866a82ff 0x95e228847d0945)) (q (w 0x4c007800b0115 0x3e04a81e88017 0x95c25284810015 0x4e20c80e50802) (w 0x17e02f806b0115 0x1ae11182290409 0x2a072c2330e7d 0x7562c481d510f2))))) (q (q (q (q (w 0x17aa04bc0970015 0x24e447041e9849a 0x88e1648333040b 0x66443484870015) (w 0xde425088b0849b 0x155c01542578ab6 0xcf40ac83388057 0x1c40c54159835a)) (q (w 0x17c0e881e484b7 0xa3c1458103062e 0x19b202fc1d703a6 0x90c470410383ae) (w 0x57401a839483a3 0x5763178278806b 0x774341816303e9 0xa64146828b020e))) (q (q (w 0x58e31e88e0820f 0xccc0eec2fb0aaa 0x1f1c2c0800a83cb 0x15f40fb81050322) (w 0x238435486bb0d9a 0x57448e41f58c1e 0x5f422285fc82bb 0x97e0f280e50592)) (q (w 0x98e16484450685 0x17ca132c2c90bf9 0x934036856b0382 0x1c9c3a0810500e6) (w 0x1a6435486bb0d9a 0x111416483210ac6 0x137426c85570fea 0x5ac0c782630996)))) (q (q (q (w 0x11143e580b704ca 0xb2412d84bf05f6 0x97e072825f03ca 0x159c47781ed1199) (w 0x1dd432585eb0fce 0x19bc33b82cb0f1e 0x98e0be855d0962 0xe0411b85d50399)) (q (w 0xb2c2b383cd03fe 0x6c37488110952 0x1d141e0820b031a 0x192c33c85e30b96) (w 0x17ec3c787e70cee 0x11142ae866f0eea 0x13642a887408037 0xbfc2ab874504c6))) (q (q (w 0x145c35441cd85fa 0x7342ab801b0d9a 0x145c356401b84b6 0xcea131c5510da2) (w 0x6c26c82630aae 0x97c12d81e5039a 0x8dc014401b91aa 0xa60e387e103f6)) (q (w 0x16aa00dc01b01bd 0x7362228775076e 0x15ac2b4844d0219 0x7762ab81dc83cb) (w 0x182419782f90ad5 0x97e33787750cf2 0x1574337877503c9 0x1aa20f2c2ff05fa)))))) (q (q (q (q (q (w 0xb2419181070392 0x24740f28107857e 0x172c2ab871705f6 0x96c2ae86790bc6) (w 0xfec250825e83cb 0x1b3424181d5032e 0xbec2ae81e504bf 0xc8400d85890aae)) (q (w 0x1c5c17d810683cb 0xa40ef815c820f 0x41c19780090fc2 0x1c5c3a2891d0bb2) (w 0x172c2f185b504be 0xbec2ae86790c12 0x794190825b0b12 0x6c2ab874503ba))) (q (q (w 0x41e2c487868053 0x822014c02901bd 0x57612d84d3020e 0x7dc3a083030395) (w 0x2942a480210486 0x85c2c4840d08be 0x21c05b81568397 0x440db82c508c2)) (q (w 0x23140b581710012 0x72c47082cb065e 0x96c2ad86090b6a 0x1b3422f802b014a) (w 0x85c2c4840d0906 0x6c2ab815d0052 0x157433c860f05f6 0x6e17d801b02ba)))) (q (q (q (w 0x1d440c3817d03e9 0x22014c8d5065a 0xa6014802b8592 0x1824196802b0651) (w 0xa2015c55d0cf2 0x5f43668329063e 0x182439f80a5065a 0x155c00d855d0cf2)) (q (w 0x1aa413482728053 0x155c00d88e10042 0x6c01580290b12 0x2382010c557014a) (w 0x1d042a980298a92 0xca430085570e7e 0x8426c801b0446 0x1544149401b84b6))) (q (q (w 0x96c01084d90036 0x134c104401b81be 0x24b2015c02104b6 0xac28d87270802) (w 0x96c26e84cb0c1e 0x842ab815d0b12 0xf7c1c0401b8036 0xc942b3849507d2)) (q (w 0x17b430f865d039a 0x11142fd85eb0b4a 0x863ba878f0fce 0x19d430f800907d1) (w 0x17ec2a9800311fe 0x155c3a284450042 0x1dd4127824b04a6 0x157433b864b0cde))))) (q (q (q (q (w 0xae3bd82428043 0x1734085821f0e4d 0x1d043da802b0572 0x58c47081d10d32) (w 0x19bc2da86510052 0x183c129855d0cf2 0x12dc00d824904b6 0xa62ab818b0a36)) (q (w 0x84052402b81be 0xac2ab801b04b6 0x812010c5570e7e 0xccc015c25b09b2) (w 0x11143ea410b8042 0x6c01081f10aa2 0x1364149810b04b6 0x39406f825b0042))) (q (q (w 0x37c01580288043 0x10409340298aae 0x80c001834d0f46 0x1d0412b8761122e) (w 0x1c9c26f8501045e 0x146c29e809d0a76 0x19dc3ba86190316 0x1624124855d0cde)) (q (w 0x92c19080290ac6 0x155c38b8745049e 0x94c2ad8011080e 0xe010801b04b6) (w 0x132c269809d0411 0x94c00884070006 0x6c124825b0ab6 0x22a001c0df0042)))) (q (q (q (w 0x24c09b80ad00ca 0x59c04683ff04c2 0x93418c8169062a 0x93200dc193020a) (w 0xbf41954021820a 0x155c00187328053 0x102c12a800a8007 0x802015c51b0b12)) (q (w 0x192c166837d0896 0x4ba046c1870cee 0x13c33d409d8b16 0xcb417f82b081bf) (w 0xe642f486750962 0x13740f682ef0912 0x192c46d86790c12 0x8a085c5910cee))) (q (q (w 0xd8c321402381ce 0x25c05540e7838e 0x73c04bc1931142 0x49e3b385b90d3e) (w 0x3da05cc0b90ddd 0x17e405c80f30092 0x181c2e2864b0912 0x63416488ad0c06)) (q (w 0x84c02787048093 0x193c1ef84790b96 0xbfc0c680290f46 0x45a014c04905fa) (w 0x1e843b240498a9a 0x3ce1cf88f88173 0x1582097c64d11c9 0x4de2ca819b0342)))))))))) (q (q (q (q (q (w 0x57608b80a10b85 0x58e28583ff0635 0x1db20b8c54f0e79 0x52e30788390296) (w 0x2a0d0c5450e15 0x19920dbc46508ae 0xab424a41cb898e 0x1dd4303864f091e)) (q (w 0x7362e185c90b96 0xb720e8c60f0429 0x183c16b41dd8c1e 0x796307839083bf) (w 0x20aa0f8c60f0c39 0x183c3b641f58c1e 0x806307892a83ef 0xc42101c60f0661))) (q (q (w 0x183c20642058c1e 0x84e30782608413 0x83a0cac60f0329 0x183c02f420f8c1e) (w 0x566307815880bf 0x19120dfc60f037d 0x183c00d42158c1e 0x2a412382ea8037)) (q (w 0x7dc115822d0062 0x6d4430833d0616 0x1cf2054c599080e 0x10243d041b5897e) (w 0x6fe2c581be83ef 0x104a10bc31f0035 0x52c0ac421f8fba 0x78439c414b835a)))) (q (q (q (w 0x1fd43ae41598eaa 0x3c0b441ad8e72 0x3e41d7400f850e 0x7f438941e18e92) (w 0x5b411f41fd8232 0x22a20b6c0f90182 0x206c076836d0386 0x1dcc2ef82c3082e)) (q (w 0x170c2e085c70f56 0x462076c1c700b2 0x1efc3b2422380e2 0x73408b422b8e92) (w 0x8b60c680c10896 0x182c01f831f068d 0x1d7c0c680c50eae 0x8ac08c87490592))) (q (q (w 0x7f43a9872f0446 0xa201fc7210d62 0xaa42b983e3049e 0x1b5407c847704f6) (w 0x88c11582c9007e 0x1d7c3908753031a 0x1ac439781fd0e92 0x170c3d582e88053)) (q (w 0x3160f086d4807f 0x162418f819703a9 0x7561d3842e832f 0x146c20587c1072d) (w 0x15643ad818303ae 0x1d242c4820902aa 0x75425241e18052 0x78623781e083ab))))) (q (q (q (q (w 0x1d5a117c8510051 0x304474831302e2 0x23742e1878f00b2 0x1ac436a872f03c2) (w 0x5c63a481fd045e 0x8bc00a80c50d61 0x15da062c22b03fa 0x1a7c129832705f6)) (q (w 0x32439e845d046a 0x181c0b886c1018a 0x5446e85c90b12 0x11bc0f0822f0daa) (w 0xa4358872f0e92 0x3160fe822b0592 0x94060803f022d 0x7f411586b10d82))) (q (q (w 0x5c62418196807f 0x7ba01fc03f0052 0xd941b5875b0306 0x1b5400a80f90b6e) (w 0x1ac43978749007e 0x1d5a0c1c0c503fa 0xdac3ad80ed0c16 0x3e446e85b706ca)) (q (w 0x60c01f86d5002a 0x1cbc0fe87490ebe 0xfe062822b0d62 0xc7c24383b1085d) (w 0x3c40cf8635113a 0x3040b6888d0daa 0xb243a486c1004a 0x175c20381fd0456)))) (q (q (q (w 0xa42c486b1007e 0x22844a081d4818b 0x73c2c480c50356 0x1042eb8059080e) (w 0x1ac43978029007e 0x116c2c788ca8053 0x1fb436a403f8ed2 0xfc2be875308ee)) (q (w 0xfe23780290e92 0x123404f83b31075 0x16cc32586010d92 0x11d411688210b5a) (w 0x31606082c708e2 0xec447480b10749 0x1cf42a7834b0eae 0x45c2e1878f0166))) (q (q (w 0x30401481fd0e92 0xa0c0f340b38d62 0x554444822900d6 0x3b62c482090162) (w 0x1a7c135853d0965 0x2cc02080ed00a6 0x1ac401487490412 0x3143a980b38b12)) (w 0x1b04012803f0eca 0x7f43a4875f0e42 0x11bc014837b0d62 0x7f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412152194057900466201),(1,1736825),(2,70126183999299630343979141),(4,4362502177),(5,14631420108),(6,954848892909838389),(7,4665503911648129385541190712172585),(8,16644177936),(9,1153045213960806560),(10,9150296712871999447073),(12,1032472219304103796358718799944),(13,8191210140077953065105),(14,10268639318),(15,16711688264),(16,7527127353424409206929),(17,959350843269857414),(18,9150287705672744706081),(20,1117002668952191029),(21,127008962781390),(22,66497856775239681491230772),(23,125732122491488924701327367),(24,7674638256168252833927),(25,65289004850688287698993284),(26,29233155155864110894540176063082547909818365239321),(27,5192871332234592712073874016624800),(28,113260906135695),(29,7969898772232433508497),(31,9150287705672744951861),(36,37781330178395118065844232),(37,309517654655852341340592898077),(39,10330415394599735599109),(40,127008962625736),(45,7674561691126296838279),(47,15503401000),(48,9150490368207477612664),(49,1013427027905683604),(51,12953264180),(53,8744801627218558124072),(54,2810209715104670895458106916153251977264955445),(55,110510113595432),(56,1892392),(58,1878069770600488980),(59,110511187370024),(60,250091696365714678103039680517),(62,24483625863555102978187268),(69,9798992004),(70,13909408034861166895133),(75,65894131807252909323853960),(78,106114684551208),(79,11806281034482084618249),(80,1032479775496354295908254785561),(82,704576),(84,1013416031379914897),(87,26296055177628833498177540),(88,15638011944),(89,5111781306389974887755793022844957),(92,136347764326484),(97,106113140523094),(102,623989487800123290906336002184),(105,119687567288493311217205314),(106,9150292209824074612856),(107,123708548309145),(109,123709823770784),(110,117108659953811),(111,3122269042073628697510251163484095463016357913),(112,87421711712403),(114,1835104),(115,3837377668281373466665),(116,12986944728738264948768),(117,7969952819826344042629),(118,1013431975439040552),(119,12349259839),(121,2854811204837341272625492087886730655500148756),(123,14647012049144898576388),(128,1445708812404367385),(129,15503794216),(131,15503990974),(132,3579091736499086163988),(133,20771641868173959839391464044267569183),(134,4021840609816753848364),(136,4612140928723895984157),(140,16644882552),(141,3394583744670089814038),(147,614084153359024889931694931984),(149,633883637795520632511884476468),(151,126039667239218346755268649),(153,82473305399323),(155,136903694753832),(156,12349440150),(157,9445854489604351270952),(158,999920078253432979),(159,16979255381),(163,995397782834741403),(165,9445746381770670186536),(170,11879686184),(171,5111711971772292256281481385705525),(172,569521334664871854867128590361),(174,20771276772418066938952621419057545224),(175,106389051208803469509255191),(177,8449599690390092619921),(178,12953526324),(182,4612077860734107885593),(184,15100797085),(185,4612122919272316133405),(186,136902151184470),(189,136904835670056),(191,1153047412648288296),(192,36573585040478146920652820),(196,16711622696),(197,1884281),(202,1153027619828261021),(203,123709957595293),(205,16712015912),(206,16643981415),(208,136902083248192),(212,1013422629590343813),(214,623991300856338407472222347289),(215,1012719580152844824450391343129),(218,9150539892408470380573),(219,121510330744989),(220,1513259508011958288),(221,136896043286552),(222,136904298405928),(223,106113610784921),(225,1387177408263987241),(226,89464348029149190027550728),(228,983009019136208714960300400665),(229,5030577385224453465862169294897272),(230,695760084589329389408634708000),(231,11879456808),(232,12483674284),(233,12416393256),(235,15503515688),(236,1026911433608568873),(237,123708011126856),(238,103915527053364),(239,106115557081140),(241,101165137190952),(242,9445804950007913373841),(244,1000352269719158941943463141393),(245,9150449853403419287593),(246,12987070831177366765599),(248,106115221422132),(250,15503728817),(251,16980287608),(254,16643981376),(255,3910993502291873857566),(256,123708011643037),(257,123708011421849),(258,9445602261634255134873),(259,127008492757151),(260,17181687980),(261,36573843402994766131363865),(263,62870046294222966287826996),(264,1135012671898640437),(265,12483698833),(266,12349440166),(267,999886538988003473),(268,517282369375186869726752533728843304239136),(270,114859759342582636816474144),(271,257519336601517054287587475464),(273,16643981352),(274,1744948),(275,11141374102),(277,16644014200),(281,15033172055),(284,12953264275),(285,15637921969),(286,515045321926098099812703469702),(288,1049451976365498502),(290,12986944728737325260817),(296,11806479192864682352657),(300,36573843402994766131306513),(302,120410818732189),(308,1152968787969187865),(310,12953460776),(314,12953116724),(315,67103020796429785594249361),(328,47834460495901),(329,15301812324),(330,15385071003414905135145),(332,12416393268),(335,9445746394416463192209),(344,15089999660526313381934),(347,5030552625516973389041000359534712),(349,11806479192864413949969),(353,1387177408666705956),(361,693321382779867144933582512148),(364,123709756252305),(365,37782658519626953905217568),(367,126456722808896),(375,11806479192865621934111),(377,563003286044024861),(378,1135012671898484789),(384,1031444175731146949),(388,127006546526383),(391,977365239832674376),(396,8191196629828961018006),(409,8322211925),(410,4612100385331193577503),(411,1589826197825953833),(415,2535551293664055691774224993951775),(418,3925366737142386083887481578132847604015636511),(421,1013431976714739913),(423,15503966398),(426,9187433359112258527257),(430,49183545467200383874201322732220628996),(431,10330568516987066195975),(432,1026937276696404100),(435,99135754568063921825587268),(436,9445746396615217979537),(439,106390084249001693230407705),(440,309515538592784010789588803604),(441,10367538570177045381128),(442,127558852665545),(444,16644276252),(446,12987070831177568362525),(449,1531277205459083332),(450,2040039),(451,16644579448),(452,8449622206189340754073),(454,215421214094072904975223300116),(457,70125556787483128968192145),(460,15053020595190753755202),(461,633901470742758149637293736092),(462,9445746396616224612497),(465,114861382656080365515874348),(466,1135034664748851407),(470,20771337609743357579739415999789916185),(472,9150598491986426708088),(474,1265567024655278121),(478,1711436583582441549),(484,8117504253867792375965),(487,12986944727638753157151),(491,534852666298923245296348700805),(496,3568263527607189246879915393821370851401130001),(498,309515538777373061912037949457),(500,871611341004838065631303827472),(501,381133864946563473257242248670869387993113),(502,76473708396327772757753880),(504,66196547657539709675143308),(507,2039892),(508,1531277205459083284),(510,194067829268500),(519,101166613782678),(522,1013427027301343385),(540,16711843924),(545,37782658542155949306093600),(565,1135030266232430748),(573,1564844),(578,77682302390743850795761800),(579,7637807818416556523665),(582,12987070831176628543513),(598,17181688015),(601,136354877866071),(605,2039860),(606,11806479192864883712025),(607,68725181423645),(624,1337624618693206057),(625,15975740591099454292000),(628,136904834859108),(637,8301958157964865118341),(642,29319845718415974894657558),(644,11806208974137992618001),(647,15975317252734615683097),(651,10671562804),(652,64077680562490220864774169),(654,74959046177398833338679416),(675,12986944724889437282336),(678,1265580219130355732),(680,1876020),(681,15385147560759206092853),(697,4612122919274396745760),(703,8486204891529061244949),(704,17181663391),(706,16711950495),(707,37782068079683264107937804),(710,74959267587870612826202232),(712,206716306792489),(719,2213847997219260760072),(720,1787965337157812228),(721,563000535318700052),(723,1823994134176776196),(724,119687567144357779625836585),(727,4612140932572992053308),(728,56825417196149820548546612),(729,3514653),(730,3547445),(733,3481873),(738,3449113),(740,3514649),(741,3547417),(744,3547421),(751,3481897),(753,3547433),(755,1783483730447679532),(756,14942340130748496445506),(764,14610298737421724516418),(765,1711436584052072507),(772,3547457),(778,63140865363454452717487103190998990864),(779,3481929),(781,42540001953666992496915770716896960708),(783,3318097),(801,1387164214594281513),(804,229256563753020),(805,3514721),(806,1878056573977665577),(818,1117012568181407864),(820,1116976830361927800),(826,14905446628855839596585),(831,4612122919274463854624),(834,9150598491985956544632),(841,2398346974700163596320),(858,9150598493086474805368),(863,16980574328),(880,10330469437794794242065),(885,9445746397715736240273),(886,14942245541958624911366),(900,9445777913566272553133),(904,1711473419906539573),(906,257515709381282286892631638024),(908,14352044306644888551455),(909,262462935697620345009482309662),(910,67),(947,1117012568382709880),(948,139104865648760),(951,12618009843414641926169),(952,4612100396326712680473),(954,3416445),(956,4612172460519766851616),(960,9150310206077084893214),(961,74960817064825511073480744),(962,11806353092076122742801),(964,101166211129494),(966,12349333654),(967,3416405),(969,2892097),(970,62871559003799854209179781),(971,187475121897532),(972,160950945671151468505186172948),(973,1153058407294894233),(975,9445746396615218036889),(976,16979525716),(979,869295894964723865),(981,3416373),(983,3726625148993387438100),(989,84122774044758),(990,4612122919272316141597),(998,1531279404348022804),(1002,563000535318700068),(1013,1153052362061512877),(1018,4612122914324849532953),(1024,10330613552982870114321),(1026,29319845655362830996938769),(1031,130856582103199),(1032,12987070831177568526368),(1034,10330505466592283009046),(1035,15973728415),(1038,62870636653085369849487502),(1047,8560302678878136598664),(1048,136904298799288),(1051,2150175607069896720337864199553028),(1053,262470492148165809933201719312),(1057,37782658488106155097006109),(1059,17181688001),(1060,12953518246),(1062,12987070831176427241489),(1071,4612122919273994092576),(1075,7674633752569565028492),(1076,8080529675635695755414),(1077,15503794374),(1078,12544240884268098854917),(1082,89464237222577361335427080),(1090,77380439978843246813446296),(1093,9445746397714729664665),(1094,2213847997219260776468),(1096,1013431976714305681),(1097,257511174986999934456344789009),(1099,25691887514808089223266312),(1100,11806353092076256960529),(1103,9445746394417000456352),(1104,7563957791726800871560),(1105,11806353092076257116189),(1106,68009493665100585403318407),(1107,4464580495728322191401),(1110,96718677692073663508422681),(1111,65289853509024612403519621),(1114,72241878047170969931948228),(1116,16644882519),(1124,140752992346319),(1135,1153049059767722065),(1136,2064508),(1137,16711123030),(1138,136353737015396),(1144,990909029500002437),(1152,5679688767732671858479633814249497),(1153,15503990943),(1154,9445746396615218012313),(1159,8194885793539350070424046468931616),(1165,15089819494548301324294),(1166,14610298723676822274079),(1170,99135754523020228232028167),(1177,2150158270771006118245676664365097),(1178,9150287705672744869909),(1184,1117016417612955768),(1185,215427258907669953401432776724),(1186,37782067949077225378332692),(1189,126454038454296),(1190,136899398918168),(1192,126457259679816),(1193,15089733919008555704326),(1194,26296350424615404213313556),(1199,126458870366295),(1201,140754133172311),(1203,126458064986196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x168406983fd1099 0xc64109404d809a 0x13434f8193056e 0x44c07880fb01ea) (w 0x1c8406e854d022e 0x634164846f0ebe 0x1fd439e825d0ece 0xfc358822b03fa)) (q (w 0xa43a484770daa 0xe6422483e4809b 0xb0c499832e818b 0x7343d586070892) (w 0x60e16485c30b92 0x60c08a80f10f19 0x1c8411181eb038e 0x11c40c683210ebe))) (q (q (w 0x1d2423b86d508ea 0x1fd439e854f0eae 0x456358822b03fa 0x10e02189530189) (w 0xe6430084490c91 0x11c1248953065e 0x10c34f8127012e 0x1d9c02681150082)) (q (w 0x1cf42a7825d0eae 0x11d423b87f50daa 0x1d7c390818d08e2 0x8ac16486b10e92) (w 0x10e0fe8029007e 0x1a14332813d0f05 0x5541d2870900de 0x100405880ed02fe)))) (q (q (q (w 0x1ac2023c5890412 0x7f411582c90b3e 0x1be22e834a809b 0x46c0d5843b1121) (w 0x1b5402980f90d3e 0x158c0268197008e 0x1cf435880c90456 0xfc021875300de)) (q (w 0x11e3a4802908de 0x5ac251843b0ee1 0x162420081fd0456 0x10c3a9806f0e7a) (w 0x1ac4014846f007e 0xff41be403f808e 0xb1c01f86bf0eca 0x1ac436080c103fa))) (q (q (w 0x1b5424180b28087 0x1b04358874902da 0x10c3a981fd004a 0x122021c6bf0eca) (w 0x27c2494047831a 0x17dc3d5864b0c02 0xa4093804704f2 0x10c3fa873d04ba)) (q (w 0x63444680f90daa 0x7f411582c9007e 0x1e32023c6b10e92 0x3e436a804703d6) (w 0x1d240c6888d01e2 0x8ac16486b10642 0x374045404783fa 0x1b5400a89548093))))) (q (q (q (q (w 0x10c358874902e2 0x1d4c0fe822b0592 0x3243d04015808e 0x22e2023c6b1002a) (w 0x13601487490206 0x9ac207858d02ad 0x2dc0c980dd056e 0x7ac021825d0ece)) (q (w 0x13433f843b0642 0xa400a80c90e7a 0x11c3b282c9007e 0x27e35881fd031a) (w 0x27c34f82530d25 0x153c3ab804d038e 0xb2400a80c90e7a 0x11c3b286b1031a))) (q (q (w 0x193431f409f83fa 0x2cc1e5876e8167 0x6bc1cc83370926 0x13433f8449076a) (w 0x6342b9809f0daa 0xfc3a4875f0e42 0x32439e854f0eae 0x1d9416486b1002a)) (q (w 0x1ba01fc1fd008e 0xfc3a980631282 0x5405b80c90e7a 0x5635880290086) (w 0x52014c46f040d 0xa4259403f853a 0x61433f40298e92 0x9c4360869f0896)))) (q (q (q (w 0x542c587a7032a 0x1b02014c03f0052 0x1d6c0fa820502e6 0xfc00a858b033a) (w 0x1d2401486d508ee 0x6fa014c7130456 0x8ac16886c1034a 0xa60148713002a)) (q (w 0x24c011c0d90045 0x9143c98784807f 0x11e032851c8087 0x72a026c0cd036d) (w 0xfc40ab826b1142 0x122c026801501c6 0x4a2026c0290642 0xc3c06e80e300c2))) (q (q (w 0x644082837b0e7a 0x2540a281d080df 0x9dc0b481670cca 0x1ef43b2409f8332) (w 0x75c25940b38a96 0x31608281d30f12 0x20c1ff8485102d 0x4140cc8209013e)) (q (w 0x203a041c065063e 0x2b404fc5810a5e 0x83413580810292 0x59c00380650106) (w 0x1e18f81050332 0x144c02881d90461 0x84c332800f0112 0x50c3c6822703a2)))))) (q (q (q (q (q (w 0x24c003808b0282 0x121c0b48167012a 0x112c402869f0332 0xc843d0876505ea) (w 0xa44082831f029a 0xa400a82c7018a 0x2ca003c7490e5e 0xa4439e800708de)) (q (w 0xa416381870e92 0x2e423b82f2800f 0xa400386d50522 0x34c07440078e92) (w 0x19403f804c801f 0x63c34f816b002a 0xa40be86d503ee 0x28a032c0070d82))) (q (q (w 0x18140b485bb011e 0x94c021878508de 0x132021c05707ce 0x1a7c0108047010e) (w 0xc7c08280dd0086 0xb2439780150322 0x1c36081f70eca 0x432021c0290446)) (q (w 0x190c0e185690496 0x16d43ba82ef065e 0xb2432786470c12 0x190c0e183a2809b) (w 0x17a43d587750cc2 0x1341a285470c02 0x11dc2b9867f0892 0x88c02186d50592)))) (q (q (q (w 0x1d7c39081f70eca 0x10e3a4872f0052 0x13619982c910bd 0x11bc23b82170da9) (w 0x88c402869f009a 0x1cf419984450592 0x1cbc01480150086 0x10e00386c10e92)) (q (w 0x21c02d80650091 0x1b5418f802107fe 0x1a7c00386c102fa 0x540148043031e) (w 0x4a407080468093 0x16c06a80490856 0x414010808707fe 0x5f434f86d5063e))) (q (q (w 0x1b04021816b031e 0xa42458015000e 0x4b40f18022800f 0x74c05880050cd2) (w 0x1c20f807700be 0xfc0554005802a 0x8e08281990252 0x22bc23582410725)) (q (w 0x101420f88f106b6 0x1a1c2e88150807f 0x584048821900fa 0x10c33481328087) (w 0x9c07f803f0116 0x2dc05e80cb0b42 0x124431381b906e2 0x1b5423b891d0e32))))) (q (q (q (q (w 0x92403984050046 0xaec451832f0d3e 0x192430085d30c8e 0x61c163844b05b6) (w 0x122c3af87210d82 0x5420f837b0e92 0x153c3ab80050052 0x8e0fb8765000e)) (q (w 0x1d94164812f0009 0x4a2013c02903ee 0x1cc20287950cd2 0xcbc34f82490346) (w 0x5f401386010f0a 0xb24071806f0daa 0x140fb87650046 0xa400a8409083e))) (q (q (w 0x193400c4005800e 0x6c34f87850c02 0x54237847108ea 0xb24222800706f6) (w 0xccc11184bf0d82 0x1d2401480050e7a 0x1b43ab4019863e 0x8ec3ea81c1038e)) (q (w 0x1a7c0398021012e 0x1d9c00c804d031e 0xc7c082819110d2 0x1da40038321002a) (w 0x1b0422285a3016e 0x1cf41998223097e 0x1e3a48029000a 0x1b540be84770099)))) (q (q (q (w 0xa4002873d000e 0xc404c40058e92 0x8441108085103a 0x21d2003c15b02ae) (w 0xb1c472801989c2 0x94c39780570d82 0x6e1c387130446 0x107444f89410dd5)) (q (w 0x2322011c1b10b12 0x143a981190b12 0x210c00d873c804f 0x88c013802b0eae) (w 0x1b0439780050ea6 0x6e08c86bf0eca 0x6c34f80230369 0x5436086bf0eca))) (q (q (w 0x12ca00dc0050ea6 0x94c00c875700a2 0x1cbc111874900ae 0x1c4c35f87650592) (w 0x6c0d380db0406 0x6600a80050ea6 0x29c13580390429 0x35409281230062)) (q (w 0xe743328087000e 0x6434f840705b2 0x69c35f820301b6 0x6c0b88589002a) (w 0x12b2003c0050ea6 0x1a142c484611282 0x143a9801b000e 0x15dc271863a800f))))))) (q (q (q (q (q (q (w 0x20bc06783490822 0xb1c2a784eb0e7a 0x162424f843b0d82 0x5400384250802) (w 0xec200cc0050ea6 0x10042c4849f095a 0xbec08388b88037 0x9e39e80cf0f32)) (q (w 0x643ab81c70036 0x94c163816f0e92 0x1b5411181b30e26 0x1c21286c101ae) (w 0x660028753002a 0x18408e811f0169 0x127c10681470032 0x162420084250412))) (q (q (w 0x1d4c00a800701ae 0x3bc3cc4019800a 0x9a00dc0b70242 0x1d240e3801b00c6) (w 0x6a433482c702de 0x1c4c12980191282 0x35c36a82230366 0x1b040028753000e)) (q (w 0xac30d401b802a 0x6c3ab84eb06ae 0x109400c89410902 0x16240038401002a) (w 0xe2200cc0050ea6 0x1094275802b006e 0x6e2c4888b0902 0x8e4186829d0065)))) (q (q (q (w 0x1d6c26781fa804f 0xbec2d08107008a 0x1c4c1298327123a 0x53c03d8135004e) (w 0x177c2d9860102a6 0x9fc2fa85f70f56 0x6c3ab81c700f2 0xb440d483bf019e)) (q (w 0x1d944a0843b0e7a 0xfb4445879f0026 0x1d7c390816f0032 0x10941bd8223021e) (w 0x1c06b86d50b12 0x1b040028753002a 0x3401e88a48027 0xf141df823d0076))) (q (q (w 0x1bac1f6839b1282 0x1cc0d8802306d2 0xdec08780130d3e 0x1c06b8401084a) (w 0x143a98589002a 0x241435a888a801b 0x1c2c4800d034e 0x1600a80050ea6)) (q (w 0x1e214817b0275 0x1cfa006c01d0d51 0x6b43a740138a32 0x6242cb814a802b) (w 0x1ccc2a280048033 0x15446f821e8037 0x1334168804b089e 0x1d0435d8699069a))))) (q (q (q (q (w 0x10b42a180190152 0x7c09b826d06f6 0x43c386859502ea 0x102447183850e86) (w 0x140cd801b0192 0x4e4035853e8033 0x1a640788407039e 0x170c02080550226)) (q (w 0x1d0413480a102ba 0xe143a181890a86 0x4c2c9819b0192 0x238c00d84090032) (w 0x624418401d800a 0x64009801d0e4e 0x6c204800511c6 0x1c341aa801e8033))) (q (q (w 0x6400d8409000a 0x1b340bb8896803b 0x6406480590b0a 0x102400e80130592) (w 0x8e00288e30036 0x108c2a180f30e81 0x164c011872709de 0x6400e82c90026)) (q (w 0x238c00d84090192 0x6244424013800a 0x6e00f81a08033 0x66c087837b0031) (w 0x66002801b000a 0xe1400c859505bd 0x10e200cc013000a 0x68400281370836)))) (q (q (q (w 0x27200cc0050032 0x10b413688470932 0x43c00f813706f6 0x4a00dc409000a) (w 0x6400d870f0ab2 0x142c18005070a 0xe142a289668033 0x5200dc0050026)) (q (w 0x4fc20483850ab2 0x1400c80130036 0x3244a186d2802b 0x16142ac83330592) (w 0x4c00d8015070a 0x56200ac0050032 0x5400283850a86 0x761fb80048033))) (q (q (w 0x4c20485590031 0x7c16f4019803a 0x4c00283850032 0xe142a187548033) (w 0x1fac23d401f800a 0xe142c2895e8047 0x6400983330fea 0x1d52013c0050036)) (q (w 0x1b4c2a1838d038e 0xb240138559070a 0x4c00d83330192 0x4e00c8005002a) (w 0x5600985590019 0x4c00685590375 0x25340064019800a 0x7a00dc0050026)))))) (q (q (q (q (q (w 0xccc22282c90b5e 0x7400c8013001a 0x9e009800d0ab2 0x341c281bd1295) (w 0x14009802701ca 0x4c4020835c8053 0x193401781a70bb6 0x2dc05f80d10afe)) (q (w 0x13a43d7834d038e 0xe1415285610996 0xb2401485930e3a 0x3400e83330032) (w 0x394002801b084e 0x342ac8013004e 0x5400f40278026 0x160c0038950803f))) (q (q (w 0x141c280270036 0x792003c013001a 0x13bc2148405116a 0xe1439686d30d3a) (w 0x1e141a485590b06 0x154c3cb86010706 0x641648007067e 0x141198445003e)) (q (w 0x4c006801d0666 0x1e6a003c01b004e 0x9c1c2872d054a 0x6c00280070b26) (w 0x3040c04005802a 0x155c0024007800a 0x4e0018004801b 0x155c00ac0710e85)))) (q (q (q (w 0x152c3a54019800a 0x3600680138026 0x1440c980f1090d 0x6343a086bb102a) (w 0xc7c39f864d000e 0xdec36686991206 0x182428485cb0e86 0x164433c866f0592)) (q (w 0x1400680a5002a 0x1c0bb80de800f 0x19bc2e587750e22 0x5438e85910cf2) (w 0x1405283210592 0x15540028557001a 0x142ab86a9000a 0x1d0c0818726800f))) (q (q (w 0x15540028557000e 0x13644534015800a 0xc002854f0e82 0x1c3200dc0050592) (w 0x34002801b03b6 0x1c6a00dc007002a 0x634456820b043a 0x19bc3ba86090592)) (q (w 0x157433c85b50586 0x2940e3800509b2 0xc3a2854f0e82 0x3dc400401d800a) (w 0x125423c85f91076 0xa542b28503091e 0x192c02781ed0c9a 0x19e433786770b96))))) (q (q (q (q (w 0x153c3a084d90aba 0x5e400287170e8a 0x1cfc0028003003a 0x5400680070036) (w 0x155c35480050aae 0x12dc00c4007800a 0xa4a006c0050316 0x96400640158a9e)) (q (w 0x6600982c9000a 0x3438e810b0e4d 0x6e0be8745000a 0x1eec1ad83d701d5) (w 0x38c20f80730252 0xc040b1401d8346 0x121c12e8021036e 0x1b3408281a3063e))) (q (q (w 0x6434c801d0036 0x6600380130d76 0x19bc00c864d0e81 0xb24002800d0aba) (w 0x29400280030026 0x39c006401981ca 0x153c3a0401b8592 0x4c20a83490036)) (q (w 0x122c061870d0d76 0x1400180070032 0x1c74046855c8033 0x6e00c8013000a) (w 0xaec21d839d0d31 0x193430087d50b12 0x342a78741038e 0x1074009801905a2)))) (q (q (q (w 0x294003801b01ca 0x142ab80050006 0x1c26c8014800f 0x14001800d000a) (w 0x12ea003c225000b 0x142a8400d800a 0x140c9820e8027 0x6619988e2802b)) (q (w 0x6e02e80690115 0x16c200ec00502c9 0x140ee401f800a 0x9e00281de8043) (w 0x2014c0050a2d 0x140f84001800a 0xbe00280ae8057 0x4aa018c00504e9))) (q (q (w 0x1414c4033800a 0xe60028066806f 0x22016c0050059 0x643b44005800a) (w 0xc39e400991c2 0xee00187488033 0x251201ec0030d61 0x240878379126a)) (q (w 0x14c1b986e0807f 0x10e48d82d28083 0x72417785a90659 0xef41f4404587d6) (w 0x172c3ba864f06de 0x187c0e480478b86 0x92c22286750bce 0xcd41d68253049e)))))))) (q (q (q (q (q (q (w 0x21341f04049888a 0x172c327836f03da 0x2002022c251008a 0x181c2e2864b02be) (w 0xbf422280450c06 0xd43188046808b 0x111419782cb0562 0xf3430a4035875a)) (q (w 0x192c1b7848f03da 0xd430086070eea 0x11141d682ff008a 0xc7c04f8766806b) (w 0x11e00e8200808b 0x26c00b83cd00f9 0x45c246848f0436 0x4042e18647097a))) (q (q (w 0x24d401280750b0e 0x1b0422782cd021e 0x1c01d40178032 0xa025c559004b) (w 0x1c43ad404d800e 0x12e006804b009a 0x56202801b0029 0x6e02582531125)) (q (w 0x66003800d0031 0x600980010e7d 0x7e00f83c50059 0x21c00f88670041) (w 0xd9443588b8803f 0x6419984450a0a 0x169c17d890e8043 0xbc07e828d059a)))) (q (q (q (w 0xd4401080f101fe 0x1e3c3ba83830bf6 0x42432786470c12 0xa436a8477079e) (w 0x1d5c390875f006e 0xccc22280050006 0x1c00980190096 0x193c01a850e8043)) (q (w 0xccc22283cf0092 0x3a016c04b0032 0x31c2f085a10c96 0x1040fc80f501f6) (w 0xb040ff82370036 0x14c12987851132 0x3e02580190666 0x5600a8193003d))) (q (q (w 0xd7c07480bb106d 0x171432583f910da 0x180430186070f1e 0x5434f800f0037) (w 0x203c1ba800b0756 0x1d7c45c851b09ca 0x8435882db0e42 0xccc3ab8445000a)) (q (w 0xc36a831f008a 0x4c003804b0032 0x1de425581f2801f 0x11bc408864f0bc6) (w 0xb040ff8237069e 0x111416d87851132 0x5434f825300a6 0x203c26583750016))))) (q (q (q (q (w 0x3c267875b0a36 0xb436a8045063e 0x5c3af8721000a 0x1d5c3a980210d62) (w 0x1c4c39780250666 0x1c00c804b0006 0x2c1d5801b0026 0x1d6c28d8375101e)) (q (w 0xc7c00784cb099e 0x1ac400b802d0daa 0x1c843ab875f0042 0x11143978713000a) (w 0xc3a980250666 0x4c003804b0032 0xe6402186b08017 0x3a436a84710052))) (q (q (w 0x191c1b38925079e 0x18dc3c785cb0c2e 0xe0c22284430c76 0x1c843af80250666) (w 0xd341bd8713000a 0x1d4c005875709b6 0x1c02580190006 0x2504252400b8026)) (q (w 0x1c00181ab053e 0x146c2728022801f 0x562c48401020e 0x6401d80f9007d) (w 0x5445c4017800e 0xc005803b0e5e 0xf2409c4015800e 0x13ec23083610cd2)))) (q (q (q (w 0xdc4b1894107f6 0x5c42c4837b0006 0x7a200dc013000e 0x249417780110dda) (w 0x181c00787cd038a 0xf743c785df0c2e 0x1c542e185c70b92 0x10bc02c80f91202)) (q (w 0x5c436a801b0d62 0xdec390875f0b12 0x243ab84db069a 0x64002803b0006) (w 0x1c4c009804b000e 0x1c00a80030016 0x140888378800b 0x1d5c38980150012))) (q (q (w 0x4c00380190006 0x261908005801a 0xf2005c0390009 0x2e003800b001a) (w 0xc34018858b0065 0x3e002801d1092 0x602580010015 0x1d6c1848027001d)) (q (w 0xc00e80010ab2 0x1e02000c007000a 0x74023802b002e 0x24000848b0006) (w 0x3400380050016 0x0 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h64 h91 h107 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1038,(R u120 Z2054 120),Z3615⟩,⟨Z285,(R Z1335 u89 89),(R u127 Z2416 127),Z3875⟩,⟨(R Z538 u27 27),(R (R Z1579 u27 27) u63 63),Z2753,(R Z4040 u107 107)⟩,⟨Z790,(R Z1843 u44 44),(R u127 Z3294 127),Z790⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1104 85),Z2265,Z3665⟩,⟨Z372,(R u91 Z1428 91),Z2484,Z3918⟩,⟨Z603,Z1606,(R u127 (R u120 Z2840 120) 127),Z4097⟩,⟨Z813,(R u101 Z1894 101),Z3321,Z813⟩⟩,⟨⟨Z141,(R u85 Z1167 85),Z2335,Z3752⟩,⟨Z471,Z1504,(R (R Z2641 u113 113) u123 123),Z3958⟩,⟨Z656,(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2973 121) 122),(R Z4125 u107 107)⟩,⟨Z883,(R u101 Z1937 101),Z3432,Z883⟩⟩,⟨⟨Z176,(R u120 Z1218 120),Z2370,Z3816⟩,⟨Z497,Z1536,Z2677,Z3996⟩,⟨Z746,Z1762,(R Z3103 u123 123),Z4157⟩,⟨(R Z962 u27 27),Z2020,Z3514,(R Z962 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 (R Z1059 u5 5) 21),Z2117,Z3619⟩,⟨Z289,(R u91 Z1384 91),(R Z2430 u107 107),Z3881⟩,⟨(R u91 Z550 91),(R u91 Z1584 91),(R u120 Z2790 120),Z4066⟩,⟨Z794,Z1865,(R u127 (R u120 Z3298 120) 127),Z794⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1109 85),Z2269,Z3690⟩,⟨Z403,Z1432,Z2541,(R Z3930 u107 107)⟩,⟨Z613,(R (R Z1628 u28 28) u64 64),(R u120 Z2886 120),Z4105⟩,⟨Z817,(R u101 (R Z1904 u69 69) 101),Z3327,Z817⟩⟩,⟨⟨Z150,Z1182,Z2343,Z3760⟩,⟨Z475,Z1513,(R (R Z2646 u113 113) u123 123),Z3968⟩,⟨(R Z669 u69 69),Z1712,(R u122 (R u121 Z2977 121) 122),(R Z4130 u107 107)⟩,⟨Z899,Z1957,Z3437,Z899⟩⟩,⟨⟨Z180,(R u120 Z1223 120),Z2376,Z3830⟩,⟨Z502,Z1541,(R u120 Z2684 120),Z4001⟩,⟨Z775,Z1771,(R (R (R Z3180 u58 58) u61 61) u64 64),Z775⟩,⟨(R u91 Z980 91),(R Z2034 u56 56),Z3522,(R u91 Z980 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1066 85),(R (R Z2142 u41 41) u58 58),Z3651⟩,⟨Z318,(R (R u91 Z1392 91) u123 123),(R Z2459 u64 64),Z3903⟩,⟨(R Z587 u44 44),(R u127 Z1588 127),(R u120 Z2794 120),Z4073⟩,⟨Z804,Z1869,Z3306,Z804⟩⟩,⟨⟨(R u65 Z115 65),Z1128,(R u37 Z2278 37),Z3696⟩,⟨(R u65 Z434 65),Z1439,(R (R Z2563 u49 49) u58 58),Z3937⟩,⟨Z617,Z1635,(R u120 Z2894 120),Z4112⟩,⟨Z821,(R u37 Z1908 37),Z3334,Z821⟩⟩,⟨⟨Z156,Z1196,Z2356,Z3776⟩,⟨Z479,Z1519,Z2655,Z3973⟩,⟨Z695,Z1732,(R u122 (R u121 Z2981 121) 122),Z4136⟩,⟨Z923,(R u101 Z1986 101),Z3458,Z923⟩⟩,⟨⟨Z184,(R u120 Z1228 120),Z2383,Z3860⟩,⟨Z512,Z1546,(R u120 Z2691 120),Z4011⟩,⟨Z780,Z1787,(R Z3208 u125 125),Z780⟩,⟨Z1002,Z2044,Z3564,Z1002⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1078 21),Z2260,Z3658⟩,⟨(R Z352 u69 69),(R u91 Z1423 91),Z2468,(R Z3908 u107 107)⟩,⟨Z593,(R u127 Z1595 127),(R (R Z2830 u56 56) u63 63),(R Z4084 u107 107)⟩,⟨Z808,(R u37 (R Z1888 u5 5) 37),(R u120 Z3310 120),Z808⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1156 85),(R (R Z2325 u105 105) u125 125),Z3713⟩,⟨Z462,(R u85 Z1475 85),(R Z2617 u49 49),Z3950⟩,⟨Z647,Z1655,(R u120 Z2908 120),Z4117⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1913 37),Z3380,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z161,Z1214,Z2366,Z3783⟩,⟨Z489,Z1529,Z2662,Z3988⟩,⟨Z720,Z1751,(R u59 (R u57 Z3013 57) 59),Z4149⟩,⟨Z933,(R u101 Z1998 101),Z3501,Z933⟩⟩,⟨⟨Z258,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2391,Z3864⟩,⟨Z519,Z1552,(R u37 (R u21 Z2710 21) 37),(R Z4024 u107 107)⟩,⟨Z784,(R Z1817 u107 107),(R u127 (R Z3262 u123 123) 127),Z784⟩,⟨(R Z1014 u28 28),(R u120 Z2049 120),Z3570,(R Z1014 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1040,Z2055,Z3616⟩,⟨Z286,(R u91 Z1372 91),(R u127 Z2418 127),Z3876⟩,⟨(R u91 Z541 91),(R u91 Z1580 91),Z2770,Z4041⟩,⟨Z791,(R Z1844 u44 44),(R u127 (R u120 Z3295 120) 127),Z791⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1106 85),Z2266,Z3668⟩,⟨Z378,(R u91 Z1429 91),Z2485,Z3919⟩,⟨Z606,Z1609,(R u127 (R u120 Z2841 120) 127),Z4098⟩,⟨Z814,(R u101 Z1895 101),Z3322,Z814⟩⟩,⟨⟨Z146,(R u85 Z1168 85),Z2340,Z3756⟩,⟨Z472,Z1507,(R (R Z2642 u113 113) u123 123),Z3962⟩,⟨Z657,(R u37 (R u1 Z1672 1) 37),(R u122 (R u121 Z2974 121) 122),(R Z4126 u107 107)⟩,⟨Z894,(R u101 Z1938 101),Z3433,Z894⟩⟩,⟨⟨Z177,Z1219,Z2371,Z3817⟩,⟨Z498,Z1537,(R u120 Z2678 120),(R Z3997 u107 107)⟩,⟨Z751,Z1763,Z3158,Z4158⟩,⟨(R u91 Z967 91),Z2022,Z3515,(R u91 Z967 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1060 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3620⟩,⟨Z291,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2435,Z3895⟩,⟨(R u91 Z555 91),(R u91 Z1585 91),(R u120 Z2791 120),Z4068⟩,⟨Z795,Z1866,(R u127 (R u120 Z3299 120) 127),Z795⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1110 85),(R Z2270 u107 107),Z3691⟩,⟨Z404,Z1434,Z2554,Z3931⟩,⟨Z614,(R (R Z1629 u28 28) u64 64),(R u120 Z2888 120),Z4106⟩,⟨Z818,Z1905,Z3328,Z818⟩⟩,⟨⟨Z151,Z1187,Z2345,Z3762⟩,⟨Z476,Z1515,Z2647,Z3970⟩,⟨(R Z670 u69 69),Z1724,(R u122 (R u121 Z2978 121) 122),(R Z4131 u107 107)⟩,⟨Z901,(R u37 Z1959 37),Z3439,Z901⟩⟩,⟨⟨Z181,(R u120 Z1224 120),Z2379,Z3854⟩,⟨Z503,Z1542,(R u120 Z2685 120),Z4003⟩,⟨Z777,Z1773,(R (R (R Z3181 u58 58) u61 61) u64 64),Z777⟩,⟨(R u91 Z982 91),(R Z2035 u56 56),Z3524,(R u91 Z982 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1068 85),(R (R Z2143 u44 44) u58 58),Z3653⟩,⟨Z331,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2460 u44 44) u64 64),Z3905⟩,⟨(R (R Z588 u28 28) u44 44),(R u127 Z1589 127),(R u120 Z2795 120),Z4076⟩,⟨Z805,Z1870,(R u120 Z3307 120),Z805⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1130 21),(R u101 Z2304 101),Z3708⟩,⟨(R u65 Z443 65),Z1440,(R (R Z2565 u49 49) u58 58),Z3940⟩,⟨Z618,Z1643,(R u120 Z2903 120),(R Z4114 u107 107)⟩,⟨Z822,(R u37 Z1909 37),Z3337,Z822⟩⟩,⟨⟨Z158,Z1199,Z2358,Z3778⟩,⟨Z480,Z1521,Z2656,Z3974⟩,⟨Z697,Z1735,(R u122 (R u121 Z2982 121) 122),Z4138⟩,⟨Z926,(R u101 Z1995 101),Z3462,Z926⟩⟩,⟨⟨Z185,Z1229,Z2386,Z3861⟩,⟨Z513,Z1548,(R u120 Z2692 120),Z4012⟩,⟨Z781,Z1791,(R u127 (R (R Z3258 u123 123) u125 125) 127),Z781⟩,⟨(R Z1010 u28 28),(R u120 Z2045 120),Z3566,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨Z61,(R u21 Z1079 21),Z2261,Z3660⟩,⟨Z365,(R u91 Z1425 91),Z2470,Z3909⟩,⟨Z595,(R u91 Z1596 91),(R u127 (R u120 Z2837 120) 127),Z4086⟩,⟨Z809,(R u101 Z1889 101),Z3317,Z809⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),Z2329,Z3715⟩,⟨Z463,(R u85 Z1481 85),Z2627,(R Z3951 u107 107)⟩,⟨Z648,Z1656,(R u120 Z2909 120),Z4119⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),Z3395,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z172,(R u120 Z1215 120),Z2367,Z3784⟩,⟨Z491,Z1530,Z2663,Z3992⟩,⟨Z723,Z1753,Z3052,Z4151⟩,⟨Z934,(R u101 Z2000 101),Z3509,Z934⟩⟩,⟨⟨Z261,(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2408 u63 63),Z3866⟩,⟨Z521,Z1553,(R u37 (R u21 Z2716 21) 37),Z4025⟩,⟨Z785,Z1818,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z785⟩,⟨(R Z1015 u28 28),(R u120 Z2051 120),Z3602,(R Z1015 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1041,(R u120 Z2056 120),Z3617⟩,⟨Z287,(R u91 Z1373 91),(R u127 Z2424 127),Z3878⟩,⟨(R u91 Z544 91),Z1582,Z2771,Z4043⟩,⟨Z792,Z1849,(R u127 Z3296 127),Z792⟩⟩,⟨⟨Z87,(R u85 Z1107 85),Z2267,Z3670⟩,⟨Z400,(R u91 Z1430 91),Z2486,Z3923⟩,⟨Z607,Z1620,(R u127 Z2849 127),Z4103⟩,⟨Z815,(R u101 Z1896 101),Z3323,Z815⟩⟩,⟨⟨Z147,(R u85 Z1170 85),Z2341,Z3758⟩,⟨Z473,Z1511,(R (R Z2644 u113 113) u123 123),Z3963⟩,⟨Z660,(R u101 (R u65 Z1692 65) 101),(R u122 (R u121 Z2975 121) 122),(R Z4127 u107 107)⟩,⟨Z896,(R u101 Z1940 101),Z3434,Z896⟩⟩,⟨⟨Z178,(R u120 Z1221 120),Z2373,Z3818⟩,⟨Z499,Z1538,(R u120 Z2679 120),(R Z3998 u107 107)⟩,⟨Z757,Z1765,Z3178,Z4165⟩,⟨(R u91 Z970 91),Z2026,Z3517,(R u91 Z970 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1062 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3635⟩,⟨Z293,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2437,Z3897⟩,⟨(R Z560 u107 107),(R u127 (R u91 Z1586 91) 127),(R u120 Z2792 120),(R Z4069 u107 107)⟩,⟨Z796,Z1867,(R u127 Z3300 127),Z796⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1111 85),(R Z2271 u107 107),Z3692⟩,⟨Z405,Z1437,Z2560,Z3932⟩,⟨Z615,(R (R Z1631 u28 28) u64 64),(R u120 Z2892 120),Z4107⟩,⟨Z819,(R u37 Z1906 37),Z3331,Z819⟩⟩,⟨⟨Z152,Z1190,Z2346,Z3763⟩,⟨Z477,Z1516,Z2650,(R Z3971 u107 107)⟩,⟨Z671,Z1726,(R u122 (R u121 Z2979 121) 122),Z4133⟩,⟨Z908,(R u37 Z1960 37),Z3454,Z908⟩⟩,⟨⟨Z182,(R u120 Z1226 120),Z2380,Z3858⟩,⟨Z507,Z1543,(R u120 Z2686 120),Z4004⟩,⟨Z778,Z1774,(R (R Z3183 u58 58) u61 61),Z778⟩,⟨Z985,Z2042,Z3525,Z985⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 (R Z1075 u69 69) 85),(R Z2165 u105 105),Z3654⟩,⟨Z334,(R u91 Z1421 91),(R (R Z2461 u44 44) u64 64),Z3906⟩,⟨(R (R Z590 u28 28) u44 44),(R u91 Z1591 91),Z2796,Z4077⟩,⟨Z806,(R u37 Z1875 37),(R u120 Z3308 120),Z806⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1131 21),(R u101 Z2311 101),Z3710⟩,⟨(R (R Z455 u89 89) u105 105),Z1446,(R Z2590 u113 113),Z3944⟩,⟨Z619,Z1653,(R u120 Z2906 120),Z4115⟩,⟨Z823,(R u37 Z1910 37),Z3339,Z823⟩⟩,⟨⟨Z159,(R Z1206 u56 56),Z2359,Z3780⟩,⟨Z486,Z1525,Z2657,Z3978⟩,⟨Z718,Z1749,(R u59 (R u57 Z3001 57) 59),Z4141⟩,⟨Z930,(R u101 Z1996 101),Z3496,Z930⟩⟩,⟨⟨Z186,Z1288,Z2387,Z3862⟩,⟨Z516,Z1549,Z2693,Z4022⟩,⟨Z782,Z1797,(R u127 (R (R Z3259 u123 123) u125 125) 127),Z782⟩,⟨(R Z1011 u28 28),(R u120 Z2047 120),Z3568,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1080 21),Z2262,Z3661⟩,⟨Z369,(R u91 Z1426 91),Z2473,Z3911⟩,⟨Z596,(R u127 (R u91 Z1597 91) 127),(R u120 Z2838 120),Z4089⟩,⟨Z810,(R u101 Z1891 101),Z3318,Z810⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1158 85),Z2330,Z3716⟩,⟨Z465,(R (R Z1496 u89 89) u125 125),Z2630,Z3952⟩,⟨Z651,Z1657,(R u120 Z2910 120),Z4121⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),Z3412,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z174,Z1216,Z2368,Z3810⟩,⟨Z492,Z1532,Z2667,Z3993⟩,⟨Z724,Z1755,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4152⟩,⟨Z936,Z2011,Z3510,Z936⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1313 u25 25) u58 58),(R u127 Z2411 127),Z3868⟩,⟨Z525,Z1556,(R u101 (R u85 Z2736 85) 101),Z4027⟩,⟨Z787,(R Z1839 u44 44),(R u127 (R u120 Z3292 120) 127),Z787⟩,⟨Z1036,Z2052,Z3610,Z1036⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1050 21),(R u120 Z2057 120),Z3618⟩,⟨Z288,(R u91 Z1375 91),(R u127 Z2428 127),Z3879⟩,⟨(R u91 Z546 91),(R u127 Z1583 127),(R Z2776 u56 56),Z4047⟩,⟨Z793,Z1862,(R u127 Z3297 127),Z793⟩⟩,⟨⟨Z88,(R u85 Z1108 85),Z2268,Z3689⟩,⟨Z401,Z1431,Z2487,Z3928⟩,⟨Z612,(R Z1627 u28 28),(R u127 Z2850 127),(R Z4104 u107 107)⟩,⟨Z816,(R u101 Z1901 101),Z3325,Z816⟩⟩,⟨⟨Z149,(R u85 Z1171 85),Z2342,Z3759⟩,⟨Z474,Z1512,(R Z2645 u123 123),Z3966⟩,⟨(R Z668 u69 69),(R u101 (R u65 Z1698 65) 101),(R u122 (R u121 Z2976 121) 122),(R Z4128 u107 107)⟩,⟨Z898,(R u101 Z1941 101),Z3436,Z898⟩⟩,⟨⟨Z179,Z1222,Z2375,Z3823⟩,⟨Z500,Z1540,(R u120 Z2680 120),Z4000⟩,⟨Z773,Z1770,(R (R (R Z3179 u58 58) u61 61) u64 64),Z773⟩,⟨(R u91 Z971 91),Z2029,Z3521,(R u91 Z971 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1064 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3642⟩,⟨Z300,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R Z2458 u44 44) u64 64),Z3899⟩,⟨Z565,Z1587,(R u120 Z2793 120),Z4072⟩,⟨Z797,Z1868,(R u120 Z3304 120),Z797⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1112 85),(R Z2273 u107 107),Z3694⟩,⟨(R u1 Z408 1),Z1438,(R (R Z2562 u49 49) u58 58),Z3933⟩,⟨Z616,(R (R Z1632 u28 28) u64 64),(R u120 Z2893 120),Z4111⟩,⟨Z820,(R u37 Z1907 37),Z3333,Z820⟩⟩,⟨⟨Z155,Z1193,Z2348,Z3764⟩,⟨Z478,Z1518,Z2651,Z3972⟩,⟨Z694,Z1729,(R u122 (R u121 Z2980 121) 122),Z4134⟩,⟨Z920,(R u101 Z1985 101),Z3456,Z920⟩⟩,⟨⟨Z183,(R u120 Z1227 120),Z2382,Z3859⟩,⟨Z510,Z1544,(R u120 Z2690 120),Z4008⟩,⟨Z779,Z1775,(R (R Z3184 u58 58) u64 64),Z779⟩,⟨Z989,(R u120 Z2043 120),Z3550,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1076,(R (R Z2192 u41 41) u44 44),Z3656⟩,⟨Z335,(R u91 Z1422 91),Z2465,Z3907⟩,⟨(R (R Z591 u28 28) u44 44),(R u127 (R u91 Z1592 91) 127),Z2804,(R Z4083 u107 107)⟩,⟨Z807,(R u37 Z1879 37),Z3309,Z807⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),(R u101 Z2317 101),Z3712⟩,⟨Z459,(R u21 Z1449 21),Z2594,Z3949⟩,⟨Z645,Z1654,(R u120 Z2907 120),Z4116⟩,⟨Z825,(R u37 Z1911 37),Z3341,Z825⟩⟩,⟨⟨Z160,Z1213,Z2362,Z3782⟩,⟨Z488,Z1527,Z2661,Z3984⟩,⟨Z719,Z1750,(R u59 (R u57 Z3002 57) 59),Z4145⟩,⟨Z932,(R u101 Z1997 101),Z3500,Z932⟩⟩,⟨⟨Z187,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2389,Z3863⟩,⟨Z517,Z1551,Z2697,Z4023⟩,⟨Z783,(R Z1813 u107 107),(R u127 (R (R Z3260 u123 123) u125 125) 127),Z783⟩,⟨(R Z1013 u28 28),Z2048,Z3569,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1103 85),Z2264,Z3663⟩,⟨Z371,(R u91 Z1427 91),Z2482,Z3915⟩,⟨Z602,(R u127 (R u91 Z1598 91) 127),(R u120 Z2839 120),Z4090⟩,⟨Z812,(R u101 Z1892 101),Z3319,Z812⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1166 85),Z2332,Z3718⟩,⟨Z469,Z1500,Z2639,Z3954⟩,⟨Z654,Z1658,(R u120 Z2911 120),(R Z4124 u107 107)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1936 101),Z3427,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z175,(R u120 Z1217 120),Z2369,Z3813⟩,⟨Z496,Z1533,(R u120 Z2674 120),Z3994⟩,⟨Z743,Z1758,(R u122 Z3090 122),Z4156⟩,⟨Z946,Z2016,Z3512,Z946⟩⟩,⟨⟨Z284,(R (R Z1314 u28 28) u58 58),Z2412,Z3874⟩,⟨Z530,Z1561,(R u101 (R u85 Z2742 85) 101),Z4031⟩,⟨Z789,(R Z1842 u44 44),(R u127 Z3293 127),Z789⟩,⟨Z1037,(R u120 Z2053 120),Z3613,Z1037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
