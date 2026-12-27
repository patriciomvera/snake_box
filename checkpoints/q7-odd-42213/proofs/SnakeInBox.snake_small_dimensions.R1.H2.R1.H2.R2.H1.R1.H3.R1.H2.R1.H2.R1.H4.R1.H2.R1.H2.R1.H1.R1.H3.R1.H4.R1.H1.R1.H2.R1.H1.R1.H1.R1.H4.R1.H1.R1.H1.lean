import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3490139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925307) (lf 5167947789) (lf 57731273498697)) (node (node (lf 24740957888517) (lf 86871887822876) (lf 24740957888517) (lf 24740957888517)) (lf 4094074917) (lf 1744981) (lf 2023669)) (node (node (lf 7822230220957683957892) (lf 15772057652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100905971869) (lf 9224371956933029675162) (lf 16846119099)) (node (node (lf 8191210140077751713934) (lf 15033262176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8412670172895966150788) (lf 140202699612319) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3539301) (lf 9463472261) (lf 9463472261)) (lf 12684992653) (lf 7449747535) (lf 13429720636300764741676)) (node (node (lf 96217938911367) (lf 10603487262) (lf 96217938911367) (lf 96217938911367)) (lf 516147) (lf 52232641372183) (lf 2007157)) (node (node (lf 14563860617) (lf 139650862661696) (lf 14563860617) (lf 14563860617)) (lf 140200686117051) (lf 68725718491165) (lf 1139548161054572732)) (node (node (lf 55528357437477) (lf 2031723) (lf 55528357437477) (lf 55528357437477)) (lf 127008023109831) (lf 106390194929471084095537184) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3391859) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 1712209) (lf 17114718439)) (node (node (lf 82814444134824463330082835) (lf 13422362659) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819341499) (lf 1777753) (lf 16443416757)) (node (node (lf 102815008792731) (lf 16913031292) (lf 102815008792731) (lf 102815008792731)) (lf 12953567420) (lf 139103053652125) (lf 1148555360443547838)) (node (lf 1026915284316102788) (lf 99135754527527676485877828) (lf 1876069) (lf 3408193))) (node (node (node (lf 110510650499207) (lf 3441023) (lf 110510650499207) (lf 110510650499207)) (lf 106114751766673) (lf 14027399313) (lf 15973613744)) (node (node (lf 10537312403) (lf 123156577386536) (lf 10537312403) (lf 10537312403)) (lf 68723570745373) (lf 15101272277) (lf 16712122612)) (node (node (lf 121508719730829) (lf 126458065109076) (lf 121508719730829) (lf 121508719730829)) (lf 55531042054213) (lf 69825364451359) (lf 3375365)) (node (lf 89464347790445215167578120) (lf 972891882211803272) (lf 1099008066820014244) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 14832771277) (lf 1621353597059530792)) (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (lf 103915996995749) (lf 102762974726248130400632852) (lf 2007219)) (node (node (lf 2080563207) (lf 12885450816) (lf 2080563207) (lf 2080563207)) (lf 1564735) (lf 53332555816989) (lf 70926889492573)) (node (node (lf 35736342749201) (lf 139653010145376) (lf 35736342749201) (lf 35736342749201)) (lf 56630687899719) (lf 140202699514015) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 5302181903) (lf 15906676909)) (node (node (lf 1187857) (lf 109961766567966) (lf 1187857) (lf 1187857)) (lf 319511) (lf 103367511405016791359471638) (lf 7852564565)) (node (node (lf 14496743572) (lf 14228676692) (lf 14496743572) (lf 14496743572)) (lf 140200551866527) (lf 139103053766869) (lf 2089087)) (node (node (lf 55528894275589) (lf 17046683755) (lf 55528894275589) (lf 55528894275589)) (lf 8486466157489772093634) (lf 123710025212121) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 53331750363153) (lf 17114718383)) (node (node (lf 14161207443) (lf 15301640227) (lf 14161207443) (lf 14161207443)) (lf 12819325083) (lf 53332287332425) (lf 1040503)) (node (node (lf 120407194820755) (lf 117661166649416) (lf 120407194820755) (lf 120407194820755)) (lf 1597507) (lf 9298154428528259072156) (lf 70927023841377)) (node (lf 6912598055) (lf 99135754527527676485861384) (lf 59930430971973) (lf 3227973))) (node (node (node (lf 9731907717) (lf 86871082516496) (lf 9731907717) (lf 9731907717)) (lf 11879653521) (lf 5839167571) (lf 958563)) (node (node (lf 117108525670547) (lf 16644374568) (lf 117108525670547) (lf 117108525670547)) (lf 139101174472891) (lf 136904298930377) (lf 16712106200)) (node (node (lf 990895282651873420) (lf 138552693194836) (lf 990895282651873420) (lf 990895282651873420)) (lf 55531042021381) (lf 105785658228184424664121374) (lf 3547567)) (node (lf 792726454291169416) (lf 1794253) (lf 61029942616135) (lf 3424597)))) (node (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 15906480325) (lf 1007723)) (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (lf 134702859460757) (lf 121510330671253) (lf 2023603)) (node (node (lf 14429642899) (lf 117660629778496) (lf 14429642899) (lf 14429642899)) (lf 8523358271) (lf 68725987057749) (lf 114852675792889672121417788)) (node (node (lf 53330676293661) (lf 16644866148) (lf 53330676293661) (lf 53330676293661)) (lf 56630687883271) (lf 9371954918370892693662) (lf 3326241))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 16040730831) (lf 139104127590605)) (node (node (lf 7674638247921714299016) (lf 125354929586206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11437512784544167936022) (lf 122610110881943) (lf 16712114405)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (lf 1144019321196232862) (lf 139103322218709) (lf 115457138711704186634616894)) (node (node (lf 125905692598437) (lf 139654889193596) (lf 125905692598437) (lf 125905692598437)) (lf 1646665) (lf 123709958095056) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783081) (lf 15101206735) (lf 131407143362735)) (node (node (lf 46731190509587) (lf 16912449571) (lf 46731190509587) (lf 46731190509587)) (lf 68723839311931) (lf 14564384981) (lf 17114800375)) (node (node (lf 981886983818403986) (lf 13422649416) (lf 981886983818403986) (lf 981886983818403986)) (lf 811075) (lf 53332690034719) (lf 3162371)) (node (lf 127004935774343) (lf 119311039013061) (lf 107598678076771388835266596) (lf 3424585))) (node (node (node (lf 110512261111941) (lf 109960827043856) (lf 110512261111941) (lf 110512261111941)) (lf 483379) (lf 5839151123) (lf 974899)) (node (node (lf 14295474325) (lf 12080144436) (lf 14295474325) (lf 14295474325)) (lf 106115557138605) (lf 9150593986187843240136) (lf 8389615675)) (node (node (lf 86441664369572614550765582) (lf 126458199326806) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 125908377215173) (lf 123710025162959) (lf 3211529)) (node (lf 96768365985928) (lf 1925327) (lf 108203214755541699262988326) (lf 3359063)))) (node (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (lf 15906250925) (lf 15906480269) (lf 2056427)) (node (node (lf 9961593105863934074886) (lf 15771861020) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1098981675319574676) (lf 9002984002601856041108) (lf 1859795)) (node (node (lf 118208171532435) (lf 12885778496) (lf 118208171532435) (lf 118208171532435)) (lf 4228243487) (lf 68725987057693) (lf 139104664527069)) (node (node (lf 319523) (lf 15772467302) (lf 319523) (lf 319523)) (lf 113812943986823) (lf 70925010329681) (lf 3326245))) (node (node (node (lf 4764917767) (lf 3309935) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 13893165199) (lf 69826438291535)) (node (node (lf 1204243) (lf 139648580960286) (lf 1204243) (lf 1204243)) (lf 1531963) (lf 9076798002144061571222) (lf 16980549845)) (node (node (lf 10404368998033204142098) (lf 15436636262) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 96718788228421268288176160) (lf 139103322218653) (lf 140204310388959)) (node (lf 99517413499013) (lf 57729796874311) (lf 6913040483) (lf 3391803))) (node (node (node (lf 40134926016521) (lf 3539325) (lf 40134926016521) (lf 40134926016521)) (lf 12953460911) (lf 14027432137) (lf 15973843152)) (node (node (lf 46732801187861) (lf 11274838056) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311917) (lf 14564384969) (lf 17114783959)) (node (node (lf 51129237069845) (lf 139651399532616) (lf 51129237069845) (lf 51129237069845)) (lf 1859779) (lf 69825498701903) (lf 3252619)) (node (lf 1384489) (lf 7969930299079227113608) (lf 1099008066820260004) (lf 3195211))) (node (node (node (lf 7379454313395251101828) (lf 125353990062096) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550824083) (lf 14698602707) (lf 811091)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (lf 139101174472877) (lf 14967087323) (lf 16980599003)) (node (node (lf 855771350710796430) (lf 138552827412566) (lf 855771350710796430) (lf 855771350710796430)) (lf 117111747289221) (lf 123710025097375) (lf 3522835)) (node (lf 1532077) (lf 1679437) (lf 1071983720075411622) (lf 3490135))))) (node (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (lf 128655344124076) (lf 7315628109) (lf 57731273498665)) (node (node (lf 9887797121270329483268) (lf 10469269532) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094074901) (lf 51132995510293) (lf 2056437)) (node (node (lf 1237015) (lf 16644472884) (lf 1237015) (lf 1237015)) (lf 139100905906333) (lf 1810525) (lf 9372081034554964132026)) (node (node (lf 18144022470673) (lf 15772418144) (lf 18144022470673) (lf 18144022470673)) (lf 1630279) (lf 140202699579599) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 5436465167) (lf 13429788191944845393964)) (node (node (lf 113810124955783) (lf 92369580261406) (lf 113810124955783) (lf 113810124955783)) (lf 417815) (lf 103367511432038939215151174) (lf 8389566565)) (node (node (lf 14563844233) (lf 13422362691) (lf 14563844233) (lf 14563844233)) (lf 106115691307167) (lf 123709890978005) (lf 1139548160517701820)) (node (node (lf 55528894308389) (lf 2031851) (lf 55528894308389) (lf 55528894308389)) (lf 118211393151111) (lf 106390194929471084095471648) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3424627) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 53331750412361) (lf 16040911055)) (node (node (lf 10134659219) (lf 14227767331) (lf 10134659219) (lf 10134659219)) (lf 12685107355) (lf 53332287348821) (lf 2023543)) (node (node (lf 120407194837147) (lf 17046683715) (lf 120407194837147) (lf 120407194837147)) (lf 106115624304816) (lf 9298167940976811344076) (lf 1148555359906676926)) (node (lf 1026919682631049348) (lf 99135164195684672269221896) (lf 57731139264549) (lf 3506497))) (node (node (node (lf 11342520455) (lf 3506559) (lf 11342520455) (lf 11342520455)) (lf 12953460909) (lf 15101206673) (lf 15839396016)) (node (node (lf 12147925139) (lf 125355600674856) (lf 12147925139) (lf 12147925139)) (lf 95507501207548606221221916) (lf 136903762026697) (lf 136905708437720)) (node (node (lf 846763051944411276) (lf 14227955796) (lf 846763051944411276) (lf 846763051944411276)) (lf 46734143692805) (lf 69825364418639) (lf 3416479)) (node (lf 97318121824421) (lf 12175328519692063703106) (lf 1892455) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 15906513101) (lf 893035)) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (lf 103915996995733) (lf 102762974708232082422267924) (lf 2056439)) (node (node (lf 5838725143) (lf 13087801408) (lf 5838725143) (lf 5838725143)) (lf 4362592315) (lf 51133398294557) (lf 114852675792889672658419804)) (node (node (lf 53328528793617) (lf 126459138850916) (lf 53328528793617) (lf 53328528793617)) (lf 47833655336967) (lf 9371954918371161194702) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3506535) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 7449862223) (lf 16980484301)) (node (node (lf 82209907429036952849072140) (lf 116558836432926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228276247) (lf 103367511432038939215052822) (lf 7852564533)) (node (node (lf 118757323341960) (lf 14362001475) (lf 118757323341960) (lf 118757323341960)) (lf 140200551768223) (lf 121510733455517) (lf 70927023825007)) (node (node (lf 88253503491431971867082756) (lf 17047576702) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7896134315035445444742) (lf 123709890961617) (lf 3473717))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 12396576851988690042896) (lf 16040714415)) (node (node (lf 7748434236364146507923) (lf 15435874339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845889723) (lf 123709622509781) (lf 7986798679)) (node (node (lf 120409073901723) (lf 123158724870216) (lf 120409073901723) (lf 120409073901723)) (lf 565315) (lf 1826911) (lf 70927023841345)) (node (lf 6912532487) (lf 114912455614661) (lf 107598678076773038304280644) (lf 3211591))) (node (node (node (lf 92918464454789) (lf 92368640737296) (lf 92918464454789) (lf 92918464454789)) (lf 12953460881) (lf 6107603027) (lf 958547)) (node (node (lf 117110136283283) (lf 138549740404776) (lf 117110136283283) (lf 117110136283283)) (lf 103916399665309) (lf 15101272265) (lf 2056315)) (node (node (lf 990895282651824268) (lf 139652204838996) (lf 990895282651824268) (lf 990895282651824268)) (lf 97926681115943859833552900) (lf 123710025195735) (lf 3383707)) (node (lf 96768366002340) (lf 1925325) (lf 61029808365607) (lf 3473749)))) (node (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (lf 7315234829) (lf 13758931085) (lf 1941739)) (node (node (lf 17043571204103) (lf 125354795368476) (lf 17043571204103) (lf 17043571204103)) (lf 134702322458773) (lf 9003002018649834406084) (lf 2056419)) (node (node (lf 10671546503) (lf 123158187999296) (lf 10671546503) (lf 10671546503)) (lf 69823350956063) (lf 53332555767837) (lf 114852565098911132447113276)) (node (node (lf 53330676293649) (lf 138553766936676) (lf 53330676293649) (lf 53330676293649)) (lf 98531217821735768159698950) (lf 9371950412022486253726) (lf 3195173))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 14027448463) (lf 139104127590573)) (node (node (lf 936845489248256140) (lf 126454441230366) (lf 936845489248256140) (lf 936845489248256140)) (lf 532533) (lf 122609976533143) (lf 16712114389)) (node (node (lf 17044376608787) (lf 15301640259) (lf 17044376608787) (lf 17044376608787)) (lf 1581121) (lf 123709890928797) (lf 115457138711704186097745982)) (node (lf 99517145063557) (lf 44535120453701) (lf 123709958062288) (lf 3473719))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 123709085573265) (lf 140203773255855)) (node (node (lf 46732801122323) (lf 17046683683) (lf 46732801122323) (lf 46732801122323)) (lf 68723570860085) (lf 123709622509769) (lf 16712130791)) (node (node (lf 981886983952621714) (lf 15772221512) (lf 981886983952621714) (lf 981886983952621714)) (lf 1614019) (lf 53332690001999) (lf 3187075)) (node (lf 127005338427527) (lf 114912455598217) (lf 107598678076773038304034852) (lf 3457353))) (node (node (node (lf 11342585993) (lf 116557896908816) (lf 11342585993) (lf 11342585993)) (lf 417811) (lf 14430150867) (lf 1007715)) (node (node (lf 12147925125) (lf 109963242962996) (lf 12147925125) (lf 12147925125)) (lf 106115557138589) (lf 8255168603) (lf 8523833435)) (node (node (lf 105014032031895) (lf 14362173526) (lf 105014032031895) (lf 105014032031895)) (lf 117111478853765) (lf 140202833862871) (lf 3178765)) (node (lf 385069) (lf 1794243) (lf 131407143297191) (lf 3408215)))) (node (node (node (node (lf 2483200005) (lf 3424613) (lf 2483200005) (lf 2483200005)) (lf 12684992677) (lf 1695823) (lf 1941613)) (node (node (lf 87420906365063) (lf 16644276252) (lf 87420906365063) (lf 87420906365063)) (lf 1098977826827436180) (lf 9003002017000365523092) (lf 1859763)) (node (node (lf 963857191810515078) (lf 15772155968) (lf 963857191810515078) (lf 963857191810515078)) (lf 8523341871) (lf 68725718556749) (lf 139104127525053)) (node (node (lf 417827) (lf 16644882534) (lf 417827) (lf 417827)) (lf 127008023060679) (lf 53332555800609) (lf 3424553))) (node (node (node (lf 79187223900077411688054791) (lf 3342703) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 16040468655) (lf 16040845519) (lf 69826438291503)) (node (node (lf 1543675923) (lf 11274616867) (lf 1543675923) (lf 1543675923)) (lf 4228358203) (lf 9076770979996205891734) (lf 16980549813)) (node (node (lf 10404369013426366930962) (lf 2031683) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115691421873) (lf 139103053717709) (lf 140203773386943)) (node (lf 125906229502117) (lf 57729796874309) (lf 106993846205060452603936802) (lf 3178813))) (node (node (node (lf 9740061023700435124228) (lf 3359103) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702673) (lf 15101206733) (lf 15973843120)) (node (node (lf 46732801122309) (lf 109962437656616) (lf 46732801122309) (lf 46732801122309)) (lf 68723839311901) (lf 16711885015) (lf 16577781975)) (node (node (lf 33537319477269) (lf 117661971955796) (lf 33537319477269) (lf 33537319477269)) (lf 1613893) (lf 53332689936415) (lf 3293443)) (node (lf 22542605918217) (lf 936859236700815496) (lf 1062975421309026468) (lf 3244363))) (node (node (node (lf 15944059559941) (lf 16644177936) (lf 15944059559941) (lf 15944059559941)) (lf 1482805) (lf 14430134419) (lf 811059)) (node (node (lf 117108525670533) (lf 125356405981236) (lf 117108525670533) (lf 117108525670533)) (lf 139101174472861) (lf 16846135515) (lf 16980598971)) (node (node (lf 999886538786652302) (lf 139652339056726) (lf 999886538786652302) (lf 999886538786652302)) (lf 125908377182341) (lf 140202833862815) (lf 3178773)) (node (lf 1925293) (lf 5436448837) (lf 1108012517094375590) (lf 3539287))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 7315496973) (lf 57731273269289)) (node (node (lf 86321394720901) (lf 92369446043676) (lf 86321394720901) (lf 86321394720901)) (lf 33538661720085) (lf 102762974726248130400632900) (lf 2007267)) (node (node (lf 2080563219) (lf 138550545711156) (lf 2080563219) (lf 2080563219)) (lf 9298023808194401632412) (lf 53332555817045) (lf 2072701)) (node (node (lf 35736342749213) (lf 16644833376) (lf 35736342749213) (lf 35736342749213)) (lf 47834058006599) (lf 122609976598687) (lf 3440925))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 6375989319) (lf 16980484325)) (node (node (lf 927837190414786694) (lf 105563719991326) (lf 927837190414786694) (lf 927837190414786694)) (lf 516135) (lf 103366625961301253300994070) (lf 8389566549)) (node (node (lf 10067542152) (lf 13423370312) (lf 10067542152) (lf 10067542152)) (lf 140200686117039) (lf 139103322218715) (lf 9335178535360133824700)) (node (node (lf 55528088969221) (lf 16912449643) (lf 55528088969221) (lf 55528088969221)) (lf 127007486173319) (lf 106390194929471083827036192) (lf 3309873))) (node (node (node (lf 10134610055) (lf 3506547) (lf 10134610055) (lf 10134610055)) (lf 16040452239) (lf 53331750395977) (lf 16040911023)) (node (node (lf 10403094675) (lf 14362001443) (lf 10403094675) (lf 10403094675)) (lf 16845873339) (lf 48934106603593) (lf 8523800679)) (node (node (lf 102814874558611) (lf 17047249022) (lf 102814874558611) (lf 102814874558611)) (lf 12953567408) (lf 8265136760400524181660) (lf 1148553160883421374)) (node (lf 1368103) (lf 99135754527523827993837576) (lf 59930162520133) (lf 3522881))) (node (node (node (lf 13490004103) (lf 3539327) (lf 13490004103) (lf 13490004103)) (lf 106114751733905) (lf 8265082710607389065360) (lf 974965)) (node (node (lf 14295408787) (lf 126455112319016) (lf 14295408787) (lf 14295408787)) (lf 106115557187765) (lf 14564368585) (lf 136905708437720)) (node (node (lf 990878240020267148) (lf 15772319828) (lf 990878240020267148) (lf 990878240020267148)) (lf 55530236715013) (lf 69825364418591) (lf 3449251)) (node (lf 92919941079177) (lf 1695949) (lf 61029942616163) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 14027432077) (lf 909419)) (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 103915996881045) (lf 102762974726246480931749908) (lf 2023651)) (node (node (lf 5838659591) (lf 109964048269376) (lf 5838659591) (lf 5838659591)) (lf 4362592303) (lf 68725718605853) (lf 114852675792889672658419772)) (node (node (lf 53330676293663) (lf 15301697636) (lf 53330676293663) (lf 53330676293663)) (lf 56629748359175) (lf 8265145767599913156766) (lf 3440927))) (node (node (node (lf 11074183301) (lf 3539303) (lf 11074183301) (lf 11074183301)) (lf 3288719375) (lf 14027448519) (lf 16980484269)) (node (node (lf 82209907429036952849072136) (lf 117658348077086) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3422871575) (lf 103367511432038389123694614) (lf 7852433461)) (node (node (lf 14496743560) (lf 14362894422) (lf 14496743560) (lf 14496743560)) (lf 864796144299262110) (lf 139103053766813) (lf 115457138711704186634747998)) (node (node (lf 99517413531813) (lf 16913465468) (lf 99517413531813) (lf 99517413531813)) (lf 8486430125394151096454) (lf 1013431976714764496) (lf 3506485))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (lf 35737416605713) (lf 123709085573321) (lf 140203773452495)) (node (node (lf 1220629) (lf 1925155) (lf 1220629) (lf 1220629)) (lf 9224227824150620029082) (lf 119311441764553) (lf 974951)) (node (node (lf 837756402579759250) (lf 125357748158536) (lf 837756402579759250) (lf 837756402579759250)) (lf 581699) (lf 53332690034775) (lf 70927023611969)) (node (lf 96218610196615) (lf 119310502125765) (lf 107598678076773038304280612) (lf 3375433))) (node (node (node (lf 11342520453) (lf 98965710602256) (lf 11342520453) (lf 11342520453)) (lf 434227) (lf 5704933395) (lf 1007735)) (node (node (lf 10537312389) (lf 139649252048936) (lf 10537312389) (lf 10537312389)) (lf 139100906021045) (lf 16711950553) (lf 8523849851)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (lf 117111747322053) (lf 140202833862875) (lf 3457287)) (node (lf 92919873962120) (lf 1695939) (lf 108203214782563847118798918) (lf 3490133)))) (node (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (lf 11879686309) (lf 15906611405) (lf 1958123)) (node (node (lf 25840603766799) (lf 126454307012636) (lf 25840603766799) (lf 25840603766799)) (lf 846776247694688404) (lf 8117540287063797563540) (lf 2056403)) (node (node (lf 14429708439) (lf 125357211287616) (lf 14429708439) (lf 14429708439)) (lf 8523341883) (lf 68725987057741) (lf 114852675792886373586534460)) (node (node (lf 10625612834976808796176) (lf 139653278580836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 118211393167559) (lf 1843297) (lf 3227941))) (node (node (node (lf 4764803079) (lf 3244399) (lf 4764803079) (lf 4764803079)) (lf 7449468943) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 936845489248256136) (lf 16644292638) (lf 936845489248256136) (lf 936845489248256136)) (lf 434217) (lf 9076798002144061571270) (lf 16712114357)) (node (node (lf 32437673631771) (lf 15302418532) (lf 32437673631771) (lf 32437673631771)) (lf 35738356260897) (lf 139103322218701) (lf 115457138711701987074490430)) (node (lf 125906229469349) (lf 48933166964805) (lf 123709823844560) (lf 3506487))) (node (node (node (lf 40133315338247) (lf 3441021) (lf 40133315338247) (lf 40133315338247)) (lf 11879702697) (lf 14027448465) (lf 16040960177)) (node (node (lf 29139004465157) (lf 98967321215016) (lf 29139004465157) (lf 29139004465157)) (lf 68723570860061) (lf 136904298930391) (lf 16712130775)) (node (node (lf 1286173) (lf 16644636744) (lf 1286173) (lf 1286173)) (lf 1630403) (lf 69825498701911) (lf 3195139)) (node (lf 95668787273862) (lf 119310502109321) (lf 130307497435301) (lf 3490121))) (node (node (node (lf 13490069641) (lf 117657408552976) (lf 13490069641) (lf 13490069641)) (lf 12550840499) (lf 14698586323) (lf 1007699)) (node (node (lf 14295408773) (lf 116560312827956) (lf 14295408773) (lf 14295408773)) (lf 139101174472885) (lf 8255135771) (lf 8523833403)) (node (node (lf 122606218043535) (lf 15772336214) (lf 122606218043535) (lf 122606218043535)) (lf 125907571875973) (lf 123710025162911) (lf 3326223)) (node (lf 10994736881380318609442) (lf 1925339) (lf 1108016365720846534) (lf 3424599)))) (node (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (lf 11611185293) (lf 5436465223) (lf 68726792429645)) (node (node (lf 96217938927759) (lf 138548935098396) (lf 96217938927759) (lf 96217938927759)) (lf 9002857884217955877012) (lf 9003002018649834291348) (lf 1728691)) (node (node (lf 10134659209) (lf 16644571200) (lf 10134659209) (lf 10134659209)) (lf 8523341855) (lf 51132995575837) (lf 1139548161054703836)) (node (node (lf 811043) (lf 138553901154406) (lf 811043) (lf 811043)) (lf 118210990497927) (lf 106390194929471084095537232) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (lf 12819226791) (lf 14966972559) (lf 13503516619794991923246)) (node (node (lf 1812111379) (lf 12080021539) (lf 1812111379) (lf 1812111379)) (lf 8254873627) (lf 9076798002144061472918) (lf 16443547861)) (node (node (lf 10404369013426501148690) (lf 2031811) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115624304816) (lf 121510330736797) (lf 1148555360443678942)) (node (lf 125906229436549) (lf 48933166948361) (lf 15504023779) (lf 3350935))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 106114751766697) (lf 14027432081) (lf 130857723101360)) (node (node (lf 10182836931262867980292) (lf 116559507521576) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 68723570810925) (lf 123709622493385) (lf 1144050661371723990)) (node (node (lf 85837127663781805736280084) (lf 123159530176596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 46734412161093) (lf 69825498701855) (lf 3326211)) (node (lf 3288670217) (lf 972888033719779464) (lf 1099004218327990436) (lf 3260747))) (node (node (node (lf 24740957921293) (lf 138548129792016) (lf 24740957921293) (lf 24740957921293)) (lf 33538661834773) (lf 14698569875) (lf 679987)) (node (node (lf 117110136348821) (lf 126455917625396) (lf 117110136348821) (lf 117110136348821)) (lf 103915996946589) (lf 14832853147) (lf 17114816731)) (node (node (lf 999903581552459926) (lf 125359358771296) (lf 999903581552459926) (lf 999903581552459926)) (lf 7822338331541218279556) (lf 140202699612375) (lf 3227925)) (node (lf 1532079) (lf 6241787981) (lf 1108016365720617126) (lf 3391835))))) (node (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 14027432133) (lf 57731139051561)) (node (node (lf 112709673787525) (lf 98966515908636) (lf 112709673787525) (lf 112709673787525)) (lf 93091568025196665124454420) (lf 102762089264516544363790356) (lf 2007251)) (node (node (lf 5838659603) (lf 139650057355316) (lf 5838659603) (lf 5838659603)) (lf 9298010295745849426076) (lf 68725987057755) (lf 68727732019293)) (node (node (lf 53328528793629) (lf 138553498501216) (lf 53328528793629) (lf 53328528793629)) (lf 56630151028807) (lf 140202699579551) (lf 3490077))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 7449731143) (lf 15906676941)) (node (node (lf 927837191354310790) (lf 13087522846) (lf 927837191354310790) (lf 927837191354310790)) (lf 516119) (lf 103367511432038939215151126) (lf 8389566517)) (node (node (lf 118757323341960) (lf 14227767363) (lf 118757323341960) (lf 118757323341960)) (lf 140200686117023) (lf 123709890977949) (lf 1139544861982818492)) (node (node (lf 55528894341157) (lf 16913358972) (lf 55528894341157) (lf 55528894341157)) (lf 127008023044231) (lf 106390194929469984315408416) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 53331750395921) (lf 17114718415)) (node (node (lf 10403111059) (lf 15033172003) (lf 10403111059) (lf 10403111059)) (lf 12819325107) (lf 53332287348809) (lf 8523800663)) (node (node (lf 102815008776339) (lf 116561655005256) (lf 102815008776339) (lf 102815008776339)) (lf 12953551024) (lf 9298167940976811278492) (lf 9408965512754617893054)) (node (lf 6912548903) (lf 99135754527527676485877768) (lf 59930162520101) (lf 3547567))) (node (node (node (lf 110512261111943) (lf 85771570872336) (lf 110512261111943) (lf 110512261111943)) (lf 12953460905) (lf 1728595) (lf 1007733)) (node (node (lf 99516339626131) (lf 15771959336) (lf 99516339626131) (lf 99516339626131)) (lf 106115557187741) (lf 16711885013) (lf 16712122584)) (node (node (lf 990895282651873428) (lf 16644735060) (lf 990895282651873428) (lf 990895282651873428)) (lf 55531042086981) (lf 69825364353055) (lf 3514795)) (node (lf 97318121808009) (lf 1679555) (lf 57731273482279) (lf 3391829)))) (node (node (node (node (lf 106662426886276) (lf 3514795) (lf 106662426886276) (lf 106662426886276)) (lf 7315234853) (lf 14832738501) (lf 876643)) (node (node (lf 918828892453707908) (lf 117658213859356) (lf 918828892453707908) (lf 918828892453707908)) (lf 134702859460773) (lf 102762974726248130400518164) (lf 2023635)) (node (node (lf 10671546515) (lf 116561118134336) (lf 10671546515) (lf 10671546515)) (lf 4362592287) (lf 53332555767885) (lf 114852675792889672658288700)) (node (node (lf 53328528777233) (lf 15772450916) (lf 53328528777233) (lf 53328528777233)) (lf 56630687948871) (lf 9371954918371161194654) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 14966989007) (lf 15906480301)) (node (node (lf 792713258540826760) (lf 123155906297886) (lf 792713258540826760) (lf 792713258540826760)) (lf 4228177943) (lf 122610110881991) (lf 16980582645)) (node (node (lf 14496727176) (lf 15033172035) (lf 14496727176) (lf 14496727176)) (lf 1144019871287689390) (lf 123709890928845) (lf 115457138711704186634747966)) (node (node (lf 95119098552453) (lf 17047683198) (lf 95119098552453) (lf 95119098552453)) (lf 8486466157489704943750) (lf 123709958095064) (lf 3522869))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (lf 11215841098488869093392) (lf 14027448521) (lf 140203773452463)) (node (node (lf 29139004465171) (lf 2031651) (lf 29139004465171) (lf 29139004465171)) (lf 1548349) (lf 136903762043093) (lf 974935)) (node (node (lf 981886983952629915) (lf 126457259802696) (lf 981886983952629915) (lf 981886983952629915)) (lf 680003) (lf 69825498701915) (lf 70926889394241)) (node (lf 127005338443943) (lf 110514274869385) (lf 107598678058756990325784612) (lf 3408201))) (node (node (node (lf 13490004101) (lf 9664225296) (lf 13490004101) (lf 13490004101)) (lf 3557187603) (lf 6107619411) (lf 974931)) (node (node (lf 12147990677) (lf 105565196386356) (lf 12147990677) (lf 12147990677)) (lf 139100906021021) (lf 16711885001) (lf 8389615707)) (node (node (lf 86441664369572614550798358) (lf 125358687682646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 125907840344261) (lf 123710025195679) (lf 3522823)) (node (lf 96768366002312) (lf 1794255) (lf 108203214782563847118798886) (lf 3539285)))) (node (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (lf 12685025453) (lf 14832738445) (lf 1925347)) (node (node (lf 43432789811215) (lf 10469859356) (lf 43432789811215) (lf 43432789811215)) (lf 1098981675319574692) (lf 9003002018649834406036) (lf 2056371)) (node (node (lf 14429642887) (lf 126456722931776) (lf 14429642887) (lf 14429642887)) (lf 69823216705567) (lf 53332555702301) (lf 139105067180253)) (node (node (lf 303139) (lf 15435915366) (lf 303139) (lf 303139)) (lf 127007486189767) (lf 53332690051153) (lf 3309861))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 16040714439) (lf 1957999)) (node (node (lf 936845489248239752) (lf 138549069316126) (lf 936845489248239752) (lf 936845489248239752)) (lf 532521) (lf 8191327264458147414166) (lf 16980549861)) (node (node (lf 50029859676187) (lf 15435874371) (lf 50029859676187) (lf 50029859676187)) (lf 4362575905) (lf 123709890863261) (lf 115457101795695841518534718)) (node (lf 125905424130181) (lf 57729259987013) (lf 1859683) (lf 3522871))) (node (node (node (lf 40133315338245) (lf 3506557) (lf 40133315338245) (lf 40133315338245)) (lf 106114751783057) (lf 123709085556937) (lf 16040730801)) (node (node (lf 46731190509573) (lf 105564391079976) (lf 46731190509573) (lf 46731190509573)) (lf 68723839311925) (lf 15101272279) (lf 17114783975)) (node (node (lf 33537051025429) (lf 138551887888456) (lf 33537051025429) (lf 33537051025429)) (lf 1728707) (lf 53332690001951) (lf 3227907)) (node (lf 126455515504774) (lf 972891882211819716) (lf 1099008066820260036) (lf 3162443))) (node (node (node (lf 13490266249) (lf 123154966773776) (lf 13490266249) (lf 13490266249)) (lf 12148170899) (lf 14295916691) (lf 1007667)) (node (node (lf 14295670933) (lf 117659824472116) (lf 14295670933) (lf 14295670933)) (lf 106115557073053) (lf 104576584825608357357961242) (lf 17114833147)) (node (node (lf 122608365592727) (lf 16644751446) (lf 122608365592727) (lf 122608365592727)) (lf 125908377247941) (lf 140202833862863) (lf 3522833)) (node (lf 1433773) (lf 1053962173398220994) (lf 1108016365720846502) (lf 3473751)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506533) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15906218149) (lf 6376005711) (lf 68726792429613)) (node (node (lf 113810124972175) (lf 139648446742556) (lf 113810124972175) (lf 113810124972175)) (lf 1098981675319459988) (lf 1761367) (lf 9224480056518695862450)) (node (node (lf 14563860629) (lf 138551351017536) (lf 14563860629) (lf 14563860629)) (lf 106115691405471) (lf 68725718556701) (lf 1139548161054703804)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 127007083520135) (lf 106389051217826615441096736) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3359091) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 16040714383) (lf 13503584176538449985582)) (node (node (lf 1812127763) (lf 12885426211) (lf 1812127763) (lf 1812127763)) (lf 94905178124558541550665754) (lf 9076798001593970114710) (lf 16443547829)) (node (node (lf 87421711769747) (lf 16912449603) (lf 87421711769747) (lf 87421711769747)) (lf 106115624304816) (lf 139103053717661) (lf 1148555360443678910)) (node (lf 810742502202318980) (lf 57729796874249) (lf 1053968771944571074) (lf 3375425))) (node (node (node (lf 9731907719) (lf 3408255) (lf 9731907719) (lf 9731907719)) (lf 11879686313) (lf 15101206729) (lf 130857723101360)) (node (node (lf 10182981046450943836164) (lf 117659019165736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 68723570810909) (lf 136904298930389) (lf 136905708437720)) (node (node (lf 85837127663781805736230924) (lf 125358553464916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 55530505183301) (lf 69825364451415) (lf 3350935)) (node (lf 7046832169) (lf 972891882211819656) (lf 9003074083391570215076) (lf 3293515))) (node (node (node (lf 42333143965709) (lf 139647641436176) (lf 42333143965709) (lf 42333143965709)) (lf 29140480991253) (lf 8043744303020015894674) (lf 111830139851395718072385586)) (node (node (lf 117110136283269) (lf 12080472116) (lf 117110136283269) (lf 117110136283269)) (lf 139100905971885) (lf 14967070875) (lf 17114816699)) (node (node (lf 999903581552427150) (lf 126458870415456) (lf 999903581552427150) (lf 999903581552427150)) (lf 8412634141899923931268) (lf 122610245099679) (lf 3326229)) (node (lf 1925295) (lf 7315529805) (lf 9076870067985174806694) (lf 3440987))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26ce1c484c70945 0x26d61c785530945 0x26de083810d0001 0x26e602f8069001d) (w 0xa5614a8689053d 0x1cc207cc0f90366 0x1b2418e89bb8dda 0x26fe23484a6937b)) (q (w 0x270638586750909 0xc8619083250405 0x270e33786750e61 0x2716032806f001d) (w 0x12924e3c8531031 0x232252c4ab0cde 0x1a0c39144ab8826 0xbcc14c47238e4e))) (q (q (w 0x1b642c184b48e4f 0x272e42e87f09393 0xf1425289cd8f9a 0x1ec24e7c3890c0a) (w 0x1d244de47b190ba 0x214c42849d18aba 0x1c2c4eac80913a7 0x1a142f049d78b42)) (q (w 0x1a6c2fb45db8bb6 0x1a5439e45e18d22 0xbc1bf49d98d1e 0x1c7424984970c4a) (w 0x276e23a86b90df2 0x129a062c0c50299 0x12524eec6710cfa 0x125a24ac49d0d0e)))) (q (q (q (w 0x127635c871d0d2a 0x277e35c86f70e39 0x278623484c50911 0x278e08a86d90971) (w 0x279607180f3001d 0x213c4f3c85d10b5 0x1594387873113d3 0x3a4f5c6ed0d8e)) (q (w 0x12a24f6c10f0226 0x11a436784c50216 0x12dc34784bc93df 0x12f62b88395096f) (w 0x12624f8c6810531 0x27d607f89f386e6 0x27de482862511f5 0x27e635a86bb1359))) (q (q (w 0x80a4fdc68b0e39 0x17b24fec31f0646 0x13bc4a349ff8b72 0x13944b34a0189ce) (w 0x252a501ca0112aa 0x2552502c4ef09da 0x281e502898509d6 0x125a504c6f70e41)) (q (w 0x21743f24a0b81ee 0x21243c24a0d8fe2 0x214c3e04a0f8f52 0xc8432482469423) (w 0x1a043734a138406 0x21343ec4a158dd2 0x286635d8a08942f 0x216c50dc85d100d))))) (q (q (q (q (w 0x122a50ec5a510b7 0x28862518a1f941a 0x20fe3b5883f0cfd 0x80a36fc6b30dbd) (w 0x20f43fb4a238656 0x20dc3ee4a259052 0x173a3c0c3e30f02 0x214c3f347dd8cf2)) (q (w 0x167a513c809106f 0x286c3f84a29900e 0xa1a515c59f1437 0x128a507c15f141e) (w 0x203c4064a2d9436 0xce42d287c3101b 0x13d415e813c8f87 0xaf61cd84ba827b))) (q (q (w 0x1fa227ac6af0dc5 0x12343c287e99092 0x19d43964a2f82be 0x28ce1b684929463) (w 0x282a51ac6f70e3d 0xc443984a0b8d82 0x221c07b888c946f 0x28e612e8202910f)) (q (w 0x28ee47984ef1205 0xd1a51ec36d0929 0x117c2da4a3f84ce 0x1b4436a897a9483) (w 0x237407b88d49487 0x251c07b88f2948b 0x1ad43578904948f 0x240c07b89669493)))) (q (q (q (w 0x293631287229497 0x259a3c3c7670f0d 0x1f7a527c6af0d72 0x7d41f187a1100a) (w 0x1854324820294a3 0x295636a86e294a7 0x240a52bc9551292 0xa6252cc6bb0d5e)) (q (w 0x29760758a5b84ee 0x3a52fc267067d 0x6b414a4a61873a 0x1aec17a872094c7) (w 0x121c335848e94cb 0x299e1938344890f 0x1e8e0fa875f0f45 0x125a534c6870975))) (q (q (w 0x13c0f64a6b88e6 0xc0435d872094db 0x29c636389ae94df 0x278a539c6fb0405) (w 0x216c4de49e38b0e 0x3c447a45a38b46 0xf7a443c88701de 0x80a53ac3dd080e)) (q (w 0x24f40074a77842a 0x29ee315872294f3 0x29f626c84ef12ed 0x29f44aa84db1291) (w 0x2a0641e87ea94ff 0x173c2458a83903a 0x2a1e51385a6950b 0x1232544c3010531)))))) (q (q (q (q (q (w 0x123a545c2870cfa 0x203c3f6448f950e 0x29861aa8a60950f 0x6d4546c26703e1) (w 0xc7c10c8202951f 0x15d425b4a918646 0x208e42e88229527 0x1bcc3984a95902e)) (q (w 0x2a66312865a952f 0x1b8a3d0c7a103e9 0x104432c4a9b8da2 0x13e420783f6953b) (w 0x2a7e2d985b5086a 0x7c2550c6890e39 0xd12551c25d035a 0x97c3314aa584ce))) (q (q (w 0x270c2534aa78c5a 0x45c088800e9553 0x2ab6077812e9557 0x45c08888a7001d) (w 0x27b445648a7822a 0x57a557c8a7125a 0x87c32d4ab18a32 0x2ad613381ee9567)) (q (w 0x215255bc2fb068d 0x14643874ab99092 0x284650888509577 0x4ba55ec4c11429) (w 0x1c0434f4abf81da 0xdb422c83e08e03 0xf8c50b88329583 0x21243fa4a178c7a)))) (q (q (q (w 0x1f42562c8611587 0x2b1e40587d19092 0x1d5a564c6f70e79 0x87c0f84acb908e) (w 0x2b3e17f8202959b 0x2b3a3cdc8490f35 0x2b2c3ed4acf85da 0x1c3a565c3e30002)) (q (w 0x1c3a568c76310a2 0x2b562d38ad393aa 0x1b1c56bc5550945 0x1f9c42987ce95b3) (w 0x2b7631885d895b7 0xc0e17783030405 0x169456fc85b0e61 0xcba570c3130aba))) (q (q (w 0xcbe0bf817b0592 0x32a3aec75f0eb9 0x212c3eb475f84ee 0x172a3b9c3e30ee6) (w 0x1f9c40c84850cf2 0x13c0ea48198ec6 0x218c406859c83ab 0x2b964e8855d15c7)) (q (w 0x1ed4573c80f0ff1 0x296e0738a5a95d3 0x168438783351375 0x1d94403884f10c2) (w 0x128c3f887f50ed6 0x1a9437684690d8e 0x1be434f43358a22 0x144c06c84888ed7))))) (q (q (q (q (w 0x1b4c3704aeb8d5a 0x2bbe35a86e095db 0x1c3a578c61b0cb5 0x27542d34af38dda) (w 0x68c30385ce93ab 0x1cf42578a1495eb 0x1b82257c6e10d06 0x28b42d04af78d5e)) (q (w 0x11a436784a2945b 0x10b431783f695f3 0x18be1aa86610cb6 0x196257dcad30b41) (w 0x168257ec6610432 0x2bf431a4aff9436 0x1bfc1014b018cb2 0x2c1621686609607))) (q (q (w 0x27f23eac80f0fa9 0x2c1e1a3834505ee 0x80c4fe82e70681 0xd842424b0984ba) (w 0x2c3622085a69617 0x121c587c7e910a9 0x186c1ad870b1623 0x2c4e35285d90bba)) (q (w 0x2c5638786750911 0x1d943b388550fda 0x23b2c7a90f5a 0x1d923acc7590eae) (w 0x1ac42eb47658d4a 0x12245068ad68ecf 0xcfa3d4c4690d8e 0x196256bc23d046e)))) (q (q (q (w 0x110432c446588ca 0x2c6635886e0962f 0x196c330840b0c69 0x23cc1b088fa9637) (w 0x21b6224886c963b 0x3a3dbc7690f6d 0x73c1014b1f84ee 0x5a60a081689643)) (q (w 0x169a3b4c7690f5d 0x1e7c0fa47af958e 0x2b1e58784888f3f 0x80a591c7db07c5) (w 0x67c14a4b2585ca 0xbac1014b278b9e 0x19d43874b2985fa 0x1f9c42884851657))) (q (q (w 0x19e459347638ec6 0x16040a1850090a3 0x144c2474b278dfa 0x2cbe31285d8965b) (w 0xa62598c9c70f9d 0x20f43e94b338436 0x2cde56d848a966b 0x259cc6330bb1)) (q (w 0x12223a8c7530ea2 0x1e9a3a9c89d0a26 0x155419a4b3b9396 0x2c0e30c8b02866b) (w 0x2cf637e85810e8d 0x2cfe2aa8aff15b1 0x2b625a0c6f70e7d 0xdec2ee4b4388d2))))))) (q (q (q (q (q (q (w 0x2d1e09f8166968b 0x16925a4c6770e1d 0x155c5a5c4a51436 0x237c2aa88ec969b) (w 0x2d4609f80ca969f 0x2bb25a9c3290e8d 0x144c3d44a499492 0x1b7a5aac0d90d5a)) (q (w 0x1cc05a46df89ce 0x2d6629f849696af 0x23aa0a1c14302cd 0x2c2445b4b5b856a) (w 0xac4184831d068a 0x1f6c4238757136e 0x143c06d891f07c6 0x122c159889d0a0a))) (q (q (w 0x1f943da8aeb090a 0x1fc43fc885d101e 0x10d439e89b11686 0x255c1d583610836) (w 0x2d6c0e786e709de 0xd541c186d3038a 0x1a0c55e85f3009e 0x269449f88d10d42)) (q (w 0x9b43588993134e 0x25e423486cf1492 0x2bb435786b312d2 0x1ed62778a148eaf) (w 0x1d5c3edc4db1429 0x26de02983c68eaf 0x1672524c6d30dbd 0x14c0924b09888a)))) (q (q (q (w 0x1bfc5a94b5b8206 0x2d7603b812e96a7 0x12a25afc7f30951 0x2ba636782b115d2) (w 0x2c925b0c6b50dc9 0x86c1824b2585e2 0x2d9608588aa96c7 0x2bea5abc26916ad)) (q (w 0x10b45804b67831e 0x13bc1d583f107ca 0x1b8437386b109b6 0x17cc02783550da6) (w 0x28523abc7570e0a 0x2dae4c48b6989da 0x13bc39e84350755 0x1b8437384af0d06))) (q (q (w 0x1d5c0278b6b06aa 0x2d82257c6d30be6 0x2c3c24246e789da 0x12625b6c3610e2a) (w 0x217440b4b6f88e6 0x1594189873096e3 0x2dd6587870e96e7 0x2dde18e810b15d1)) (q (w 0x2de6330840b0cb5 0xd1a5bdc2150381 0xa6401681c1042a 0x13a62748a1496fb) (w 0x2dfe2f686730e6d 0xd141a082571649 0x2e0e28f89e09703 0xd041a382610641))))) (q (q (q (q (w 0x295626a8a54970b 0x1c7c34b8215052d 0x6ec4fe4b878432 0x2e2614b834116fa) (w 0xc8c5c5c2590689 0x27405a4323964a 0x2e3e28f8488971b 0x2e4609a813714a1)) (q (w 0x134c5c9c45f07b1 0x1b4c2de85fa972b 0x2e6635a8aec972f 0x295256dcadb0791) (w 0x2ae440d4b9b8d6a 0x11e42b584b49573 0x2e7e2b289ae973b 0x2e864df8a0d0911))) (q (q (w 0x2e8e17a89a71649 0x2e9617382f70405 0x80a5d3c57b0e81 0x98c1a34ba984c6) (w 0x2eb6354848a9757 0x147c563cac70e1d 0x2ec651284a8975f 0x7e413a81c1052d)) (q (w 0xd1c13183209767 0x2df414b4bb58682 0x2ede429882496fb 0x2942598cb310789) (w 0x17c25dcc6390c76 0x117c1f04bbb8cf2 0x27364e683c4977b 0x12a25dfc0410259)))) (q (q (q (w 0x13144f08bc1941a 0x2f0e23486cb0712 0x3cc09780250535 0x2f1e2b289bc978b) (w 0x1fdc158867d0959 0x20ac2f847b38f66 0x1fe63fc867b101e 0x36416f851f1515)) (q (w 0xd0412c8b249517 0x1fe45744bc9868a 0x2eaa3fcc6cb0952 0xbc45c44ae985e2) (w 0x15943d94b8993fa 0x16d23d9c31d0216 0x13da5e5c53508ae 0x2c3c3894bcd826e))) (q (q (w 0x206a5e8c48d179f 0x2ae42e6481b9092 0x1a8c30f81a10e26 0x2f5654185ca97a7) (w 0x1c7a5bec2f516f9 0x98c4fe4bd78c36 0x20a25ecc341068e 0x2edc3f34829907a)) (q (w 0x2c74262848a976f 0x17c25edc3b108d2 0xb845e94bdd838e 0x11442b885b297a7) (w 0x15ac29385ae97bf 0x2cee59d82868a4f 0x2e425f0c2b5120d 0x2ae43894be3812a)))))) (q (q (q (q (q (w 0x1eac5454be58ba6 0x20f440e4a8b8fd6 0x4b4011812897cf 0x1b4c35886e497d3) (w 0xa641608b6297d7 0x3bc14a4b638536 0x4a407189b897db 0x8dc1a249b9825a)) (q (w 0xbc459289fd17df 0xd1c13089fc97e3 0x2741234bf38682 0x2c945f889fd04ae) (w 0xa62123cbf305e2 0x3345fac7210d2e 0x2fde242848b0a06 0x67c34b8bd70ba5))) (q (q (w 0xa1a2e9c29f0532 0x2bd4407867b0f5a 0x20f4242881d0fda 0xd84545851f01b2) (w 0x50416641a38346 0x207656289be8fdb 0x2a2e01180250529 0x2c9413a8bab0405)) (q (w 0x189438f4bab9346 0x2fe61658bb317af 0x135c4b3846912ed 0x2dc43f84bfb89c2) (w 0xe241b084a90b9e 0x2bc43894b718b72 0x1fc442e884f15e3 0x147c35286ed137e)))) (q (q (q (w 0x226c4d686c70aca 0x13044b389af116a 0x80c19089fd0486 0x29de11c8a7697fb) (w 0xa7c5ffc275068e 0x20745e34c018532 0x300e367810b0aca 0x3340778b8f1135)) (q (w 0xb2c5eb4c058d4a 0xd1c14b8a77180f 0x30144d682f516fa 0x26fc3f8885d0fca) (w 0x2e2445a810b0aca 0x1b3c27089670982 0x8e45d44b7d935e 0x2df413a828b068e))) (q (q (w 0x2eac14b428b83b2 0xc941788347042a 0xa7a145c28b0642 0xa7e1788347042a) (w 0xbcc172833b17f9 0x42c60082cf05ea 0xa2c14f89fd116a 0x2f22145c9a309c2)) (q (w 0x25dc5fd828b1346 0x3dc24c428b89ae 0x2e1c5fc820296fb 0x30041a380f30472) (w 0x7644d682f50682 0x2c7a5c4cb691346 0xfc58fc2991516 0x2ea617980ef155a))))) (q (q (q (q (w 0x2e4c32f84110701 0x28344df4b9388be 0x255426289e11757 0xd141218b931793) (w 0x1a9449e856504b2 0x2fe65e189549727 0x26bc5c5c3211715 0x2e4e1788b251726)) (q (w 0xf6427c840f0a91 0x2fee22f85b30b6a 0x1a9438285651792 0xa5a5e4c89b0a3e) (w 0x2ed2604c6850d36 0x26bc44d851f1726 0x17625c9c6cf1792 0x19042ff4c0b9812))) (q (q (w 0x2f0c4cd86d70b7a 0x26bc5c98bfb12aa 0x1a9406687051792 0x25dc367889b0a3e) (w 0x1344f688b51556 0x292c49e89e50096 0x40c07980f704f6 0x2aae556812f025a)) (q (w 0x27f2556cbf10bf5 0xc8c1a082950372 0xc8e00280030236 0x266c4d7864f0e79) (w 0x26fc1c4854b0aca 0x1f9c42987f313de 0x2c9444d851f090a 0x2e4e23486cf05e6)))) (q (q (q (w 0xd1c5e4cb7b0529 0x24f44f688b51726 0xc8c081899106c2 0x25dc26081d9023e) (w 0x281c270896709ae 0x190439e411f8b2a 0x152c2b289af0647 0x42c5e189bf1336)) (q (w 0x2f6445a49ed8d9e 0x147c42987f313da 0xa44602889b0fce 0x47c09280cd01de) (w 0x1a0c35086bf08d2 0x281c4b389770d02 0x130427084d70516 0x2da44d185951556))) (q (q (w 0x1a1434d829a823f 0xd141218b1a8523 0x2df23f3c70504b2 0x1f9a4f6c6c108e6) (w 0x2f223f3cb2505e2 0x1f9c555c3471516 0x17723f3c11d03b2 0x940138bc98522)) (q (w 0x117c3304bf18d7e 0x197c20c808e97f7 0x2fec03c84630166 0x9641a282410486) (w 0x1d763ae80008833 0x5740af807d1721 0x2fc420c4c0d8306 0x2ea458f829f164a)))))))) (q (q (q (q (q (q (q (w 0x47401f87e70d7e 0x2da449e89a303b2 0x15ac25b429f823e 0x27842628ada8833) (w 0x116c1fb841912ee 0x1f9e49e844108a2 0x9641a282430cbd 0x164c3408a68963f)) (q (w 0x98c10183211766 0x2c941a0834717b2 0x15241f28415163e 0x1f9c2d985b509f2) (w 0x181c3f3c99106c2 0x1a9438281d91322 0x29a64aa889b0a3e 0x2c7e22d8627163d))) (q (q (w 0x12dc20c857107ed 0x15940858baa9753 0x27864bb89e1098a 0x22d43648b1f1752) (w 0xd1450989fd135e 0xb941788b2504b2 0x1b6c2fd4a13927a 0x11ac5e64b1f8b7a)) (q (w 0x18ec60682e11772 0x1ffc43087370c72 0x1e16376851f0f0a 0x1e14302879b03c1) (w 0xfe458f899b038e 0x268425b8ba90a96 0x1b24467893b127a 0xa5c364819f13c2)))) (q (q (q (w 0xc8415c8275135e 0x8e413188b50406 0xd041a38bd90612 0x1afc28f86a51426) (w 0x10c01e895514d2 0x21ec44d89c50082 0x38c07b8a4b13ca 0x2fa44dc80cd01de)) (q (w 0x268c13d829f0252 0x47c0298b69127a 0x22d40858b9283c3 0xe0c4c88361155a) (w 0x12123c2c3891336 0xf1428f87d31502 0x11a417987851136 0x181c555899106c2))) (q (q (w 0x1a1435086bf1322 0x259c4bb86810d06 0x135c1458a070246 0x14c0f084c109c2) (w 0x268c0ec8595023e 0x1641e4411f96d2 0x47c4fc8b8880b3 0x7861c487f8823f)) (q (w 0xf44aa8a130fcd 0x147c35280430082 0x226c4b38a79138a 0xbcc17a89a3127a) (w 0x38c0668be9025a 0x76450a812901ee 0xd1c14f81df03ba 0x26b201ec11f0492))))) (q (q (q (q (w 0xd1c17a803d142a 0x2ff201ec11f0492 0xbc44fe88b50216 0xb3c17a82f305ca) (w 0x7764d18347068a 0x25da0efc09b0169 0x13b427084d703ba 0xf608f8249007a)) (q (w 0x27aa08fc6c716e5 0x2dd20eec74b0626 0x5ba145c6ed0e96 0x1e34245848502b2) (w 0x1fd442e88490fca 0x13141b084a70fe2 0x24720acc6a908d2 0x1e1601e829f856e))) (q (q (w 0xa6a3c6c5b90bdd 0xc08d479b9666 0x28543c247d3800a 0x1f9e59b83c48f0b) (w 0xb6c28f86a503b9 0x1f163e387c48fe3 0x5aa3fac8650672 0x16e42f847ff8052)) (q (w 0x2b14253493d8712 0x1bb43a5856516e6 0x1b2c49e49b98d8e 0x1bb43a5870e927b) (w 0x1e14276829e938b 0x2c0c39f403d807a 0x12641b881c08f0b 0x117c1ef49e18536)))) (q (q (q (w 0x284e4fe834493cb 0x209a534c4c5137d 0x8ec58148279092 0xbe417482029503) (w 0x1ab406c8b8e9557 0x7dc0fe8306955b 0x2aac11d8b40958b 0x2cde2de85f49667)) (q (w 0x12625bac4691741 0x2e4e0978b89804e 0x2dca5d0c3890945 0x1b1c18986ed0fea) (w 0x1e3e3e3878e9753 0x2da45d5c2b51205 0x1bb4397403d807a 0x2fc61cf89e4979b))) (q (q (w 0x2c0a5b9c6ed16e5 0x2ff63a287410c92 0x30364ab82db1115 0x19045a98a2317f9) (w 0x42c45b4a238dae 0x80c1948740981f 0x184c38f4c119606 0xd0414c8c010d2e)) (q (w 0x1a2c3a24c0185ea 0x42c45947438e86 0x255c1b089928e8b 0x305613b811a9827) (w 0x876014821d0381 0x1c0a255c02b0955 0xd541d747038c32 0xea61aa83a8875f)))))) (q (q (q (q (q (w 0x16fa1d6c3550759 0xd541d545bf86b2 0x11fe1ab847e8757 0xdf21c0c3530701) (w 0xd4c1bf437d86a6 0x12f626984bc86ff 0x27b231ac6130c69 0x3bc39349ed89a2)) (q (w 0x188e30586228e4f 0x27c2310c60b0c41 0xd2c1b549f18d22 0xe4e1a6839286d7) (w 0x18fa0cbc1970355 0x183431e41ab8c1a 0x16ee30785ba8c7b 0x2ce231fc6b715b9))) (q (q (w 0x130c5a14add8d6e 0x2d0e35e8b449673 0x24f25a2c6c116f9 0x1b2c4d9493d8c02) (w 0x26d636589b49367 0x2bd251bc6c9146d 0x1a945c74af58d56 0x2dce3638b7296fb)) (q (w 0x1eca5c3c2ff170d 0xd4c54f47b38d92 0x1ea626187a8953f 0x18ba19ac4c30669) (w 0x1d2457241fb83f6 0x276e1f989da8c5f 0x2dfa570c74d15c1 0x1a8c5f24ae58d8a)))) (q (q (q (w 0x2e3e3068bb896ff 0x2fda0d1c6a70345 0x1aec2e94bb98d76 0x2dc63658b708ba7) (w 0x23adc75b0001 0x1d8400f40018eaa 0x1d563b6803a803f 0x30201dc76f0075)) (q (w 0x1e740fa40c18ef2 0xafe3dc82be83eb 0xf8a3b0c7d707c5 0x1f7c1f1476d8fb2) (w 0xf8e3f083e28edf 0x13da3bcc7fd09ed 0x204c2dd44f79002 0x16ee40a85ba8f3b))) (q (q (w 0x19fa3dcc8410cfd 0x211433f47d79086 0x1e2e42e878a8cff 0x1de215fc853057d) (w 0x214c3dc477990a6 0x1d5641e87548f73 0x13da3ebc8490fad 0x1f1c3c444f7901e)) (q (w 0x1dde3e387768f13 0x30201dc7c70075 0x212c0fa40c18f8e 0x1d86425876083eb) (w 0x23c9c84d0f25 0x21343b64001909a 0x1df6423877c8edb 0x1f223cac8470f29))))) (q (q (q (q (w 0x211c41747c7908e 0x1e76423879c8f93 0x1dba3adc8050eb5 0x1ef43ba476f900a) (w 0x1e663de87988eeb 0x1dfa3c1c7bd0f05 0x1ef43c8477f8f7a 0xfb61f6800e8f23)) (q (w 0x3a1abc357001d 0xd24007435386a6 0xd561aa800e8693 0x3a1acc359001d) (w 0xfcc00743e787ce 0x1ef649a800e87e7 0x3a3ecc925001d 0x242c00747df9252))) (q (q (w 0x1ff64a0800e8fc3 0x3a400c945001d 0x24e40074805925a 0x3e498800e901f) (w 0xfda006c00d07ed 0x2c1fb4007800e 0xfde0ce85ba8017 0x2dca2ddc19d0f39)) (q (w 0x1aec5c3479d8e96 0xcd63a683349027 0x276a40ac4c316a9 0x634570482f87d2) (w 0x210619d8b32907b 0x2dc20d1c2df0345 0x1945f848438c02 0x211e1b883e0908b)))) (q (q (q (w 0xa6c3cd80250381 0x2c0068a789093 0xf82425c9a3000e 0xc12426c45f06ea) (w 0x214e2ec82750c52 0x1afc14882950536 0x116c32c485d836a 0x15dc005490b8c4e)) (q (w 0x8540e149258ada 0xc1414c421583da 0x24a634b86ff0f36 0x24b60da82770535) (w 0x24c6479838911f9 0xcb249ac6410cb5 0x1bdc56487410486 0x11c41c587589273))) (q (q (w 0x25624a0c4a7094a 0xa6a4a2c99506c2 0x1a0c49449db8366 0x2b8623b83529253) (w 0x1aa41b4807b145d 0x178632085e0945f 0x25c0b78be302e1 0x85c5404b3382e2)) (q (w 0x210419283449503 0x90405748419556 0xb414b4b558472 0x2dce5d9827516e3) (w 0xd0440982390406 0x5aa5c3cc01068e 0x2b2a5d9c295043a 0xf22565c46d08d6))))))) (q (q (q (q (q (q (w 0x33442847af8f5e 0x21463548487090a 0x29ca5f1c837138e 0x29ce39187210432) (w 0x2e1a5f2c6f70e81 0x7025c3c2f50d76 0xa5c14c802d043e 0x2fc639187210d2e)) (q (w 0x2dce13a8b730531 0x2fde13082570405 0x22aa60bc3090679 0x153c54b4c19863a) (w 0x2fe05f8138952f 0x1fb209cc5510b41 0x152c39e4c1b84ea 0x4640654c1d8c6e))) (q (q (w 0x4fc13b811988f6 0x216c2d04c1f81ce 0x153e282854f152e 0x4e2610c6d917c9) (w 0x15f442541398a0a 0xc742ae87349847 0x309e1ca89c8984b 0x1c8420a85291095)) (q (w 0x125a614c6f7146a 0x15fc4254c2b81fe 0x343f04c2d8b0a 0x2da617c0070016) (w 0x2c4004c31810a 0x77a619c9ab000e 0xc5c398406180c2 0x21943c7816e862f)))) (q (q (q (w 0xb8e3dd82e2986b 0x12da3ddc6110e15 0x1bc438745858b0a 0x27d216ac2d5186f) (w 0x8bc39749f58d82 0xd2c2424c398456 0x20c43114c3b869e 0x1f8a311c60b0ec2)) (q (w 0x2b3a225c44b0ec2 0x1eea3b0c615047e 0x82438a47bb8c16 0xd9c40c42098c3e) (w 0xe42f847e38c3a 0x8bc114878c987b 0x30fe21585ec8453 0x198261ec0371879))) (q (q (w 0x16e42e54c418c82 0x1844306872c9887 0x8ac1168170988b 0x8b620185ca8457) (w 0x1904201c39b0be9 0x30f62dc8c3c988f 0xd4a624c61b0e39 0x18b40e04c4b8062)) (q (w 0x3400587bc989b 0x19043a34c4f800e 0x30be48d8c2e98a3 0x172a629c8350c79) (w 0x151a62ac60b0c1e 0x28d262bc499081e 0x1aec17f8c598c5a 0x27c22a80b298b7))))) (q (q (q (q (w 0x317e006835498bb 0x17da41dc83b0c79 0x2c4024c618c82 0x318e4ba800d000e) (w 0x2782632c6930e8d 0x1b0413b80eb0f36 0xdb41ec49e193ea 0x15f401f884b08b2)) (q (w 0x1b6461384b50976 0x1cca613c39d08e6 0x212a399c7350cda 0x2ff239ac5410a5a) (w 0xc843c24c678642 0x172a3c2c26304b2 0x18741fd870b1572 0xc6c3d04c698d46))) (q (q (w 0x5c43ba809898d7 0x31be220859e98db 0x212a638c39b07bd 0x2dca639c44f08b2) (w 0x103c1bf4c75858a 0x3ac63bc4970932 0x1bec38f4c79800a 0x12142e4870a98f7)) (q (w 0x2b241218c1098fb 0x17f263fcc5b1842 0x18b438f4c818c8a 0x2bea641c203159e) (w 0x15743a48c858dda 0x32260058c4a990f 0x1264207800706fd 0x1a4c2fa4c8b892e)))) (q (q (q (w 0x1edc4164c8d8e7a 0x2ff61958bfc991f 0x30ce4d5800d1865 0x125a648c6c90e5d) (w 0x2c92267c473099e 0x2fcc1238b810486 0x324e28c85a0848f 0x325613182590405)) (q (w 0x185430c873d1355 0x326662d8320992f 0x326e5f182cf0ec5 0x21ca64ec9c70b95) (w 0x327e4b288ab048e 0x21e2650c26b068d 0x317a43cc98f048e 0x2f7262fc395073a))) (q (q (w 0x3ac1aa4ca38d9a 0x329e23989f4994b 0x29d653a838107b9 0xf5a2dfc6170b7d) (w 0x1262654c3df004e 0x289c2444cab81d6 0xa62657c5a1195b 0xfc1ec4b7196e2)) (q (w 0x32ce23d83569963 0x32d62d0885b0e59 0x2c0265bc6ed0e59 0x14ec4ef4cb98c8e) (w 0xcac39f4cbb8c56 0x2ca414c4cbd8c92 0x313414b4cbf81fa 0x1a2c348871f16e2)))))) (q (q (q (q (q (w 0x33060cb85ce989b 0x172a61fc387187d 0x330e351835f0c3a 0x2d4c12f82550405) (w 0x10441bf4cc58cba 0x33163208cc4998f 0x332640f8a870909 0x1a8c30e83671381)) (q (w 0x17b2665c9d3106e 0xf02210c421083a 0x20cc0d54ccd8706 0x326e3518c9a999f) (w 0x12d2668c55b0b49 0x83c0cb4cd38afa 0x311e36c8c4699ab 0x1ca42fa84af0bed))) (q (q (w 0x12cc1d544af8da2 0x1b8a259c04d086a 0x336636a8cd789b6 0x18860fa88310c41) (w 0x2cc05a8021011d 0x1a040778a888043 0x3bc14c48318d22 0x15e422685b29513)) (q (w 0x5ec12080a499b7 0x33761f7856f02fa 0x235266fc2b311ad 0x1140534ce18566) (w 0x1acc24c4045887a 0x204c603820299c7 0x239c17a83470472 0x3cc0974c078d6e)))) (q (q (q (w 0x1aec6004ce580de 0x339e312871c9803 0x339a674c5310929 0x301c1a04ceb8d6e) (w 0x33b65b488e8980f 0x2f42677ca1511d1 0x12325e8c6730cf2 0x172c33a881f150e)) (q (w 0x1c4e3518bd10e26 0x1e12678c42d0755 0x28523c2c6d70c82 0x189c3314cf389ae) (w 0x33de3b4828699eb 0x286c2534cf9833e 0x2b4442f4cfb8b42 0xb7c4dd86ed19fb))) (q (q (w 0x18b43914cff8a32 0x340e33a8afa9a03 0x1cc2682c069025d 0x272c4f384a7054e) (w 0xa0c2444d078d9e 0x341c42787e50e1e 0x1ab428887490dda 0x1c7a141c4c308d2)) (q (w 0x2c1c17d83411522 0x21ac224859c9523 0x342e03283569a13 0x343625c84350759) (w 0x17c687c1130259 0x344e0858cfa9a23 0x13d268ac6b519b1 0xc841a04d178daa))))) (q (q (q (q (w 0x346e4738d1995d2 0x4a268ec1170259 0x2bcc4754d1f81c6 0x4ba579c2cf05ea) (w 0x33ea690c129007e 0x4540944d238cea 0x2fd61808bf49a4b 0x1c52693c44107b5)) (q (w 0x155c68949d593aa 0x33bc27788e89a27 0x228c1318a669a53 0x152c5a7855718ce) (w 0xa62695c8df11ce 0x2eec4d94d2d8d82 0x34be26d88e89777 0x1b444744d3199de))) (q (q (w 0x33b44708d311a56 0x18a40dd85d89a57 0x34ac6978b4e8377 0x34ae6778ced11c2) (w 0x10bc002808f0165 0x13fc2c5815107ca 0x27f404e817f02f2 0x32541a2400584ae)) (q (w 0x2bca27fc8e70642 0x11a43528d07109e 0x136c27388df11ba 0x14646958cef0982) (w 0x23843a482f3110a 0xbd447586ed19da 0xbc427f88ed11d2 0x42c5ba44ff85ca)))) (q (q (q (w 0x228c579c0d90b17 0x98c17b8a67110a 0x2baa697c6ad0d9e 0x239444289b3141a) (w 0xd1464a878505ce 0x239c2888d2f0642 0x210447542e788d2 0xb9e47386d105ce)) (q (w 0x21ac224818f0b3d 0x42c40488a3000a 0x2bac5ba88370206 0xbec442851301b2) (w 0x23ac17c8aab05d2 0x1ab417388ed0506 0x237c46e86cf08d2 0x235447484db09ce))) (q (q (w 0x33b447088e709fe 0x34a446d8cef0982 0x3645ba40059a56 0x13fe0858a6885cf) (w 0x210647484db11bd 0x1894471486b8d9e 0x346e0028d1a9a5f 0x29a40858bd91145)) (q (w 0xd8424287e51396 0x34c623488e70d52 0x228c40382471a11 0x1d243768c031a0e) (w 0x130467688e111ce 0x23b46958d2911b6 0x139c46e84691a36 0x341e67784db11be))))))))) (q (q (q (q (q (q (q (q (w 0x238c6838c0711d5 0x139c46f88dd1a62 0x21ac69584c109b6 0x34a446d800519de) (w 0x17546634c0791d2 0x1a74392849b0062 0x291414a82990d2e 0x175635d827b11ba)) (q (w 0x1a5c28987271109 0x140c35d87210baa 0xa645ff83408bab 0x237452286c1052a) (w 0x301c2ea88eb0a22 0x33b447088e704f6 0x23b22eac0051a52 0x23844738283176a))) (q (q (w 0x237c0028d2b19da 0x23a427388dd09b6 0x1c9667785d511aa 0x34ba522c8e71929) (w 0x1fcc41b848506c2 0x228c38f810b094e 0x140c522831f0596 0xd041a3823914e6)) (q (w 0x1ab439288eb0d5e 0x139c46f88dd08d2 0x175446a88e909b6 0x239c695886b000a) (w 0x34a446d8cef0982 0x1abc34586e0800b 0x175657688e48597 0x12143f289cb1366)))) (q (q (q (w 0x189447186a906c2 0x1abc38f87210a06 0x237c46e82cb08d2 0x33b447084db09ce) (w 0x34a446d8cef0982 0x1b4437042cb91d2 0x136c3578b4f0e4b 0x33b447082cb11d2)) (q (w 0x1d5c2fb42cb99de 0x155c2d247578bea 0x1aa4585486b831a 0x29160028cde9147) (w 0x2c2e4d98a0d1145 0x23b41c4874d167d 0x1b8436986d111ca 0xc0444285130322))) (q (q (w 0x13c43578a4511aa 0x130467688e10902 0x235c69488db19de 0xb2e24f82cb000a) (w 0x291646e84e711d1 0x2912165ccef0596 0x210467782cb08d2 0x16f42ec42cb99de)) (q (w 0x29164e584a69083 0x239447683890669 0x236c37086d30da2 0x238426d88df1a52) (w 0x23ac00288d719da 0x33bc27388dd0596 0x235c67088e90d6a 0x1a40924005800a))))) (q (q (q (q (w 0x1b1c4dd42cb81da 0x2ed623984ba969f 0x29125ffc6cb137d 0x169441e88070cea) (w 0x110432f483d8d8e 0x1292603c61b148b 0x1b4458c4cdf8712 0x2b7e56f85a099c3)) (q (w 0x33b636985bd0ead 0x17b2683c20f0c45 0x1b82684c4a5144a 0x27ee358862513f6) (w 0x2f9268dc6c716e9 0xd845424d298da2 0x34be5fb833c9a57 0x572698c259067d))) (q (q (w 0x8ec3a141318262 0x34d65ea848a9a67 0x34de2648361090d 0x153469cc46f19f5) (w 0x117c2d94d3b8a0e 0x124c01784969a7b 0x35060368abe9a7f 0x30ee28886a51875)) (q (w 0xa5414c82771895 0x351627786e49a87 0x64459f4d478d5e 0x6442d04d498a26) (w 0x130c2aa874d0a26 0x353632487429a97 0x353e2ab818719f5 0x13845054d518216)))) (q (q (q (w 0x355623185b09aa7 0x3142426c06f1099 0xe5c2fa4c518dae 0x356636b864d1aaf) (w 0xc8a6adc1b50529 0x13444f143238dae 0x1b6c20149e388e6 0x331636b8cc48807)) (q (w 0x2f5a6aec2db1389 0x1afc4964bd78d6e 0x358636d84ba9abf 0x2ada6b1c21f037d) (w 0x1dc0954d6584ce 0xaf636d82bc9acf 0x2f761a8834d17b9 0x1d0a6b4c3710931))) (q (q (w 0x1c7a6b5c6470b12 0x272c59c4d6d85f2 0x136c242892b0fca 0xd2c1a7834d0982) (w 0x35c637b8cbc9adf 0x4a26b9c69115ed 0x1cc0924d7589da 0x125c20784989aef)) (q (w 0x35ee13481ee9af3 0x4ba62bcc57092d 0x33be6778d7d80da 0x2f726bfc027025d) (w 0x16825eec6cd0c0a 0xa626c0c74f031a 0x2c644994d838d6a 0x28da6c2c6d10c02)))))) (q (q (q (q (q (w 0xd126c3c6ed0e96 0x13425c4d898612 0xe8c25b4d8b896a 0x363626d8d168747) (w 0x4b26c7c6ad11e1 0x132461d4d9180c6 0x18fc1be85dc9b27 0x365602584ba8c7f)) (q (w 0x30ea6cbc45b0b69 0x24fc2618af9141a 0xd3435986af124e 0x12be32084ae9b33) (w 0x165c2424d9b8d0a 0x1f545438af90782 0x181c40b881f1396 0xd2c1a7834d15ea))) (q (q (w 0x1b822cbc6ad06a2 0x36763698af59b36 0x18dc43782690cc1 0xf042f684410892) (w 0x21be1a8834b069a 0x7ba6cfc5551b0d 0x1af46b44da180c6 0x1ae40788b589ad3)) (q (w 0x368e4fe833c96b3 0x36961c0844f07c1 0x4926d3c0650259 0x13945ae4da981ee) (w 0x36b613687b89b57 0xd5a6d7c2f5147d 0x11ec0654db188ee 0x36ce08880e304ee)))) (q (q (q (w 0x7ac6dac23d0689 0x189463d4db784aa 0x36e6320865898f7 0xe8a6ddc2390cbd) (w 0x36f62b883a3822e 0x17726b4c4771ad1 0x10c43a14dbf8b7a 0xe6c2fe4dc1885e)) (q (w 0x11e46c54dc38db6 0x13b450a893a9b8b 0x11ec15e4dc79276 0x287650e8732857b) (w 0x133a6e4c0771091 0x24ca6e5c6b301e2 0x1ad435888f10b2e 0x1ed44918dc7125e))) (q (q (w 0x249c26d892b0982 0x165e3708a1509ce 0x2cd449b8d8510dd 0x1f943f58d9b1046) (w 0x24fc2aa8c3b1286 0x236437086af1b32 0x249c3da89230b2e 0x136c49586cf09ce)) (q (w 0x28542608dc7125e 0x35bc0da8d8e8b2f 0x27ec31285030bb2 0x236443786011266) (w 0x20a46c98bdd127e 0x1fcc3fb8837166a 0x1b4c4a1893715b2 0x165c340868d0da2))))) (q (q (q (q (w 0x139c49589270d9e 0xd3450a84c109b6 0x248c6e3892f069e 0x22405b45978f6a) (w 0x113c330408988ba 0x198c218865a90df 0x248e325865a91b3 0x197a493c1cd03dd)) (q (w 0x165c49d492b9b82 0x24ce0e881ec8b2f 0x24de07b84d114d5 0x12e24a1c39d14e9) (w 0x38c4964a6b88f2 0x3946b4492d8d7e 0x30ee31485da97bb 0x339e35b86f719cd))) (q (q (w 0x31262e585031891 0x124a6b4c27f0f71 0xa6a6b7c5310d72 0x4aa6c2c0f70d82) (w 0x4b26c7c027005e 0x4aa6c9c4eb00ee 0x18a42ec4d999b92 0xf942288cb89b37)) (q (w 0x1c00687de9973 0x306a6e0c9650016 0xe9c6594c1b8652 0x12e636d84b70972) (w 0x371e07080ed0fbd 0x37260da8275052d 0x7ba51cc2511471 0x351a6e6c1cf04aa)))) (q (q (q (w 0x12441c04d478da6 0x1b5c2fa4dcf805e 0xe240ed83c49ba3 0x1b5c2fe41db927a) (w 0xc6c5284dd38c82 0x1bb44eb4dd5862a 0x275e35287490a22 0x7b20dfc031037d)) (q (w 0x32d26ebc1f1046e 0x1d726ecc5110dda 0x1d8a06dc0d301b6 0x3ac3af4ddb8a22) (w 0xb240a84ddd88ee 0x378616082029bbf 0x378e390871d0446 0x3796016802303d1))) (q (q (w 0x334e36c847919a5 0x2aea6efcddf02f5 0x20ea55dc6ed05be 0xb743874de78f46) (w 0x37a6272812e85bb 0x37ae224818b0b49 0x2941d0843d097d 0x4a403a84f0887b)) (q (w 0x14bc5194ded824a 0x210e23488429467 0xe2449e8a250949 0x146416d8afa9bdf) (w 0x37ce1c184a49be3 0x17c25d8cbb10be1 0x6643658df58712 0x13b454d4df7833a))))))) (q (q (q (q (q (q (w 0x37ee2738b449bf3 0x276e36080ff13b5 0x173a653c4cd194d 0x1a1c0654dfd86c2) (w 0x380627289f49bff 0x129a58fc39b163d 0x18ac51a4a319462 0x381634e829a9c07)) (q (w 0x233a703ca15119d 0x2cba703ce0709da 0x20a449e88c9036a 0x15541c48af90fee) (w 0x234c46588c31182 0x1b4c26084e709de 0x2bbc50a868d0da2 0x1aec0cc8cd9118a))) (q (q (w 0x230a704ce07118e 0x20ac5738b3909ce 0x37de30283891bee 0x232c6fb84ef1181) (w 0x1b5436988d3118a 0x1aec50a86e10da2 0x382445d8e07118e 0x190436b8b409177)) (q (w 0x22ee45d88ce9bef 0x2312605c1b51815 0xdf2703c6cf1a2a 0x1ad466b4e098822) (w 0x1a9423487b899af 0x1b7a705c19d0336 0x1a446c24e0d8da2 0x15543964e0f8dbe)))) (q (q (q (w 0x1fcc57c4e118dda 0xe2427388c31c16 0x234c46586ed0aaa 0x1b8450a86d10da6) (w 0x381c35a88bb11a2 0x231c3da88c1098e 0x22ee68a88c516d2 0x17642ee862706f9)) (q (w 0x382e22485a69c0f 0x2782640c1cf1901 0x190458d49e188ee 0x1afc1728dc89c27) (w 0x2ba45c58b249c2b 0x22ec4674b8b9a32 0x34662738a149177 0xeaa70bc8c3119e))) (q (q (w 0x21ba70cc5f7086e 0x7441d5486f8c8e 0x232c25788d29c37 0x208c41f893d0dda) (w 0x232446088a30fca 0x285434286b109de 0x6740cd81990dc2 0x11a445d88bd0d4e)) (q (w 0x232670b84c30a22 0x213c38782cf17b1 0x300c41f88bf1142 0x234c37682b30e92) (w 0x144426188c90da2 0x1a9c0ce88cd0336 0x385c23488bb117a 0x6745b488c6833b))))) (q (q (q (q (w 0x13ac520419d919e 0x29062758bbc9193 0x13c25aec4eb16b9 0x385e094812500ee) (w 0x220a70eca831145 0x2ddc40a88a11522 0x13bc46388c10712 0x1b4c46988cb09da)) (q (w 0x1b8450a868b0da2 0x22f4466819b0332 0x233c35784691176 0x22f20ccc19d11a2) (w 0x66445f88bb0566 0x66e29c87208333 0x131446384e91181 0x6660cc88cf0986))) (q (q (w 0x6660cc8d191185 0x2e320cec6491555 0x10bc2da425384a6 0x228637987b89107) (w 0x2bd20ccc199119d 0x234c36588cb0d86 0x6660cc88cf0d8e 0x6660cc87db1189)) (q (w 0xdf215ec1110579 0x116c33148bb8062 0xbec5eb48bd8c56 0x230623185b2917f) (w 0x233a461c0f518ad 0xd442dd41998332 0xd461a883f68b77 0x373a022c1750089)))) (q (q (q (w 0x1abc51a4175881e 0x133e35984ce87ef 0x24da462c4e517b9 0x1b4457748c78d82) (w 0xaf626c82bc9197 0x1d5a422c4eb1089 0x1b443a047578da6 0x233e35b8c7a919b)) (q (w 0x30aa426c4eb1099 0x1afc6e448d18d82 0x20be294882e91a7 0x24a249bc6c91849) (w 0x1b0463c49298dee 0x82635182089523 0x32e257ac51b1995 0x1afc6054bdd87e2))) (q (q (w 0x2aee3538aba9817 0x210a612c7491c21 0x1ae46144843898a 0x1d8e35287629853) (w 0x1f8a40cc6a91031 0xff463447e38d4a 0x13362668c269857 0x3132613c6c1197d)) (q (w 0x19a45e84c4d8d02 0x2fc635d8bf097a3 0xa0a5d4c74b1751 0x1b6c21e42838aaa) (w 0x28be06b8a2e887b 0x33fa634c6bb1905 0x1b1c5184c798e92 0x20f62aa883c9463)))))) (q (q (q (q (q (w 0x163e2c783ef0b21 0x16462fc868d0bf9 0x2aea2fcc4771521 0x1b1c61245fd8e92) (w 0x210e35488429523 0x31e23f1c51b0fc5 0x1b6463f4abb8d4e 0x20f63a6883c984b)) (q (w 0x31e61ee802f14e9 0x31ee282850f07c5 0x2fd263fc00d1911 0x3f635c853f01fa) (w 0x128a5facd690915 0x1a041c485ed183a 0x307641287f30d06 0x1a0432685770e79))) (q (q (w 0x1c9c4834c838d06 0x1a443688921113e 0x1e7c5c785ba9913 0x1cb410882330576) (w 0x218c3dd870b169e 0x2b9c4e987b90ef2 0x41c05e89bf0fe6 0x1a94364859704e6)) (q (w 0x1e7a139c19908d2 0x1cb410882330576 0x218c3dd870b169e 0x12a43f98ae713a6) (w 0x1df43a8838b021a 0x66436485970ef6 0x84415d8c6a8b77 0x218c3dd870b169e)))) (q (q (q (w 0x6643f98ae713a6 0x1c2c108879e8ef3 0x20fc42f884f188a 0xaac15d831b0f72) (w 0x13da3bec1990d92 0x9f41f180dd02ae 0x218c4e987b90f76 0xd443be873110be)) (q (w 0x1de425183850712 0x4343ac875b0eba 0x6642dd86c90b2e 0xaec18d862082af) (w 0x1eec3858b4f0422 0x1fcc57389d310c6 0x1b241398157137e 0xd8426284690d4a))) (q (q (w 0x55e0cc835d06c6 0xaac3ae8351107d 0x2d3c1c58389020e 0x272c4f384a3094e) (w 0x9ce0cc86c90b2e 0x1f9438781570911 0xd841b18273109e 0x55e23484c50d4a)) (q (w 0xaec18d82111bcd 0x1c2c38783850712 0x128c5a7872d188a 0x2a1c4e589e710ae) (w 0x1b240ab84850fca 0x66423484c50d4a 0x9ce56d848482af 0xaae23484c506c2))))) (q (q (q (q (w 0xc6e37c852d14dd 0x1abc37080ef13e1 0x16fc34f44f78602 0x18865db893c8b77) (w 0x2f9c3bcc1db0b9d 0x1f943f58823166a 0x16e426284691146 0x1044391477d8d52)) (q (w 0x2b6e20788ba8f77 0x18944fd85d70bb2 0x20dc4518915176f 0x144c2348ad90fe6) (w 0x244c487890d0712 0x139c27789171242 0x1b4c36884c109da 0x1b8450a89110d1a))) (q (q (w 0x1abc27b88891a2a 0x2124031835698d7 0x266a424c69d004a 0xe242f64cb98d96) (w 0x313a65fc5b90bdb 0xbfc3914c4f931e 0xc0804ccb8c5a 0x200c2b44cff8012)) (q (w 0xe2425445698eda 0x3fc65248038d96 0x126c1e68496994b 0x1dec06e43cd994a) (w 0x341206ec1990ea2 0x44468f475181e6 0x3296270812e8ef7 0xa54552833b03e1)))) (q (q (q (w 0x341607b806d0366 0xfcc1a985470935 0x99c0f44d1f87ce 0x1a7413b8d1f0096) (w 0xbcc17a86c10536 0x373e1bf849a9b93 0x2e2c38183e909f6 0xb9417a86c10c32)) (q (w 0x15742ab897a89f7 0x22b42aa88b88e07 0x99c6d047038e06 0x16ea708c04b1bcf) (w 0x2e8c5c58dcd0dba 0x26ba2ddc2f5134e 0x61c28c86a3190e 0x268c44d89911716))) (q (q (w 0x43c27d85bb116a 0x13043608e111a3e 0xbcc17a82cf09a2 0x139c0908dc90512) (w 0x13ee07b8d0509ca 0x13ec23b8e1106ad 0x268c51c44fb9a0a 0x1a7468f804b03d2)) (q (w 0x13ec49681b50536 0x341407b86c10242 0xbcc17282f509ce 0x347c031812489f7) (w 0x6d414d869d0b77 0x341407b86c1125a 0x1b7627d82f305ea 0xa6c34e82770b75)))))))) (q (q (q (q (q (q (q (w 0xbd468280f70d82 0x212409245bb85e6 0xdfc2a3849b08ee 0x3dc36083eb07ea) (w 0x2e8e17982f509ca 0x373a643c3a900a1 0x37740a783e909fa 0x13ec6d44dc988ee)) (q (w 0x37263608dc89b53 0x3dc36088491a3d 0x21245098dc89093 0x2e8c51c8da900c6) (w 0xbcc27d86dd0b76 0x3dc17882f505ca 0x25da27dc4e51a0a 0x13ec51f45bb8d9e))) (q (q (w 0x1b7650d84a489f7 0x42c2b2831d1551 0x2e8e0e681e89437 0x13ee27d84e71309) (w 0x21226d4c92d0bf1 0xbd468281ef1b42 0x4ba424c1b505e6 0x1dc2fc4dc983ce)) (q (w 0x37240da81ef1092 0x80a424c0f709f6 0xfd40318a391746 0x1a7413b8c571a3e) (w 0xbc417a82e505e6 0x3dc36082950536 0x4ba68fc4fb1a0a 0x347c27d80f703ca)))) (q (q (q (w 0x12646f383529b93 0x1b0414c869d04ee 0x372427d8d0501ee 0x13ee68f8dc91092) (w 0x2126434818f1101 0x21240c3818b10cd 0x219e44185ae9093 0x21a6083810d01b9)) (q (w 0x59c12082211bc1 0x220e0be817b02ca 0xfe01f8043096d 0x2e7636d839b1739) (w 0x6642af856314a1 0x16941fe85a09a0b 0x2e460cc8b909a3f 0x25c7c199171d))) (q (q (w 0x66456540018332 0x1d760cc875c9597 0x1d6a3acc1990eb1 0x6643d0475b8332) (w 0x2cce0cc8b328f43 0x1e7a3d1c1990f45 0x6640fa479f8332 0x25060cc894083eb)) (q (w 0x3752528c19914a1 0x66406d4dc98332 0x66627c858c81b7 0x25da6e7c4410cc5) (w 0x256a6eac4e709a2 0x3b453c4de189b6 0x2f40b74de781c2 0x93452840bd8176))))) (q (q (q (q (w 0x347e2d28d1f0896 0x7c26f0cdd51bc1 0x112443e4e1180ee 0x36c1f14e1f92ae) (w 0x135427a4e218916 0x15342828cae89ab 0x34ae2dc8d2a9c47 0x389636886d3133d)) (q (w 0x34003800b001d 0x116432c4e279306 0x9f406e4e298c56 0x171405d80390f72) (w 0x128c4df801d02b6 0x1224242870f0e16 0x218441b89d31586 0x1bb46ec8a9110be))) (q (q (w 0x155435484690b2e 0x1d741f14e2b8d8e 0x2ec01c841d1c5b 0x26fc2ce801d06ce) (w 0x203424484850946 0x218443188371586 0x1554354846910be 0xe141e0441d8d8e)) (q (w 0x6446494e2f8886 0xa1c2e38bd09927 0x1f943b4883f1c63 0x38ce353848d0fde) (w 0x19ee353867b1c61 0x15123ddc40f0f75 0x38c638f87230df2 0x7aa0cec19d1681)))) (q (q (q (w 0x2a82012c1ef004a 0x135c2da4aa18d2e 0x2db63518b6c9c6b 0x172a71bcb210b21) (w 0xeb425b4e399662 0x8641a144b78972 0xe9c2fd43438446 0x2c8a71dc6db03a2)) (q (w 0x2a5a71ec5530a9a 0x8bc31e4e3f8d8e 0x38b61ae8e2c845f 0xdf4013802f025d) (w 0x36062888d809c83 0xdcc07a84e50929 0x185c30a87569c87 0x260e27689829c8b))) (q (q (w 0x1762722ca151c8a 0x184c1f585d71176 0x10c1d548bb8c2e 0x391672289a29c8f) (w 0xa646a1869d1689 0x392636080f71a42 0x13bc4b2884312a5 0x6f462789a309ce)) (q (w 0x67c1f883eb07ea 0x2dc2725c0f3052a 0xcc25b8c6810d22 0x318c08a84b10e7a) (w 0x4bc0818b711c96 0x186454580f3024a 0xfac10081ff0c2a 0x1c7a0ffc3f507e2)))))) (q (q (q (q (q (w 0x80630986190d76 0x263a258c4db1345 0x254c1be8d2b0bae 0x130430b861307d6) (w 0x25d44b28469033e 0x2dc427789a296e3 0x313a5b8c9650d4a 0x13bc4a988bb0c02)) (q (w 0x33407b8b711346 0xfac3488299052e 0x55a5b8c3f507e2 0x1632627c6ed0aaa) (w 0xfc44d58c97064e 0x1d244dd4c9787ea 0x155459c8ae710c6 0x254c7138389192e))) (q (q (w 0x139c27784ed12ca 0xfc41f58b711346 0x269c0ff830907ea 0x25d4365833b0402) (w 0x7fe72289990962 0x28540ff86b51345 0x30c09741ff9346 0xad447340c3825a)) (q (w 0x7fc48082670403 0x1854135846483ff 0xcee30983f107d6 0xf4419d84df1175) (w 0x1ac43b38659142a 0x268c30b86130c2a 0x12c60df85d88677 0x1cfa19dc33b131d)))) (q (q (q (w 0x18540ff89a30da2 0x44409441ff8c32 0x185e1c18d2689bf 0x1b541008cd71201) (w 0xfc41f58c631346 0x28944d9420187ea 0x25944a98469127a 0x186637186df09de)) (q (w 0x254c28983610ef9 0x180c27384ef12ca 0x1a443938899142a 0xf471385550c32) (w 0x1ad41fa83f107d6 0x26ac19d88e7038e 0x7fe4d1820103fe 0x2402100c0f51949))) (q (q (w 0x99c47381ff056a 0xcee36b873e83ff 0x26621fac7a31075 0x1ee20ffc1ff1c8a) (w 0x3b4092461988e2 0x1b8e08384a681db 0xd5241dc03d0009 0x12c5df489981ca)) (q (w 0x444072812a9177 0x142c28e8b229203 0xeba28ec75901ba 0x6c0cb4953809a) (w 0x83410885cc92cb 0x25d608a8124841b 0x11924c7c6d115ed 0x18542ca84ef04d2))))) (q (q (q (q (w 0x268c30983f107d6 0x268c50a89a31306 0x239c15b891a87d7 0x2eea0ffc3eb03fe) (w 0x1a4414b43eb8712 0x13c6ca43f18d02 0xfaa473c1d708cb 0x16821f5c9cb1046)) (q (w 0x1df248dc5110986 0x185432d49838c0a 0x7c20ffc1ff0c26 0x19e42f64613833e) (w 0x218456188271366 0x185636285551522 0x151a4ccc5550b39 0x268e2498ce301e2))) (q (q (w 0x1c2c4d3cb0f1145 0x12602483ac9357 0x184a587c3610915 0x184e1e485cf00a6) (w 0x2dc62e78cd50b95 0x2eee2ac86390e59 0xf025dfc4710eb1 0x143c2d3435f86be)) (q (w 0x33560e28df4992f 0x9ca1e7c3cf0bb5 0x1dc4f242738882 0x338e0778e1699af) (w 0x4aa693c06d01d9 0x9c1be4d9581ea 0x359e26c8d669beb 0x7a2713c06d03d1)))) (q (q (q (w 0x1f72722c1c5033e 0x4343ae47dd86c2 0x66e180819a9c97 0x8b61b3822d0909) (w 0x2d421c809b075d 0x187c3864e4d87b6 0x117c1eb4e4f85b2 0x38c03287fc9ca3)) (q (w 0x3bc1798bb29ca7 0x395617a83469767 0xc5a72bcbb31139 0x1bcc1f143178dea) (w 0x39663998731084e 0x396e32085bd1ba1 0x177e35b871b0bbd 0xcea69ec4eb1a79))) (q (q (w 0x16f4630433b8c82 0x1a4c2eb4c618dae 0x1b5c3208ac89cbb 0x39862de85d69cbf) (w 0x80a190c1ff0641 0x7fc54f420383fe 0x27f60ff89fc953f 0x2c6a583c1ff160d)) (q (w 0x7fc1814b1b83fe 0x2ca60ff8b288607 0x2e92592c1ff1649 0x7fc5804ba583fe) (w 0x2f660ff8bd89603 0x29da511c1ff1445 0x7fc5f94a7783fe 0x284e0ff8a1297e7))))))) (q (q (q (q (q (q (w 0x2b3a555c1ff1555 0x7fc6084acf83fe 0x2e060ff8b809823 0x2e1a003c1ff000d) (w 0x7fc5c24b8783fe 0x29ce0ff8a72970b 0x2a5fbc1ff17ed 0x7fc006400b83fe)) (q (w 0x24960ff8924801b 0x31a2612c1ff1849 0x7fc6454c6983fe 0x319e0ff8c669917) (w 0x3312613c1ff184d 0x7fc1234cc583fe 0x32560ff8c94848f 0x32625c5c1ff1715))) (q (q (w 0x7fc3c24c9983fe 0x317e0ff8c5e8f0b 0x378a697c1ff1a5d 0x7fc51c4de383fe) (w 0x220e0ff88829473 0x31fa6d1c1ff1b45 0x7fc7094c7f83fe 0x38de0ff8e369c27)) (q (w 0x672590c1ff1641 0x9c441f419d83fe 0xf8c1fd85a683ff 0x165c06e875d0322) (w 0x43c3fe4e63803a 0x7fe37881fe9ccb 0x1e82733c6bf0e4d 0x7d41714e69861a)))) (q (q (q (w 0x30609980c083eb 0x228a171c2f3147d 0x107c1e04e6b906e 0x2ba4509441f884a) (w 0xbc41904e6d84ce 0x39c61a283471cdf 0x97459283210681 0xc82738ce7104a2)) (q (w 0x39ce1a2834705ee 0x28344014e7584ce 0x39e61218b1a9cef 0x16b273dc0771779) (w 0x39f622f8bbd02ea 0x2f22646c6d71919 0xc8273fc1b50d7e 0x3a061a0834704ba))) (q (q (w 0x75a6cdc1b11b35 0x6c461d4e8380c6 0x6d46db8b249877 0xd6c02982729d0b) (w 0x9ce61d81f10cc6 0x19cc2798c3f0ad1 0xdf403681f089e7 0x27f451c833c9877)) (q (w 0xbd464c8a5e987f 0xc8451c834494bf 0x3a1e74082f905d2 0x353265eccbd1821) (w 0x3a265678d4d8656 0x316c65e86910532 0x80a745c6bb0dee 0x9d449c4e8d8656))))) (q (q (q (q (w 0x35c46084e8f8d22 0xa543488e8f035a 0x5fa6b8c6bb0532 0x377e08980a31bbe) (w 0x1a5c13a8a530e8d 0x3a463208b0094a7 0x176a66bc4eb19ad 0x12a2749c35b0c4a)) (q (w 0x13ac73d4e958716 0x3a5e2dc85ce9cf7 0x1a44747832b17c9 0x1aec6ad829b159e) (w 0x11044db4e99836a 0x3a560868e949d37 0x36fa744ce891431 0x59a6dfc6bf036a))) (q (q (w 0x13ac0954e9d818e 0x2740574e9f80ee 0x3a8e41b8c1c9d43 0x3a9612a825f0405) (w 0xc0454486970335 0x4dc1f14ea78d76 0x3aae21b873c9d53 0x197a617c52d185d)) (q (w 0xbb45678ea50c92 0x18ac38e871f0812 0xb32756c6bb0dee 0x28402842cd8652) (w 0x193c5a04051839a 0x4fc4414eaf8dae 0x3ac611483389107 0x2f22759c57b1d15)))) (q (q (q (w 0xd6c73d4bc9836a 0x30613780c09d6b 0x3ade320825f0cb5 0x227a056c24b0159) (w 0x50461f4eb98a26 0x23261fc1670283 0x58c19e841704ca 0x2360a089fd187e)) (q (w 0x4920a0ca830b99 0x220a20bc0630226 0x9744fe4883821e 0x284a61fc341068e) (w 0xbe41748ebb9472 0x79c19e4ebd987e 0xd8c7164ebf852a 0x3b0603687d89c5b))) (q (q (w 0x3b0e567823903d1 0xce2762c4170fb1 0x18ec5c78d1f041a 0x2282106c5b90e66) (w 0x16e4116435186a2 0x49231dc9c7106e 0x11442d848a1819a 0x347e1338b068b63)) (q (w 0x3b1e1c489cd0945 0x33ac31286b71cb9 0x255c6b2888a9cbb 0x18c3ec4ec9921a) (w 0x38b43ae83509d97 0x2d721a8c36306c2 0xb7c5e74ecd81de 0x24f25e7caad0a3e)))))) (q (q (q (q (q (w 0x17ea767c803144a 0x3a8c45145fb9c32 0x3a8e6ce88fc9c33 0x8cc0fac21103e9) (w 0x32dc387870b0576 0x3b4637685111376 0x32b25b3c2cf16cd 0x32b62348d4b0a26)) (q (w 0x2eba761c28d1d85 0x122a5d7c6ed05b6 0x9540124ed39c5a 0x12a430b85a69dab) (w 0x3b4e41b8ed28c2f 0x188647d862117b5 0x2f6e33985b71625 0x7140e78ecf1335))) (q (q (w 0x1b4594825503d2 0x44c53c81b301f2 0x271276bc103021e 0x3b6616d851f134e) (w 0x255476c8ed71135 0x3b6e60188b508d2 0x3345ae4edd9d9a 0x3b6c76e889b175e)) (q (w 0x44c53c4edb88d2 0x39b448e4edd821e 0x3b4276dcedb1dbf 0x218c3878d8702b6) (w 0x33ec3f98ae713a6 0x15542888b75137e 0x2a12768c6ed08d2 0xa5c14c819f019a)))) (q (q (q (w 0x3e4531808c9dc3 0x3b6c4c2408d85e6 0x127c2dd81031da2 0x17da531cc03116a) (w 0x2cc42e74edb8c8a 0x3b6c4cd85b90712 0xa6c594819f03ca 0x1a3c34386990532)) (q (w 0x29e413b813f0196 0x105c092805300da 0x22d44aa836101de 0x12046718ecd1806) (w 0x2612598ca63093e 0x215c74f880d1a96 0x3b6438780cd12aa 0x226c16d851f175e))) (q (q (w 0x298c37684691662 0x2cc6077808c94c7 0x300c45a8a631dbd 0x3b5e76b895494c7) (w 0x2c6a76fc0530789 0x1704771c64904aa 0x1c1459482fd1dcb 0x78c25985909dcf)) (q (w 0x19045818b1b0646 0x210c4cd85c11dca 0x6b44aa8103033e 0x1c140778ee7052a) (w 0x2c0c60d44b3935e 0x3b342594c1b8406 0x51410144b394c6 0x1a1c0d6875f1dca))))) (q (q (q (q (w 0x9dc7738a89052a 0x494036806314f2 0x12cc4d7870501de 0x3b5c45a44b394c6) (w 0x11a408189bf0aae 0x326c3f9849f0b76 0x3b5e288895506c2 0x26fa705c1931c15)) (q (w 0x338a773c10b0aae 0x261424f84811dae 0x3e46eb8b289daf 0x3ba603b8edd0366) (w 0x3bae2ab818d19f5 0x14442348ee9116a 0x2472774c103130a 0x16ec7748eed9716))) (q (q (w 0xa6276bced7093e 0x9dc073813f1bfe 0x249e12a892681cf 0x3b5c24f848119c5) (w 0x3b5e0858eea9bff 0x298c4d784b31bfd 0x109437785688967 0x215c25489bf0e1e)) (q (w 0x326c543861d0fe6 0x11a41b088a316da 0x281c6728edc884b 0x10946ffc9550b2a) (w 0xb6c2ca851f0206 0x13cc57c442582da 0x1bac191899b0712 0x1fcc41288570e1e)))) (q (q (q (w 0x2db464d8a870c3a 0x165423483611146 0x3ba64d7857b02da 0x10947748d9312a9) (w 0x266a212c2db0a3e 0xce44018249126a 0x326c30d87c10fe6 0x3ba6234836116da)) (q (w 0xd6c1c18c9b16bd 0x1dc2348e7b13ca 0x6147748955140e 0x109445a810b061e) (w 0x226c28f89af05b6 0x39c448e44258b2a 0x127c2dd8597084a 0x10962598a63135e))) (q (q (w 0x33141868eb11335 0x152c2a6844114a2 0x38bc64985a705aa 0x1f3c404882510ae) (w 0x186c30f861d0f82 0x228c5b68c9b150e 0x64428f846906c2 0xd6c1ed4b5f85b6)) (q (w 0x1fa425484850706 0x213c42a84411396 0x11a416d871513aa 0x33025b6c1910a3e) (w 0x112c3878a2f0ce6 0x2a1c2d38be710ae 0x326c24288090fd6 0x330616d81910a3e)))))))))) (q (q (q (q (q (w 0x2944186824b0671 0x204440387c503fe 0x110423085a710f6 0x17c40e48a509d63) (w 0x1fdc4e9882905aa 0x266c1c184a90fe6 0x17147588cc507b6 0x38f43ca8cc106b6)) (q (w 0x2db430d861f0c3a 0x33ec69d854b0aa6 0x64428f81d908d2 0x2d7c4aa807705b6) (w 0x26bc44d8425130a 0x165c24f85bb14c6 0xda466045c58966 0x187471e87950eb2))) (q (q (w 0x154c2a684690c3e 0x2df473184848f2b 0x215442b87e9101a 0x15342a987950e2a) (w 0x1e5616d851f08d2 0x1e84214805d0159 0x21ec2208eb10ee2 0x187c1ed80010eb6)) (q (w 0x1c541ad83691aee 0x274c3f18c9b180a 0x1bc41c18777106e 0x204440486730dde) (w 0x1e5448d8afb145a 0x64428f81d908d2 0x2d7c4aa807705b6 0x26bc44d8425130a)))) (q (q (q (w 0x165c24f85bb14c6 0x43408381030966 0x344c45a40018b8a 0x16ec23481910002) (w 0x12cc44d851f093e 0x22d2000c425130a 0x4776405d9aa2 0x29ea000ca63135e)) (q (w 0x15bc04e884b159e 0x35542318b570af2 0x25546ff8d92815b 0x10a62bc884a884b) (w 0x266c4218e451d9d 0x118e12a84691b9a 0x38dc259ccf10cc1 0x67c421899b0c8a))) (q (q (w 0x29e413b80e30536 0x954231806d00c6 0x255424f8acf05da 0x16c62bc85b088c7) (w 0x1c8c37c862b1096 0x232466584630e42 0x27e44c285030b8b 0x2e8c53c46f1935a)) (q (w 0x49407180f3051a 0x1f8e0a48cdc8f2b 0x29e43f188bd1095 0x9543ca806d00c6) (w 0x212a3f1c9ad159e 0x1c8439186f90c56 0x26b44fc85b10fc6 0x1bc408180ad815a))))) (q (q (q (q (w 0x16c64c289ad0a06 0x118c13a81e3052d 0x2a9c71b86610b22 0x200c1c1899b0c86) (w 0x228c3f289cb0952 0x15e42288d3d12aa 0x171429285351096 0x127c2dd81e388d2)) (q (w 0x2b605689ac8de3 0x9543f1c64b0cbd 0x29e245ecacf0e36 0x298e07180f31bbe) (w 0x15e422888bd0ba6 0x2b429285351096 0x40c2bcc9ad1d4e 0x228c3f58be70de2))) (q (q (w 0x27e4234842506c2 0x16c62d88985135a 0xc0467180f91db9 0x272c40486168de3) (w 0x1f9441b806312aa 0x266c2448a791786 0x33407180f302ea 0x152c7448e8b0646)) (q (w 0x33ec2aa89af0dee 0x1bc444d851308d2 0x1704240849f0b2a 0x1654378889b0322) (w 0x29e230bc481093e 0x38c0798b5f80c6 0x39623cace170f2a 0x107459f88090c76)))) (w 0xc446a5854f0aaa 0x2db60c8851308d2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,22655293826121612475626818430758365702357481332788),(2,1376296),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,1008886589873487968),(15,124521868339641412000743429),(16,62871669684270893469147278),(18,96768366002309),(29,130868802688602808906743815),(30,1843241),(31,999917878961578119),(34,122607224676495),(36,1035941177416278159),(40,59848285192545700758487175),(44,812120101089506725772176728081),(46,41209272806998085971763714318945370141),(48,7674750854955969683591),(68,923334691171475592),(70,7121258456903845126292),(86,614086269680284576125203693692),(94,86441664369572614550757395),(95,10404368998033204142103),(96,1072080858955935917306779172883),(97,14496718984),(98,837756402579759253),(109,15089819494550180372486),(110,19949194611137382822494212),(115,6936791010669057196179),(118,86321730224261),(124,846776247090651269),(126,139102516584605),(140,7932901679850289528979),(143,115457138711704184554004511),(152,85839452097665674579779604),(156,871548476862213607912533917727),(158,1270082716897075218),(160,103065206253218178899132452),(161,8117553784115361456276),(171,2596462903820825592755167729197129),(172,160630060596891669320068071977207424327702),(180,8117414171977157157004),(186,125359158239381),(203,10773132750418941878276),(204,8265145769249180598430),(205,9335178535359395307677),(206,9408979023550479843517),(209,2535551290943898797158613677056029),(213,1648386740299874350),(221,1099004218327867565),(223,887308094182588581),(234,109413085282471),(237,487338849888236706186831970438570788069413),(238,314474553190408551085539557407),(239,7674638255618496987271),(240,2109625641027444646753116438708246),(241,189339732089671667835841069047456493867267482245046294),(250,269902967459890680502558244892),(253,1071976571437711533),(255,124826203092717423957786683),(256,123709353427077),(257,12483674284),(260,114852675792878126175232045),(262,47499772777204547309277801134206720331259834066222507987589474079492407254892412609708064),(266,68915413343130452315144324),(270,125355601207437),(276,108203214755541699464142895),(277,86441664311034065799340054),(278,59157542118927522824365464420080042061),(279,1648378493358686257),(291,106115020087441),(297,7674633757517367353480),(313,21559702825543584095736886618978673585340791013449),(321,4686035998007800537141),(325,103065612158155590640083004),(328,124806717800596),(330,103366241058964),(335,16644571177),(341,2353017036080536666313911580565512),(350,127008023060627),(351,126035017979635242799349786),(357,86321730297989),(358,77078245219249010892857498),(362,114852675792886372512522269),(366,940873120095352198416700973101),(369,106115020169373),(371,19608465930102068645621777045601361942),(385,139100905914525),(395,115457138711701986000461855),(397,139102919237789),(400,140200686117036),(401,140204511650014),(407,76774980764684476273049742),(410,38388006895679902000398401),(413,140204511649982),(417,130305081458861),(420,80273342496835),(424,2556297605626636583206672871215691214237691234469913182214),(425,108311694327940),(426,109411205955716),(427,116008275722372),(428,124804368744580),(431,812120101569158104334538973254),(437,11953940565911115702276),(446,954875284611965060),(447,1026932878649892996),(448,1026937276964839556),(457,12027736550504854511622),(465,999917878962151559),(468,1035945575865450695),(469,963883583378350214),(470,1035941177416278150),(471,1035945575865442438),(486,604181237950603220591672991878),(487,8707894637619850805385),(497,15053020595190753755202),(499,112709740839044),(501,8376927351593283010995480424947750),(502,113809252466820),(504,135802303979684),(505,120406322233476),(506,33551602663459632861003820),(507,1148557009912430780),(513,1071983720075550921),(523,92919404068999),(524,8302021240249378193558),(526,4270766951194122470694117637802793984787652674),(527,99135754559057272326660164),(528,108203214755541699263078479),(530,9150598469993240977480),(532,9150598493086273863839),(542,571993285661066193087746924678),(549,262470492148165809933201719312),(561,23112760264848344839919481457900961298507989950486),(562,9076770979996205637767),(575,981902380739747986),(579,12544200349672429617172),(583,21270000932260853722454807573319385108),(586,990910679573102740),(590,9335115471769868869780),(594,12617996333166656798742),(597,108313439240333),(599,140204444541154),(600,604186074244249544860816998568),(601,8781614059370522738822),(603,549710667369995835210221011076),(604,8523395679932774531204),(606,1013428127551529110),(614,9408956488511255027847),(615,1121517267924459668),(618,1139547611433017559),(623,118761685418131),(628,16711950537),(633,32702504249664993012297857064014129280337540825118),(634,139104933036248),(635,139104932503709),(637,1008923427472842921),(639,103367511432038389325045791),(654,17614157418716658088526419101206233092),(659,1013430327178879133),(679,2596462901704283057712883156107296),(692,2555846082366163931527589801771038),(700,3969870242834645406209927012278235355910283332),(706,7969961827575153287318),(709,2393611563733162676467502080581652),(711,1144037465621446814),(712,130857387475110),(715,67),(721,2596462903819903255551481781420063),(728,2765538797134614650125497408635325285768290389),(733,16644751479),(735,15436906723),(738,23112760264852499306161006126142269245490083831830),(745,7221164273386064983183097988948036),(746,1121530458908966952),(749,129757741613220),(751,76473007717346079250292900),(752,140203236155558),(758,886400735498763035597200875593),(764,8412688192242479177875),(765,74357461319992925010313350),(766,14020097521897922011165),(777,3969979125050295112182113048403669411424706628),(778,314474552969101674194794111049),(779,1551071079523303155103559525657063580511897743154674671638),(780,1032478869355459468289835941907),(784,37886649000831981842614427130519666708),(785,37480722203628425615786028),(791,38388006895682650980876319),(794,1135037413527748780),(797,8458052038247732569181269674049613),(798,1648378493358686254),(799,626471412803025627315029966980),(829,51177813389013529809865595747207389204),(831,129359564235807841105625138),(878,13023824702788266934294),(879,16712122581),(881,103367511432038939215151123),(883,136905708282037),(888,5132063715691100225620424160174237),(896,74357940935341590908985522),(897,1144031963700273247),(905,63140865368410444705342629295335899156),(913,139104060407996),(914,17114800372),(915,1098984424098644125),(921,14093889002892771967038),(922,1139547059999326365),(929,140203706269886),(930,1035914782559625239),(936,118759403692165),(937,56497301374353818056886856690868830228),(938,128450951049373550557331463),(939,1121527164602957921),(940,1787965337157812228),(941,1823994134176776196),(942,1842008532686258180),(943,7748447747163028619411),(944,1139542110049312935),(945,1032480683002335215376782622780),(946,765085634516693075998571724820),(947,1121526064957112516),(948,3547445),(949,76473634987712128990462130),(950,14499618272979467206722),(951,14942340130748496445506),(953,9924825742699498405954),(954,3350799),(955,3547409),(956,32705069114394032561562431790843370025581464289321),(957,118761685688467),(958,2109625644956638050465994297081897),(959,3350805),(960,10441334576763365851202),(961,3350811),(962,140203236270257),(963,3514653),(964,3547421),(965,3383583),(966,108203214782563847118823462),(967,3547423),(968,3350817),(969,3219749),(970,41210611658986026890459824219596595350),(972,3350821),(973,1098977826827509908),(974,14093884498192089227295),(975,1783483730447679532),(976,1819512527466643500),(977,1842030525603495980),(980,314471832406338143370275766292),(983,21269757543345609902387198359876403208),(984,3383607),(985,15643410979491829563423),(986,2040009),(987,3547447),(988,126035018231867610875183154),(989,139101979844796),(990,1026900988382969956),(993,21269615559049534883946869228933873696),(994,3547457),(995,3252549),(996,3252585),(1000,3449161),(1001,117658348609669),(1002,3514697),(1003,127243944051482240049889330),(1004,900800198816596040),(1005,2040023),(1006,881448370657337257603008897060),(1007,954843394345042004),(1008,864771401797632064),(1009,1062963875161702575),(1011,19275915527383199544317861489042161672),(1012,3449173),(1014,75564874335441879278280861),(1016,38388006850642804872568861),(1018,115759369887351677789798432),(1020,2109625641027444646751467171266582),(1022,1134987379439861884),(1023,8117414159882394960005),(1024,1143994578694602878),(1025,103366958002694580072947734),(1026,963850593599782998),(1030,3514721),(1031,1035908187637710950),(1033,139100369068205),(1034,38386973832974677473402909),(1036,1032474637598514425730978979908),(1037,3449189),(1038,115759001083088888255914006),(1041,3383655),(1043,3449191),(1044,3481959),(1047,1139531116745236680),(1048,139104798285981),(1051,3416405),(1053,1843368),(1054,2576106206630961632929005114220566),(1055,124826092412252981700476978),(1056,1099008066954502308),(1057,31133566489239492302766102),(1058,127008694149255),(1059,8449581680390435315848),(1060,711654512695975969),(1061,136354073264332),(1062,125909182521477),(1064,59157542297214160414181783057531052100),(1065,41875631342212990389966762132171423900),(1069,3137889),(1070,76170776109298042581254292),(1075,123709823844559),(1076,26296571781038489540403204),(1077,871548476862200096563560718367),(1078,6641476438213530296372),(1079,140201625723056),(1084,8412584591856111484944),(1089,8191345248066774139027),(1091,81919253839900),(1100,959376132037197956),(1104,10067443733),(1105,102762421323925919114084425),(1107,118207634505758),(1117,14496882823),(1118,76472712488368409553576105),(1119,1139548160047718557),(1120,123709958062225),(1121,5111771402567281864138860839272581),(1122,125908377215123),(1123,120960709206197),(1124,15101296841),(1125,17114800309),(1126,1148555360644874430),(1127,139103590383803),(1128,8117540287063797440645),(1129,1031427681311695017),(1132,15839387824),(1139,74357424381469331744473255),(1152,972895731307405448),(1157,130857253478605),(1165,871548477895258300936702566432),(1169,129756265054383),(1170,1148541615004549255),(1171,96218609942663),(1172,9408969986663605567636),(1173,9408911464059450671280),(1174,125906229469331),(1176,8486403092793753395252),(1177,1040424433662099591),(1178,140203572125872),(1179,14093889002892771991583),(1180,77078356160941473930887326),(1182,13208332683068834390054),(1184,65969876167093161339265914265216925700),(1185,564565947841447420655591022724),(1186,9371972920119111884869),(1193,1035945575865442455),(1202,10773132750418941878293),(1210,118208171507848),(1217,255046176864326375480163336233),(1223,17114833145),(1228,871548477969045276132096270416),(1233,41875732791398606323322789417916661956),(1235,115153910974975868154822729),(1237,174245343525695838983103707213150439489609),(1241,103366958043230825345597513),(1242,103366958043227526810714191),(1243,99136972084698533870510150),(1244,314474552157368362210888507414),(1245,115457138711705835902058558),(1246,14093889002893778599967),(1247,103367511432038939215175702),(1248,63145226135999178799926349408452124740),(1249,14093889002891698135102),(1250,114852638899398225093468220),(1251,3416421),(1252,9408812373322977894598),(1253,3383639),(1254,103669226351078687398985736),(1255,2089320948503085798949074168365064),(1256,1720444885033295903),(1257,3416445),(1258,21270183520993844115684454984462073888),(1259,314474552895283167754157989920),(1260,140203706269907),(1261,959366238378991749),(1262,12617996333166656643094),(1263,1148557009039884501),(1264,7969952817076222886035),(1265,140202162692255),(1266,1013428676904665224),(1267,3383679),(1268,3137917),(1269,2596462903820604222816333502840863),(1270,118211795779765),(1271,12617964806319058239519),(1272,135802303979668),(1273,73752444949314405024301189),(1274,7969952822025367494789),(1275,1067452076055625780),(1276,16443154556),(1277,139104932896988),(1278,106115691282591),(1279,108203214782563847118823494),(1280,136903760969800),(1281,14563311688),(1282,136903761068104),(1283,14563409992),(1284,1148557009576755388),(1285,990910679573217461),(1286,2810197),(1287,19275672069133640936976286897315938316),(1288,3121473),(1289,106114684649631),(1290,2040024),(1291,274854729019115366590001463342),(1292,1148557007965880501),(1293,945889557894546085716781883423),(1294,2596462899286431431994423353262112),(1295,103669669072943054303297556),(1296,19608465930100859682899665421626540052),(1297,1148544913472061599),(1298,2941271),(1299,2892117),(1300,124522938512046053061689376),(1301,103668968123693699798007840),(1302,21270041497080665636292930020198367264),(1303,2048751176628746425861783922286597),(1304,7748727258272121498166378772488214),(1305,73752777004220180550230217),(1306,1148557009576886460),(1307,14093889002893577273409),(1308,106115355779241),(1309,119309091799092),(1310,8117540287063462060180),(1311,12953551017),(1312,123708548612232),(1313,136905774579798),(1314,130857722839121),(1315,900801844728102964),(1316,16711999701),(1317,136349441753140),(1318,139103590645948),(1319,16980549716),(1320,262470492037476332793191841836),(1321,77078097798420458015973548),(1322,136905574064343),(1323,1098997069756678216),(1324,16980549684),(1325,1098981675319402643),(1326,1098995419684708499),(1327,1148557006153883817),(1328,968384434159108228),(1329,614085362912249989045865906325),(1330,1139548159443738805),(1331,140200685994143),(1332,103367511432038389325045782),(1333,9076798003793396162710),(1334,896309245586243719),(1335,1139548159443640477),(1336,139654620700759),(1337,9335151500565008490670),(1338,68916741666347340694356100),(1339,105015844151461),(1340,136349240836228),(1341,139102986543292),(1342,14564270166),(1343,14563328072),(1344,1148555909729329329),(1345,2924885),(1346,19275915559573569796066474858350149652),(1347,3514709),(1348,1098981675319574685),(1349,103366240837765),(1350,106114214822024),(1351,1031430429688012936),(1352,14093884498193632993367),(1353,8302007728899599098006),(1354,2941285),(1355,115457138711701986202050622),(1356,139104194699440),(1357,140204444647640),(1358,130855844028613),(1359,1013428677374435525),(1360,139104060407987),(1361,869294245496037512),(1362,12953567401),(1363,139102180974761),(1364,63477573699765219608126880083576602646),(1365,139101174472878),(1366,102763306749625409194074141),(1367,83021986971678),(1368,703187724824897537175839735820),(1369,130853696282789),(1370,106114214838408),(1371,139101174366365),(1372,3121509),(1373,314474553264218049226603929629),(1374,2039897),(1375,118757793005701),(1376,972894631259349128),(1377,3449175),(1378,1135011022027219100),(1379,21270183535851542254262790756862754836),(1380,1148557009711120606),(1381,262468981064678267941168398340),(1382,1067449880321269896),(1383,139100905971886),(1384,126035239624324992524320828),(1385,106692426510490925729022012),(1386,21270183535851542438748247541600976928),(1387,106115489980583),(1388,103367843486943064869191750),(1389,995412079304810661),(1390,1139536614974136484),(1391,21270224100671354205007912149505785888),(1392,959382732328190084),(1393,115759370031484460199510096),(1394,7748766872050519959116362566647870),(1395,3514711),(1396,12953493677),(1397,102762273731957281459183645),(1398,16712106215),(1399,16712122549),(1400,940906367436973010336407584828),(1401,19608465930102068645621777045601378333),(1402,126035239624313445773123661),(1403,16980582646),(1404,12617996333166656921670),(1405,21270183535851542438757256940415844384),(1406,15973613741),(1407,103670111835338168452448288),(1408,1135037963283595468),(1409,140204578291884),(1410,130855776870576),(1411,106114684543133),(1412,871548476862227120910640980041),(1413,17115859209289541455071325853751853129),(1414,106393183441624262758826016),(1415,841834289289466077568756686868),(1416,14056833363716612849684),(1417,332153643850445937005517072049050961485844),(1418,63145226135999178799854289615189409812),(1419,15973843025),(1420,16712122597),(1421,1135037963283333292),(1422,8412616116498780954676),(1423,1040457422434017446),(1424,1040433780048076967),(1425,14610298737421724516418),(1426,106115557138606),(1427,9408830389920510238877),(1428,103915996954781),(1429,114852675792886372512718908),(1430,21270000932259644685932203904264806420),(1431,1139544861513105572),(1432,869294245227520157),(1433,3189150858733424164177580376726053472253952017),(1434,3481929),(1435,1108016365720871110),(1436,12618144956902162473030),(1437,103669668946824670403133460),(1438,9408947493956786569375),(1439,2596462895357238023783994054197280),(1440,1148557009711120574),(1441,1031448573777313925),(1442,972894631594852533),(1443,8117414156583860076691),(1444,114852675792886372512530483),(1445,2596388618048038957796489825615894),(1446,2596388616234613303355701144576022),(1447,115457138711705834291388478),(1448,63475173286816934754680979),(1449,9408947493956987871391),(1450,860283745827127432),(1451,114360551874702),(1452,1139529467276443805),(1453,9932300297),(1454,123708548391060),(1455,1116985626119446660),(1456,136905708208309),(1457,623995531359238162279860240532),(1458,954849988260298775),(1459,257274739575765329920749960475357183451153),(1460,2040033),(1461,139654687866976),(1462,20489244797062511682222961433729782482515204864140035672776733),(1463,9002984003701568995476),(1464,59156568563266547544185103954687098884),(1465,9003038032051945513128),(1466,2393611563733162676467502080507924),(1467,314463369556620914147390177311),(1468,15973589168),(1469,1026918033095172228),(1470,102763306749625409193877524),(1471,2535603290470878943056945564057636),(1472,106115624247441),(1473,841837009925958029095454613524),(1474,140200686092433),(1475,1139536063003795624),(1476,73752444949314401467441285),(1477,17114341557),(1478,7674638264415529607304),(1479,314470321470415540720478142508),(1480,2150128559605231334346751075393563),(1481,9002984002601855647877),(1482,8302003217603390636168),(1483,1121523316177813670),(1484,16711999669),(1485,136904298913973),(1486,8523409192380991725769),(1487,1144050651170005023),(1488,846786653983331405525146026057),(1490,106115557081245),(1491,9408965512753745215647),(1492,314474552120375782775898505247),(1493,16644472873),(1494,102762421305909871135719444),(1495,21270224108098389645728455261793001492),(1496,19608222563471558921442954922405707798),(1497,8412706195644597207197),(1498,9076770979996407218326),(1499,76473745668178220984991944),(1500,6896645719727638112269359454502980),(1501,945824880326280696911385862223),(1502,1013428676904648840),(1503,14647106653327127003140),(1504,103065279950113134065795094),(1505,287233222348656069942127542292),(1506,1098997068482363525),(1507,14093889002893778542623),(1508,9003042540049216643220),(1509,1139534415280054473),(1510,115457138711705835902189630),(1511,2535603292888878097688151082835997),(1512,309517654471344368206515503124),(1513,2535603289261842429467073706270749),(1514,103065206253218178899132484),(1515,139105000005820),(1516,12953551007),(1517,40546098949322193480057522933537087508),(1518,1148556458747240655),(1519,123709555400911),(1520,139650057355305),(1521,8458230324885248585012813404741700),(1522,1148557009710989502),(1523,3481957),(1524,14496743557),(1525,136904701681880),(1526,103366241058973),(1527,106115624198311),(1528,9335079442970970595496),(1529,106115489849489),(1530,4650168178185767948605416452004964240816775205),(1531,106115355779217),(1532,5030532792783977629731308381061140),(1533,130856984846512),(1534,9408947485157740609695),(1535,103366958029716727928627222),(1536,139101174407316),(1537,38690312263661193588809759),(1538,841874186793267153692955156562),(1539,130853695758417),(1540,124807187701924),(1541,1062975418758766761),(1542,9298059818841827450941),(1543,1134993975838171159),(1544,9408947485157673500831),(1545,9298185943824139460677),(1546,7896021713497137275014),(1547,106115489988671),(1548,954849990944653375),(1549,77075957791451526288629917),(1550,566272232668289785576306539889152041304137),(1551,968373436358566035),(1552,1148557008100319422),(1553,9408956492909435797708),(1554,9408979010357816631455),(1555,959366238379032733),(1556,9408979024651333779644),(1557,316950433490394291414177030221),(1558,1117015317564457119),(1559,76472712479359561232523328),(1560,7674638254518985359493),(1561,1144034165945630846),(1562,115758115495227372037423126),(1563,114852675792886372512530491),(1564,115457138711704186634248239),(1565,64080595611985658938466468),(1566,108203214755541699463929863),(1567,106115489931423),(1568,140203236393136),(1569,107598678076773038438522948),(1570,14093889002893308944478),(1571,1148544913740849353),(1572,59155777881102248614636357660047024196),(1573,108312969494662),(1574,9335165015761937146024),(1575,316951038063953033025089609801),(1576,1148555359436914878),(1577,1783486482179801134),(1578,13134604256868827963460),(1579,5111771402567281864138860839272596),(1580,1148557009576493229),(1581,140204712566957),(1582,932341890560434316),(1583,8043748802220925706372),(1584,140203236565158),(1585,981902380337037398),(1586,9408947493957323702462),(1587,1148553159809441964),(1588,1139548157161939118),(1589,1139547607808778304),(1590,556749474090244277097970156648469169831942),(1591,106393183302011025042898976),(1592,8523368657784785150088),(1593,136354073288905),(1594,9261364528668149719208),(1595,604183655912936430039030988932),(1596,68916741666347340694462600),(1597,123314344747336099095494722),(1598,4237604393010014409053639395205983208064327762),(1599,981897982156251301),(1600,1108012515215138985),(1601,1148552610657870031),(1602,21270224108098389977810386484313161760),(1603,4665484109443757495728421985124487),(1604,75264746061530661250301980),(1605,4949472509843348838667799039115412),(1606,1148548762367148230),(1607,2941239),(1608,14093889002893577404478),(1609,871548477895258300936769511453),(1610,12953534641),(1611,871548476862200095464049188896),(1612,1148557006153965749),(1613,69289680713377433653755666482873409604),(1614,126034796825896133218549828),(1615,7822288781492372094992),(1616,12953550993),(1617,13208337187768711561257),(1618,123709353525384),(1619,968391031363379333),(1620,972891882211819653),(1621,73752444949314404689027219),(1622,2576153251072574496536709065580564),(1623,21270000932261458332952081026183856148),(1624,65289669010057028514799751),(1625,118211661054084),(1626,21270224100671354684636769964616515616),(1627,115457138711705835902189662),(1628,136354877857879),(1629,140204712829133),(1630,9408965512753543741599),(1631,886400735498763035597402202185),(1633,107599010100150317097787465),(1635,1067478469435760772),(1636,107900909459610304393134148),(1637,139102986346669),(1638,99139259480963673854910532),(1639,1765480330611507246),(1640,871548476862200092715202641951),(1641,1148538315999994054),(1642,886415545135201219983943852105),(1643,123708548628649),(1644,16712106199),(1645,1013428677307343007),(1647,103366958029716727928528918),(1648,17114800357),(1649,614085967227608361769584795798),(1650,118760746164357),(1651,140204712960220),(1652,9335065929974743072916),(1653,139105000005852),(1654,1121527164602982497),(1655,118757189001256),(1657,16711950551),(1658,125908041703600),(1659,130870499888153826834022420),(1660,130872307921278477994967060),(1661,21270041497080665636292930020198055958),(1662,115759370157600644539318332),(1663,954862087519248519),(1664,139102986404013),(1665,21270183520990519459000050312175648800),(1666,2576128491667288936085707345477676),(1667,37480722203628425615786021),(1668,19608344260406572436277187413438677014),(1669,950370032092782724),(1670,4990042280206309504225034221305990),(1671,118757927223431),(1672,118757927297159),(1674,16711868597),(1675,139104932790487),(1676,2040021),(1677,2576153250166027710283027342082068),(1678,118761685319815),(1679,106114214781085),(1680,14496727175),(1681,21270142961123072312800723517537779734),(1682,118761685508244),(1683,92919269867653),(1684,1148557009912316094),(1685,19275915564526236647572706930163220500),(1686,959370086871089300),(1687,869299194305134737),(1688,106115624304815),(1689,1148539963522293935),(1690,19275996696640531701773557191911440404),(1691,102762421346446116274118676),(1692,21270041497080665636306441369171525654),(1693,2596457949944125916191783693582358),(1694,15101313225),(1695,9003002018649834406021),(1696,118758598484101),(1697,9002898420463094104198),(1698,136905708437705),(1699,139104932913353),(1700,21270224038765284928116369316135837725),(1701,106390158035979087915786269),(1702,140202632143007),(1703,21270041497080061025804663764105273366),(1704,2596440612436530886939045869641757),(1705,1013430876733325493),(1707,9076870067985174880457),(1708,1148544913740783817),(1709,1031427680908943508),(1710,114852638899398225093468189),(1711,1031423831812767891),(1712,8523368657784919343254),(1713,1067452079008948356),(1714,139101174309021),(1715,968384432145875092),(1716,8458066897759923964227587458506773),(1717,140201625632927),(1718,9335178535360133603501),(1719,9335065929974743187652),(1720,631425892784853728715590672532),(1721,16980582579),(1722,136904298381460),(1723,92918800089233),(1724,9002984002601856114836),(1725,92919873806472),(1726,118758598410373),(1727,118760477458565),(1728,871547570167862407739535269919),(1729,1121499673456427156),(1730,117110136520868),(1731,1720444885033271361),(1732,12953452607),(1733,9076798002144061571207),(1734,16980582615),(1735,118760477474949),(1736,118758598426759),(1737,123708548391062),(1738,972894627567829125),(1739,123709823844557),(1740,604183655912882370899107561620),(1741,1099004218327802025),(1742,17114800359),(1743,14093884498192760496193),(1744,96768366002311),(1745,869298093988085919),(1746,564565947730744439868826386564),(1747,118760745910407),(1748,7969952816526467080339),(1749,117111478624404),(1750,126035018231867610875183157),(1751,139101174407337),(1752,117112149426308),(1753,118209647952019),(1754,106114684674215),(1755,106114617516196),(1756,140203572125904),(1757,1071986467646464175),(1758,1013428677844263047),(1759,1040457421158785193),(1760,981901280825409620),(1761,1071983719337238694),(1762,9076798003793396162695),(1763,954849442665644116),(1764,314468809833471633322033012780),(1765,1121517267924459677),(1766,127005338443912),(1767,15839133777),(1768,1148548762367180998),(1769,140203236311206),(1770,14564368470),(1771,96218610172040),(1772,21270224108098994920349051613742800928),(1773,8458081755156015568616188358983740),(1774,959366236768223379),(1776,136903760986196),(1777,9335178535359059845294),(1778,792726454291046533),(1779,136349979156614),(1780,117111478452360),(1781,871548476862227118710610714641),(1782,74961665921338909268279441),(1783,255046176938117856474140295190),(1784,21270183535851542438757254739848855581),(1785,12618469214426132832278),(1786,954875284611965065),(1787,140204712976574),(1788,140204444647649),(1789,1121513419298078901),(1790,881448370657337264749968695332),(1792,959382182841196677),(1793,1148557009576632508),(1794,1098994319703179412),(1795,73752924623208216073109636),(1796,1067469673342738564),(1797,871548476862218111511356252177),(1798,17114800341),(1799,136903493329060),(1800,110512731136164),(1801,9408974511706863960236),(1802,1031430430090764457),(1803,74961665921338910543364244),(1804,23295414346878644500172506494099602564304660480073),(1805,69823362217059870284521639),(1806,107900356057288093106585673),(1807,9298059812248247607377),(1808,31058203380797880962463520292804677593601029873670),(1809,21270000932260551491008913864999043092),(1810,136905774579814),(1811,792726454291169413),(1812,139104194502857),(1813,21270224108096576736668427929109848149),(1814,2150158272886700121074969509773318),(1815,812120101421584155593287475268),(1816,626471413061271037147977580700),(1817,1393962652311383053320290390642009411860971540),(1818,123709823836368),(1819,8781690619463803961513),(1820,19275996696640531701773550594036367368),(1821,1040455773166313607),(1822,119687567288493311217205314),(1823,115457138711690440927273022),(1824,972894081436418245),(1825,120960574890117),(1827,963883583378350217),(1828,118761551528117),(1829,15089828501747421822980),(1830,4665484110048257434146167604781192),(1831,940873120095352198417305051181),(1832,1013428676904665284),(1833,76169743042072724611563644),(1834,139101174407344),(1835,623990696688986379089479696412),(1836,555404296048233203809773628726184908439614),(1837,140203236565190),(1838,139103590645956),(1839,140204712976606),(1840,1099008066954502340),(1842,9297875168512487489660),(1843,1031430429688086685),(1844,14905446628856175214636),(1845,126034243351507530727178313),(1846,106115020169375),(1847,1148524020670898357),(1848,140200686035113),(1849,140200685994141),(1850,140200685936797),(1851,103064726547790922779271190),(1852,9298185938879827533996),(1853,123708548612265),(1854,68917073752784910278631560),(1855,1031432078955454612),(1856,140200686092457),(1857,1035923583149596809),(1858,1031430430224982185),(1859,140204712665257),(1860,9408979010358152175775),(1861,9408979010355534749844),(1862,1148522920823586975),(1863,77078356052838589461323934),(1864,9408974511706864222412),(1865,139103590187077),(1866,103367511405016791359496199),(1867,107598678058758090038738980),(1868,631425893043243255935368765588),(1869,99139628564472732379062342),(1870,8117414155483945795731),(1871,1013420428419580052),(1872,6494042131301458346120),(1873,1148554806257565748),(1874,12483698857),(1876,1010191111469124477347149619227),(1877,9408965512753544028359),(1878,1148557006959190185),(1879,1148557008704094383),(1881,9408979012004802191508),(1882,123708548390981),(1883,1148547662855119017),(1884,9371648620262064889941),(1885,869296994207998111),(1886,139101174309023),(1887,58337681405930114399764617),(1888,7379458818094390100040),(1889,626455393059973521956687487112),(1890,60452526696382086975094856),(1891,19608222563470349995623340293432573960),(1892,7379458805995399544860),(1893,7379458818094390083656),(1894,1013420429225042077),(1895,255046176716752421241219235862),(1896,1427420576919936763504396002474807918214938646),(1897,38091680010452851256318753550251776113793724203014),(1898,96218610188421),(1899,2596440612436530886939045869920287),(1900,21104030021518613679314231677703168029),(1901,1108012517094187174),(1902,136350113390724),(1903,99136972084698533400723524),(1904,2720946836638054529768578620953894315163795524),(1905,9408974510054039716009),(1906,9408974480916780228709),(1907,103367511445549738097287199),(1909,21270041497080061025804663766386991126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e525d1c5811095 0x127c2ca8acf04aa 0x8b472c47958902 0x19cc3ae8837138e) (w 0x2cfc39880d71012 0x352c2a78555083a 0x144c2348311195a 0x16e40a0422d8322)) (q (w 0x3344cd819f0912 0x32f46b8832307e2 0x28d42a2861b0b02 0x316c75687951432) (w 0x40c289833308d2 0x43411689af0dee 0x1bc444d8617020e 0x506240849f0b2a))) (q (q (w 0x140c2898a6f1135 0x165c0a085b0883b 0x26b44fc849f0b76 0x2fec3b081ee8283) (w 0x2b3c231825500ee 0x159440e811e88c7 0x1c844d786eb023f 0x16c666584631412)) (q (w 0x1fcc4aa8eb517c5 0x2fe230bc9bf02b2 0x3340ba899b1cf6 0x15944d78d711cbe) (w 0x114445e86170a96 0x14d444d884b030a 0x16c428185390a4a 0xc3c08583330b82)))) (q (q (q (w 0x11a473b88a28b63 0x16ec2d889848c2f 0x22d44d689f9093e 0x2c3c10645b18282) (w 0x8d409d863d017a 0x28644d78937062e 0x226c180818d061e 0x31ec3c1876f1072)) (q (w 0x5c40b7886b0846 0x20dc4e3880710c6 0x143c28287c50f1e 0x272c57385030a26) (w 0x26fc67d87fb0fe6 0xc3c2d88557031a 0x11a40a088b50216 0x26b424f85bb0b2e))) (q (q (w 0x4ee6d7891c817b 0x600080bd135a 0x176420882551875 0xa541488e7f1652) (w 0x6d435f8ecd01de 0x8fc11d81e8817b 0xcac53c874700da 0x335c4aa4141882e)) (q (w 0x12a4027899b0712 0x18c4e581ed1266 0x3cc6028a790fca 0x11a424080bd10ba) (w 0x8364968705036a 0x1afc14d829110a5 0x83211dc705036a 0x127c2dd89910666))))) (q (q (q (q (w 0x1b453c4317930a 0xf022d8c417024a 0x10ac2798e2d07fe 0x1c5433986ef0bda) (w 0x128c16d83890e1e 0x215c499899b0712 0x18c4e58823166a 0x1fac543851f175e)) (q (w 0x301444d8a790fca 0x16c406680ef01e6 0x43445a8425125a 0xc5c081810b020e) (w 0x16ec2cb8469130a 0xc5e4c881b5093e 0x13c4425836f1791 0x5046a085890b02))) (q (q (w 0x2ca44968ce31dba 0xa6c34b8691052a 0x5060da86bf01de 0x8ee0da823b0529) (w 0x7c418682490671 0x1c54202821314a2 0x1e2442b8ab105aa 0x1fbc54380630f8a)) (q (w 0x3340798c0514f2 0x34ec67d85530476 0x50444d82db0322 0x6d424f8481125a) (w 0x3bac45a85950666 0x3b444d784690a22 0xc361ad87628283 0x101409e85530f01)))) (q (q (q (w 0x574649870f0e2a 0x1e2440488571562 0x388c3f78837150e 0x64411d80cd180a) (w 0x41c671889b05b6 0x14440a081030216 0x120419983170b2a 0x127c2dd859708d2)) (q (w 0x22d209ec0011322 0x39c44d78c031cda 0x2fb209ec13d123a 0x1a5c67541418602) (w 0x6d428186bf0536 0x3b74056423b9322 0x20dc749848a862f 0x22d42b289bf0fe6))) (q (q (w 0x8ec06680f3062e 0x26b40da84690a06 0xa44597423b9322 0x10ae0da86bf062f) (w 0x200c4cd44f39322 0x22d44e58933084a 0x29e42b287e500c6 0x3340798b750912)) (q (w 0x6d4234823b09e6 0x8ee4c8892d135a 0x212c29a86311541 0xa6c74c85770ada) (w 0x34ca279c1b50d7e 0x73449281e91d86 0x282438e8acf0c62 0x18c637b81b50d7e)))))) (q (q (q (q (q (w 0x281c226839907bd 0x14d45e1884b12aa 0x266c31885030a4a 0x3cc53c80631266) (w 0x8ec4d784f3019a 0x6d424f85bb0666 0x26444968595135a 0x385451c8e548477)) (q (w 0x26b44c8823b123a 0x234c31982028477 0xe0c0288acf1816 0x1f9403189cb0952) (w 0x3cc2448a791dba 0x11364968469019a 0x152c2aa8e99135d 0x36bc48e819119f6))) (q (q (w 0x144c6a788b5089a 0x16ec23481411136 0x8ec4c281b5093e 0x5fa11dc9ad1322) (w 0x14476183a9086a 0xea656781cd0142 0x212a226c23902fd 0x14d42d4863394c6)) (q (w 0xa5c34b87210a4a 0x18c499812d0752 0x364c2d880f314f2 0x6d40a0892d0d7e) (w 0x16a656e82028753 0x17c456785b711a6 0x12840f681c5039a 0x202449985a11336)))) (q (q (q (w 0x1f9441b80631046 0x334079848914f2 0x24b423481910856 0x40c1d489850a26) (w 0x6d40a0889b093e 0x16c6207837c8857 0x28e46048add1b45 0x10ac48e82f51c2a)) (q (w 0x26b411d810b116a 0x44c881b5027a 0x1962000c49f0b76 0x7b41d784110be6) (w 0x117c5ee8381009a 0x3a7c3e98e7b19ae 0x4f62e0870500ee 0x8ee03b8a6d19ad))) (q (q (w 0x17ce079842b94f2 0x26bc09e878181c6 0x22d424f84810fe2 0x2554766889b084a) (w 0x4f62618985098a 0x364c061823b0235 0x109403b84c1093e 0x130c4c284c512aa)) (q (w 0xebc2088db88477 0x117c5ee8381009a 0x1c1474f8e7b19ae 0x283425647958b82) (w 0xd6c1c1854b091a 0x11a473d8cd71cfa 0x1e54246c0cd00ee 0x127c24087f1135e))))) (q (q (q (q (w 0x3b3444d851f0216 0x22ec55a481d8b82 0x207448e80c314f2 0x127c2dd823b0366) (w 0x109445a80770982 0x130c4c284c512aa 0x274c5a482b08187 0xce43df87c10f62)) (q (w 0x92416d830f030a 0x7b40f8891d038a 0x30c4c881b5151e 0x1dc24f85bb0a3e) (w 0x42c4aa8ecd1136 0x130c4c28425116a 0x375c56740c3898a 0x1ec603b82950477))) (q (q (w 0x130c4c289550f02 0x1e0606189ad098a 0xe0421a83e90b25 0x39ec66b845f0b5a) (w 0x1efc29a83808f7f 0x127c39487bf9cf6 0xe0240ec1b30b82 0x26bc429ce7b1d5a)) (q (w 0x17043c081b3103a 0x26b44aa84c10902 0x130c4c284250186 0x17cc3d84781898a) (w 0x1e044c881b5125a 0x26144aa80c3135a 0x600084c3098a 0xea476e80f3062d)))) (q (q (q (w 0x30e4c881b5093e 0x30c45a810b023d 0xea2061cdaf123a 0x1a3449c411f9dba) (w 0x3a3c14b82ed0bbe 0x14d41be8925023e 0x3cc53c80630c62 0x120406189af09e6)) (q (w 0x24b40da849f0b76 0x16a2061cdaf1322 0x8dc56788d31812 0x1dc08fc1ed03e2) (w 0x3b746c84317836a 0x3cc6be43a994f2 0x38b21d4c92d0752 0xea402e44f3820e))) (q (q (w 0x30c4c284f10a26 0x12040a0889b062e 0x6d424f85bb08d2 0x26b433386a11322) (w 0x255202ec6a90d4a 0x264402e84c5062e 0x435286a9135a 0x1764d3870e8003)) (q (w 0xd02061c2771d81 0x2da400043a993fa 0x3c0368dd68b53 0x17428888af082e) (w 0xa5459482cf08d2 0x3bc35a829b04ee 0x1c3c4f48d868bbf 0x252c48685110aaa))))))) (q (q (q (q (q (q (w 0xa5416782f30bbe 0x177e60186ed01de 0x25fc441854b1d8d 0x1a6402e8edb0a06) (w 0x2ca402981e50d1e 0x39c092875f059e 0x105c007810f027e 0x6cc0778469115e)) (q (w 0x144462745f386c2 0x1bb436785f30c63 0x64c57d45f39806 0x39c6bb82cf10e2) (w 0x2cc408187d9121a 0x14442aa8ed1082e 0x6cc2f988a91296 0x16a43768c030bbe))) (q (q (w 0x177e00080ef0d9e 0x17ce14d86910dc1 0x1e0607786a18d6a 0x1c944c447b18002) (w 0x1b82435c6b5103b 0x173c2dc88d39c4a 0x228c3f58be7124b 0x11a41b0886b0a22)) (q (w 0x1c944ac49378d6a 0x1ec40cf8937134f 0x16a400086b50bbe 0x244c1678c3e8bbf) (w 0x22bc28f8ed900ba 0x1bb423486311122 0x30c09247b19806 0x2a32061c29b082e)))) (q (q (q (w 0x38c07987d900c6 0x3afa49bc6b50186 0x35dc092887116ce 0x21c41468c3e90e3) (w 0x243449b81ad13fa 0x40c083810d045a 0x22a428985551da2 0x300c3d8888b1296)) (q (w 0x1b3c00085970dda 0xb3c1f886e0845b 0x234a3d8c6b500ba 0x65c00a83c50712) (w 0x173c1f1861f0f32 0x19cc37785cb1986 0x1ad42cb81d90f62 0x228c3f58be70002))) (q (q (w 0x326c3e78e2f08d2 0x24920cbc3610a22 0x1fac5f38197033e 0xd8440e85111146) (w 0x269c00086b508d2 0x435a85df045a 0x18c3fe41978b52 0x9dc6eb822d80da)) (q (w 0x1ad414a829b1652 0x4c43445df81de 0x11a44218d2b1d8e 0x2bb44ce47b18d9e) (w 0x177c0cf87b1103b 0x255c35a85970aaa 0x5544c385c11826 0x80c13a8a888bbf))))) (q (q (q (q (w 0x1c944d847b19652 0x177e35a85df10e3 0x11a42aa89b31039 0x228c3f289cb10e2) (w 0x261c2ef889d0a26 0x11a42d4819712ae 0x22c20cbc0010d6a 0x17ca2d4c7bd021e)) (q (w 0x3bc35a897d036a 0x40c0da80c28bbf 0x18c4768894d1152 0x3bc35a8c030bbe) (w 0x33844c440c38d9e 0x232c4ca45df92fa 0x2da40618781036a 0x1a82061c1970002))) (q (q (w 0x343c45845f3836a 0x1ef44ca80631806 0x207670485d88f03 0x1e04373868d1c0d) (w 0x1ad424084ed1bf2 0x18c4392899491a7 0x249635a894d12fa 0x2c4c4898e851811)) (q (w 0x1bb4448851f175e 0x144592890c926f 0xe0c6048baf00c6 0x222c3ec88a90206) (w 0x18c476887a91626 0x1bb460189370a22 0x267a49bc6cf08d2 0x18c49981ed19aa)))) (q (q (q (w 0x2f6c67089591002 0x144424487e51046 0x234c492893710d6 0x1a8406680e301e6) (w 0x30c36786b508d2 0x4a2061c001032e 0x16a645884170b52 0x300c2d480e30f01)) (q (w 0x1ad42768df9132a 0x30c0da81b3124a 0xa52061c1970002 0x21c22d4c0ef1652) (w 0x2da44c385130f52 0x1ff4499899d0712 0x22742f980cd01e6 0x7c40f682370b52))) (q (q (w 0x264c0da892d045a 0x1ad40cb80c312ae 0x1d6471e40c38002 0x2be41ae8363020e) (w 0x20dc57384871006 0xe242f888251056 0x1ff40198933133a 0x17cc28980cd01e6)) (q (w 0x8dc4c385a9113a 0x7c40f68b69038a 0x264c0da892d045a 0x19a435286a912ae) (w 0x165c23480c30cca 0xf946d240c38002 0x31e402781d6832f 0x38440f6829b046e)))))) (q (q (q (q (q (w 0x1b4c34884ef00ee 0x30a1b1c6b51a8a 0xa6a061c0010f6a 0x8ea332c6b51ae6) (w 0x2bdc1f88a150246 0x1534279423b8cca 0x26cc4da88030782 0x11a43678e950712)) (q (w 0x174c5418bb889e7 0x4c28e45d38d52 0x2be41e288a3083e 0x207c4e587d5150e) (w 0x173c083810d102e 0x16e41c48d2b1086 0x107e1b086a908d2 0x14763548cc90b9d))) (q (q (w 0x30a332c6cf1aa1 0x228a350c00115ee 0x1e062898d4b144e 0x245c44a8b6912fe) (w 0x165c234841f1c4a 0xbd400086d3033e 0x21ae06189f10602 0x1d72469ca051429)) (q (w 0x28b406b80d10722 0x144c0c88cad16da 0x256444588d30aaa 0xc04435894f121a) (w 0x1b4436989f105ea 0x165c23486a10d86 0x1aa400080c30476 0x24341d488a88d43)))) (q (q (q (w 0x252c2898cad0cca 0xd02435c9591116 0x279c48b87310612 0x19cc3f28cad0aaa) (w 0x122c712889512fe 0x11a41b08d2b150a 0x21ac36986c30d52 0xa345b48af70da2)) (q (w 0x1aa435080cd01de 0x8ec0d6819f08d2 0x28b211dc0010186 0x25f42aa81910a26) (w 0xc0448a889316d2 0x265423489f105ea 0x1b4c4c583890da2 0x22c443c8914851b))) (q (q (w 0x28b43328191031e 0x2da44be85550a26 0xe2414680ef1126 0x1b4436989951316) (w 0x8ec4a686cf15ee 0x8ee061800108d2 0x18fa08fc1b5023d 0x47c036806306b2)) (q (w 0x120411d81b5125a 0x1ed406180010d6a 0x1b476540c38002 0x455e80c28477) (w 0x30e0e281ec8003 0x32fa146c6a91a69 0x18dc58b463f944a 0x1a861c48cbf0782))))) (q (q (q (q (w 0x1b92435c3010ba5 0xbc70448798da6 0x1b82492c5dd0bb2 0x1ad42f989250d1a) (w 0x249414d45f3836a 0x1fe2499c68d0d22 0x2bda3fcc3910396 0x6b410149378da6)) (q (w 0x269e14c829504ea 0x33844d849b59652 0x29b65b488f8944b 0x12bc0eb4a859206) (w 0x2a260f681f1046e 0x240c20f84af11f9 0x74449e88fc9543 0x2a260f68a89038a))) (q (q (w 0x14c039886d0555 0x2a840cf8a8890db 0x208c31889071206 0x165c23488a30fca) (w 0x4352851110da 0x21b434286e090db 0x2a1431889070da2 0x447d88f31206)) (q (w 0x284c10d834690db 0x24c44e68802950b 0x30a498c8f311fa 0x11a44218ecf033e) (w 0x443689048187 0x18c4670890690db 0x23cc4828b6911f2 0x21b6000890310da)))) (q (q (q (w 0x7ba4e6cbd50909 0x28544814215842a 0x21b41d880011476 0x71402981ec90db) (w 0x210c7678931033e 0x23cc23488fb163a 0x2da4481493191fa 0x24c2550c0011513)) (q (w 0x4481886d126e 0x228c7178c7a9563 0x1fdc3ae8837166a 0x26cc76380150fe6) (w 0x2b763678469083e 0x2b74587c93711f9 0x15545588107021a 0x23e4481886d0b2e))) (q (q (w 0x2c7447988fb1542 0x1c944834aa18002 0x240c43686af1542 0x448187b50002) (w 0x1d9c0db85b09543 0x27ec58c868d165e 0x1704357870513ee 0x1ed424089030b63)) (q (w 0x443689031542 0x1aa4624848490db 0x240c55e886c9543 0x192c5fd40018002) (w 0x18ac75282031096 0x1c8439186fb0df2 0x3a52436c45f154e 0x283623488a3141a)))))))) (q (q (q (q (q (q (q (w 0xf1a329c6530e8d 0x2ff46084747966a 0xfde31683f6954f 0x2b9c414886315c9) (w 0x158c31c84a30fee 0x11a470c4563871e 0x114445e4ab18b72 0x30743848c9c9627)) (q (w 0x1a9423485b91562 0x386c2fb470986c2 0x266c3208c831ba2 0x26bc24f89550e12) (w 0x2c5e34286810e96 0x147c0858bc10909 0x226c1ad8383116a 0x3b3473d8cd7084a))) (q (q (w 0xec435286cf08d2 0x1afc4c88b171663 0x7dc7724b178d9e 0x6b47714b498b52) (w 0x26440778b49136a 0x1a8430d89cc9693 0x1f9441183610b72 0x11a445187eb166a)) (q (w 0x17840e7832c8d43 0xc8c5b1857b04ea 0x190436b89290e7e 0x374c2208ccc865b) (w 0x29e430d81d10cb2 0x33407980e30e26 0x1a844cd8641065a 0x1fac5438b3510ae)))) (q (q (q (w 0x226c28f82db1146 0x11a44c883611692 0xccc35287050d9e 0xca475281f0865b) (w 0xd6445a8063174e 0x249408580f30d26 0x2f4106885d1266 0x120419681b5125a)) (q (w 0x26bc38283330d9e 0x25540008b170e96 0x2f64c28b31130a 0x123409e81b30f29) (w 0x1a9424f84811322 0x3b3444d851f0982 0x10aa09ec4c512aa 0x4f40da892d109a))) (q (q (w 0x255421288b50216 0x1d2c4d780bd098a 0x2f64c286cf0002 0x20dc4518e851321) (w 0x159408589bf0fe6 0x28fc73689af116a 0x11a459889551ce2 0xb8c44d851f0d9e)) (q (w 0x335c22f8a9e827b 0x13144aa820d9cf6 0x24744c2813d0982 0x140c0f140bd817a) (w 0xbfc231413d8b8a 0x1fcc41b8bb903c7 0x4f445a8565137e 0x3872171c6a908d2))))) (q (q (q (q (w 0x22d405685790a06 0xd8417181030216 0x27e436784690d52 0x18c1ac42ff935a) (w 0x24b408f8b2f00da 0xc8c4cd432d836a 0x56430b842b8a96 0x286418781850a06)) (q (w 0x1b3c09e81e3116a 0x66c44d832d1322 0x1494319413d8dee 0x22d42bd80ad1d66) (w 0x66c09e81030216 0xbfc4d786f71d5a 0x26b44fc832d1322 0x5d42e9419b92aa))) (q (q (w 0x22d408581e310da 0xcb4212835b1322 0x66c1d884691cf6 0x66e4d689f9130a) (w 0x1efa0f1c7d31b1d 0xcb421281e310a6 0x130426289551cf6 0x261424f84810336)) (q (w 0x26b409d89ad13f2 0xdbc2ed40bd817a 0x39c44d7419b8c4e 0xbfe3a78749123a) (w 0x26fa231c0ef10d5 0x1f944e586170856 0x2e8a215c4691146 0x1664279448d8b12)))) (q (q (q (w 0x1234511899b15ba 0x10ac0858107116a 0x1f943f589cb166a 0x11a41b088a3141a) (w 0x15e626185970d9e 0x19242ccc2550cc1 0x316c18d87b118e6 0x7bc11e87428637)) (q (w 0xbb45678ea50c92 0x24c3ae45c59ae2 0x108c1b3844b07c6 0x5c4242859f026e) (w 0x1e3c41b880702de 0x1fec3f989cb061e 0x152c24689bf116a 0x33406880d70b8a))) (q (q (w 0x130c2cb86cf08d2 0x1bdc20e8ead0666 0x6444aa80770d52 0x31a4194817c8847) (w 0x15141c184fd00a2 0x3a242548edd14f2 0x22d44e580f301c6 0x152c2ab87e50b8a)) (q (w 0x12042118b750912 0x130c2ca86cf08d2 0x1bdc20e8ead0666 0x255403b89910d52) (w 0xca475240519136 0x7143a181ef0847 0x16e44ff85f10c6e 0x128463783da8897)))))) (q (q (q (q (q (w 0x208c404844b0706 0x5d424487e5106e 0x288c74480cd1336 0x42c45a848d1d16) (w 0xc6c44d819100a2 0x1aa42bc895500ee 0x1b3c234832d1322 0x316c75689f90986)) (q (w 0x1d344d786f7083a 0x405e82ff135a 0x112e27c854482eb 0xbfc4d681750275) (w 0x261a05ec001017a 0x5d63a5813b96d2 0x285436884ed1311 0x30a0bac17515de))) (q (q (w 0xe244c98c131dbe 0x255c40187f7166a 0x48c6eb40c388d2 0x3b840cf8acf0536) (w 0x1aa41b085b9083e 0x13b4348897f12fa 0x2bdc19684c1140a 0x2bb42cb8469142a)) (q (w 0x2f40ba80bd0d6a 0x147c44841758002 0x1a94393897d0d42 0x25fc4c389130be6) (w 0x120450284ed09de 0x2bbc34886b515da 0xbfe3678a150982 0x2f220fc3611399)))) (q (q (q (w 0x31aa17fc17505fe 0x5d417f84a19b5e 0x43456e42ff817a 0x264c6098545820e) (w 0x1ed42f989570186 0x155426185970902 0x1d2435a8aed133a 0x15e605e82ff0002)) (q (w 0x1a822e9c74f10e1 0x25644ca85130d4a 0x1b447128c891362 0x17cc26186b515de) (w 0x174c36784810f6a 0x2f400085790d6a 0x1d34250457985fe 0x118c75c86a08ba7))) (q (q (w 0x25644ca89450d52 0x11a457b88cb1c4a 0x12043da85f30986 0xbfc2bc85d30d9e) (w 0x198205ec001017a 0x1d2453642ff9d36 0x1b2c38444639206 0x1b446ce86e111fa)) (q (w 0x23cc2628ce111f6 0x240c231890709d2 0xbdc3248b1a8af3 0x2ac451d45d3974a) (w 0x285447e88fb0d96 0x14446ce8ce10dc2 0x1b442bc88f90986 0x44828463120e))))) (q (q (q (q (w 0x29b2231c0bd1206 0x240c4c789070e9a 0x15e605e84630002 0x23cc4988b1d0a89) (w 0x155447d88fd11e2 0x28542608a8911f2 0x263c48386af15da 0x13bc05e890308c6)) (q (w 0x151605e8903142a 0x189433183d10ecd 0x285434685450b62 0x15e447782670dc2) (w 0x240c23186af0902 0x20dc5fa40bd817a 0x11a440188430fe6 0x16e41b084c50d5a))) (q (q (w 0x122c13f85ce87a3 0x1ab441b89c70f72 0x118e15980bc84ff 0xeba2a2c1131cc9) (w 0xf861ee83e1085a 0x20022bcc7b91049 0x26ca2d8c113021e 0x11a458546338c7e)) (q (w 0xd8450f89b28c7f 0x8dc0eb470988d2 0x2cd44db81248f2b 0x200c5e187f7019a) (w 0x13ca3d8c38908d2 0x1f943f589cb166a 0x59e0b9816689e7 0xf4430b87070b95)))) (q (q (q (w 0x271c35685b906c2 0x5ce23488030fe6 0x367a421c4631239 0x2642426c9c513d2) (w 0x1da414385c704e6 0x9b43f787e5107e 0x364556851f179e 0x284c542889b0446)) (q (w 0xd1c16786ad1a3e 0x1144723427384ce 0x266c6e68e370cc2 0x218c15887370bd6) (w 0x1fcc57387b70f72 0x7dc12189bf0ff6 0x1594198826d0216 0x26bc3768273116a))) (q (q (w 0x1ab4234849f14e2 0xc241a382c10762 0x266a139c267068a 0x36428f8eb71786) (w 0x22d444d82230216 0x9cc5338e750642 0x99c3568347068a 0x18c63a4863084e7)) (q (w 0x2e9408582e71135 0xd1c1a283250b76 0x26bc53388b50aae 0x9cc4c285110c62) (w 0x9ce13386ad093e 0x25544c28a070419 0x1edc6c482b085cf 0x9b408589bf0ff6))))))) (q (q (q (q (q (q (w 0x299c45a85570b76 0x7141738283135e 0x9cc4aa8077156a 0xd12139c49f04ce) (w 0x9cc05e486b8482 0x301a139c843135a 0x2a44385859d0c6e 0x210e3a486ed0aaa)) (q (w 0xb9a436c2b31239 0x9ce13984c3098a 0x14c450487196d2 0x1d62146c28d1c72) (w 0x14740838e3d0352 0x16e40b9863f1986 0x2f9c3678a0d06c2 0x11a428888a30fd6))) (q (q (w 0x2a4425789208a3b 0x2bb434287570c6e 0x1f944f3851d122e 0x165c05e84691146) (w 0x243443889130a22 0x12be23182730f6a 0x1b8436886311241 0x243425789150d62)) (q (w 0x118c48982730f6a 0x118c48f44af90e2 0x2da44bf44af895e 0x147c16f8e3290e3) (w 0xbdc73c8ba49143 0x2244478c345068e 0x2284448493181b2 0x1704133893111e2)))) (q (q (q (w 0xd8423486ed1143 0x36744c448f184da 0x21c43678b6911e2 0x14c3f348f191a6) (w 0x13b46ba812d019a 0xe241b086ad08d2 0x23c436581730206 0xd84356828c8fcf)) (q (w 0x1a8438388a0851b 0x40c3f3826d051a 0x11a41b0838902e6 0x23c42dc86cb0d5a) (w 0xa3650a827282e7 0x12bc05e8173140e 0x155c534417384e6 0x267c53388b30e8a))) (q (q (w 0x22865d283468fcf 0x1c4c309861b1b9d 0x227c06c82df0cf6 0x1d5c6ce86451142) (w 0x1b8434286cf0fce 0xd8413388431c4a 0x2cd44e587ef0ed2 0x2a1c42b87eb17ce)) (q (w 0x1f944f388371012 0x11a435685111146 0x5cc13984af017a 0x19ec28e80bc8cf7) (w 0x38aa28ec1730b2e 0x256233dc5110e92 0x1d5c31b867b1b3a 0x1ed44a78aed0d0a))))) (q (q (q (q (w 0x201c42f88428cf7 0x1bb441f87b9109e 0x222c2e983468fcf 0x155c0858b7501b2) (w 0x1f9c4ac8a671152 0x1ab4234826704da 0x16e436585110b82 0x2f40b987b50cf6)) (q (w 0x5ce13984af0a3a 0x39e228ecdcf0c25 0x1b4c2fd461383ee 0x19ee5b4897c8bf7) (w 0x1fdc02984410e8d 0x1d1e4f781ef0cc2 0x1da42ec819f050d 0xb7c5e787ef0c36))) (q (q (w 0x1d1c45747e7955a 0x22845838243047a 0x99c06c8891068a 0x67c59d89ee8e8f) (w 0xd1c6db88af059e 0x9b435688a1160e 0x210c3f388909087 0x25fc13683890e8e)) (q (w 0x99c356846916d2 0x1a345768a15140e 0x2daa3a3c6b10dc2 0x19ec67087470dda) (w 0x1f9e3da894c8e8f 0x36444985d31d01 0x299c458810b1786 0x99c35689951316)))) (q (q (q (w 0x48422087b08ba7 0x90c0f7810b0cc2 0x2c1c1a2823d1172 0x7c23d8c2671142) (w 0xa1c43f819f00e6 0x1fbc27987690892 0x227c06c8aeb05be 0x33844cf826d0f62)) (q (w 0x2f435684690ba6 0x2854288826702e6 0x2652279c273095e 0x174e5768d9d0d62) (w 0x33843d8c7b512b1 0xa0c2e984f30fce 0x9cc25780bd0e8e 0x2d6a0b9c59702e6))) (q (q (w 0x1c2476380c3019a 0x255c1b085c108d2 0x88c339851c8187 0xd1418489fd0e6e) (w 0x2cd45f38c0f187e 0x1f943f58b7513ce 0x227406c8aeb0a26 0x1d5c31b86451142)) (q (w 0x30c4ce8aed0d0a 0x1554363846904ce 0xd843568b69130e 0x7ba061c7b512ae) (w 0xd1411e824305fe 0x1fdc44e8b351142 0x26741c489b3102a 0x30c4c986b115da)))))) (q (q (q (q (q (w 0x2da44c3855504ce 0x2f423487b512ae 0x30e0b98273095e 0x1b3c6ce86a11339) (w 0x144c3da89570d5a 0x2da44c38e75113a 0x26c43688b191326 0x5cc13984af0186)) (q (w 0x130414640c3817a 0x541e240c38186 0xe0c1ad8a20802b 0x149429a884a82e7) (w 0x3a1c5cf88b484e7 0x212a146c91d1d7a 0x2f2c2d78cdb0a4a 0xa3217fc955140e))) (q (q (w 0x2f2a257c0c308c6 0x13ce4c28955140e 0x36428ecd651135 0x122c1b082e68ba7) (w 0x26fc3f988370ba6 0x118c48e8e8714e2 0x30c05e86ad08d2 0x15bc42545d3895e)) (q (w 0x18b410146a199b6 0x1d1e08588b48e13 0x1f9e231891d1d7a 0x14722e9c0c30ba6) (w 0x26fc3f9883715d6 0x2dd228ec46914e2 0x226c06c85130b76 0x118c48e851d1cea)))) (q (q (q (w 0x30c05e86ad093e 0x1232257c5d3095e 0xc2c73445d39c52 0x193c1958b408617) (w 0x1f9c25748438dae 0xbfc4c244af8186 0x1f9e1ad8e5c85ff 0x1a82478c0d91135)) (q (w 0x255450382ff09e6 0x94453942ff930a 0x122a279cab705f6 0x13cc44d80d90fce) (w 0x264435b86ad08d2 0x1fcc41b80bd095e 0x3af445a810b137e 0xa3448e8e8714e2))) (q (q (w 0x346a257c0c308c6 0x12bc281853911e2 0x3a1c45a89af0216 0x118c48e828d1d7a) (w 0x30c05e86ad130a 0xc0c7528922895f 0x3a9446c42ef85de 0xbbe31282ef119e)) (q (w 0xc0e45a810b0a39 0xbec4d78c3f0aaa 0x155c2c544f39cea 0x144c75e88b50a3b) (w 0x16ec279889b01b2 0x127c2578463123a 0x30e06180bd0d5a 0x21c2257c6f31c59))))) (q (q (q (q (w 0x271c55044f395da 0xf443f986eb106e 0xd8436584691006 0x1bac55043d18b72) (w 0x9fe41b89c704fe 0x14e66fc8aed12fd 0x2b222c5c0d9113d 0x2be465f854b0c6e)) (q (w 0xd8413f87f3104a 0x1b3c35784690b72 0x25f2350c3890da2 0x1bae3688df91632) (w 0xbbc29685411865 0xd8413f452d99d6 0x3594449427f8b72 0x12bc24246f3922a))) (q (q (w 0x36c2f58c7b0f72 0xc740e58ae50ac6 0x9b436786ad16ee 0x20a43f988370aaa) (w 0x2b6457388630fee 0x34e069838908d2 0x30ba257c8bf1149 0x3af44fd82ef0a82)) (q (w 0x2dd428189fa85df 0xbbc257810b01a6 0x1a2c2aa85970d5a 0x1fcc13f86f31632) (w 0x2f440a86cf15b2 0xbbe35784690712 0xb3c0cf80d3050d 0x3af45eb8b2f1102)))) (q (q (q (w 0x1a2c34682ef1112 0x1da413f86f31632 0x205456c87fb0fe6 0x165c35686af08d2) (w 0xe2405e826d0d9e 0xbbe0c5859e81a7 0x20dc575852d113d 0x3af445c89ef0fe6)) (q (w 0x2c6434586d11242 0x39d448a44af88d2 0x3af445c452d932a 0xf44350810b1242) (w 0x36428e43d18d5e 0x3af444988b10a26 0x12bc1e889150a5a 0x2f4356838901a6))) (q (q (w 0x359444a40d38d9e 0x129c3f9883715d6 0x3af43a288b30aae 0x2f423480d3122e) (w 0x34e36786af15da 0x1fcc41b8aeb1d91 0x22a40858557094e 0x11a43da890d1d7a)) (q (w 0x34c257c6cf0e0a 0x30476940d3817a 0x158c3fd87f30a16 0xc744f78bc30ff2) (w 0x3af406c88af0216 0x1ab42348b691122 0xe243678597017a 0x142e5b489128183))))))))) (q (q (q (q (q (q (q (q (w 0x30606988d30182 0x34c0608d650a15 0x34c3578aed10e2 0xf443758b6a8183) (w 0x267a1e8c8d30d5e 0x34c06083d10a72 0x30605e86af15da 0x22fa069c7b511b5)) (q (w 0xad406943d18d16 0xf4458c40d38182 0x9fc15a888511c6 0x11a440a8ad90fe6) (w 0x9fe1c486c70d5e 0x9fc15a8b6911c1 0x1752069c0c101a6 0x34c06086af056a))) (q (q (w 0x34c15a88d681a7 0x112402c40d38182 0x1b445f088ec80b3 0x34c13d80c115ee) (w 0x1cfc21d8be481a7 0x28ec50a427f8dee 0x2e1a21dc2f507a3 0x142e27a8a3b1632)) (q (w 0x1a2c5eb8c4d07a1 0x34c060843b0a16 0x2cd441487788877 0x16e43f987f7138e) (w 0x23ec58e8ad90d52 0xec423488d511f2 0x2c743be450b8712 0x35d2296c3b111f6)))) (q (q (q (w 0x17044fb45398206 0x235447e85030a5a 0x1c144f8871f0e42 0x2bdc369868b0d5e) (w 0x142c29c8ece8a5b 0x1d9a285c46911f6 0x12c62e089f70962 0x241c47e81c70a16)) (q (w 0x14b417c82f511aa 0x1c1457b868d0da6 0x1df447e450b8d5e 0x313447d8b1d11aa) (w 0x1c842818bd70762 0x2bdc369868b0d5e 0x23ec35486208a5b 0x235447e81c70962))) (q (q (w 0x1b4c29682f905ea 0x142c0668af70d1a 0x30435787050876 0x23ba060c98f01a6) (w 0x34c060843b98d6 0x34e1a58e2c8183 0x1cda258c6cb0bd9 0x217c25385ef055e)) (q (w 0x36b2157c7f3104a 0x14b44a8450b8d5a 0x1aa44c687b5036a 0x360c1f880cd0912) (w 0x140c17a88370d22 0x1b0c28588ff14ca 0x1a2c23486110c1e 0x18442348555055e))))) (q (q (q (q (w 0x26a4361860f0c1a 0xabe36989970da2 0x2bdc1578b691301 0x1642060c0c11232) (w 0x18b419042af8c86 0x22540c381588a5b 0x22cc3a28ab7063a 0x181c4728ebd04ce)) (q (w 0x155450a84ef129e 0x14e636986c31c4a 0x70a2a0c4ef11b5 0x12bc2a045d585f2) (w 0x14e43008603142a 0x28ea257caf70182 0x28542a084af0942 0x30429c86010c06))) (q (q (w 0x180446944af95ee 0x1b4c06084af10e2 0x1abc5db44af95ee 0x262c2a0c7b50a73) (w 0x17b6369868d0902 0x181427785391299 0x14e22f7ca150d1a 0x23ea307c8e309de)) (q (w 0x1bcc1c484a1102a 0x13bc368894d132a 0x183c2778539142a 0x12042f68a150bde) (w 0x12bc57b868d0182 0x281c1d885388bdb 0x12bc2f6867b142a 0x12be57b868d0902)))) (q (q (q (w 0x17b630087b51219 0x12042f685411229 0x1b4c48b868d0182 0x28d2060caf7095e) (w 0x1982257cdf70a5a 0x212c6398c950c86 0x6fc6b686f90df6 0x18942eb85d906de)) (q (w 0x1eea2a0c5bd0d6e 0xc40df837d05f2 0x1adc31285d70bb2 0xad447441bf8b7a) (w 0x3042f7c0c30bdb 0x18465c389028c1f 0x170406080c30c1e 0x1886289889a8c1f))) (q (q (w 0x1502350c03d1309 0x26444aa80c304f6 0x1506060899b0c1e 0x80a361c0ef1801) (w 0xd1c11c8813119e 0x38c2375c2f50682 0x189435b85d706de 0x150448182f50d86)) (q (w 0x26442de848112aa 0x1654060899b0c1e 0xec413d81be8a83 0x1bac48146c38902) (w 0x264406185410d86 0x1a84060899b0c1e 0x150606080c311d2 0x492076c06f01d9)))))) (q (q (q (q (q (w 0x3af4181460f80ca 0x1ca406082b511d2 0xb9c41d43038aaa 0xc0e0608303130a) (w 0x19046fb852d0cb5 0xc0c296c9af0f0a 0x2642181c0c11336 0xec44748607037e)) (q (w 0x36dc67c87fa837f 0xb3c55589bf01b2 0x2adc1a3810b1136 0x3af41468267116a) (w 0x9ec356826d037e 0x14b436380c10902 0x3044cd85410606 0x36bc3758b86837f))) (q (q (w 0xc0e6f6887a851b 0x14b61ba81bd0bb9 0x3040df828d1205 0x150651f88e8837f) (w 0xdbc63f844f0cc5 0x17642eb86f9192a 0x1bce35b8b2e8d87 0x1b0a3a2ca3903dd)) (q (w 0x1adc5eb88cf0d26 0x193c2fb46c38c4a 0x28e459081ea8c9f 0x3044d081be8ef3) (w 0x17be4d085ee837f 0x1b0c4d080c30c22 0x1b0c4c8461192aa 0x36bc48147b98c06)))) (q (q (q (w 0x226c354851315e6 0x1b0c2ab8ab71322 0x22d44aa82e704ce 0x18443dc88e91d7a) (w 0x3044aa81bf0d96 0xbd42f7890285cf 0xd122f7c0c105ce 0x189432d86118486)) (q (w 0x1ee63018991192a 0x28e403b8db50e89 0x17bc4aa87b911d2 0xb9c55582e9037e) (w 0xad42a042e78182 0x1df22f7c0c10a83 0x17041b08bf10a06 0x26423bec60503b2))) (q (q (w 0x2642375c77d0dd6 0x23a405e8601065a 0x17bc52c89030dd6 0x3044d082e7037e) (w 0x1bae41d89848bdf 0xd144c882431531 0x30c51c877d8c02 0xbd45558bab11d2)) (q (w 0xb9c0df85ef05d2 0x3aba0dfc0c11342 0xb9e55582f90642 0x2aaa2f7c6b71321) (w 0x32523dcc65b0c8a 0x6fc48e47bb919e 0xe5c15740c18182 0x80c590864e837f))))) (q (q (q (q (w 0xadc06042af8dae 0x193e1948202872f 0x355a12dc25b1719 0xca474647e78c86) (w 0xe5e1cb8004902b 0x2e82442c22714a1 0x40c18148bf8d96 0x235e3578e028607)) (q (w 0x2e7246dc0f11b8d 0x1b5426a48e189a6 0x238e268890089ab 0x2b2a296c6bf0a59) (w 0x161c61248e5869e 0xb7635382dc91df 0x32fa06ec59701b9 0x1b145dd48f18d96))) (q (q (w 0x248e5948c1a9203 0x185a498c6cf1d29 0x13ac1064617898a 0x20f60c6883c841b) (w 0xf324dbc6a51bb5 0x1aa415543cd8d82 0x27363638a1a8557 0x32b21f5c6cb07d5)) (q (w 0x1a4452949e98986 0x27de3538bce93df 0x24ca31fc4c30c7d 0x4343fc49338d02) (w 0x158e36285628ff3 0x55a4fdc7491bb1 0x1b2c68441578dda 0x28363678ed6940b)))) (q (q (q (w 0x39620edc60103b5 0xfbc5314a19869a 0x28860c18b329437 0xd423dfc4eb0f7d) (w 0xc0452d434b8696 0x180447843518d76 0xcb635b832c91e3 0x220a4c1c3611305)) (q (w 0x311450c488381c2 0x286e0778a1a9433 0x14e251cc3611759 0x31a229ccb190d1a) (w 0x29bc4454a3b8652 0x27a2529c5030a26 0x25344458a638d52 0x262c531889494cb))) (q (q (w 0x1d346a44a6392fe 0x29a6234897d1126 0x1c8439186fb0e11 0x113c32586608e13) (w 0x29b615980c08e47 0x232c3d843d187a2 0x13dc5324a7387a2 0x47c496823a94cb)) (q (w 0x234c06087b514ca 0x8ee1cb83d114e6 0x2c3a1e8cc5508c5 0xf4406086010566) (w 0x1aa451c87eb17ce 0x2996060846906c2 0x120429c82b311f5 0x8ec53283b10182))))))) (q (q (q (q (q (q (w 0x389457b4a65872e 0x3044d484630c02 0x24dc5314a73932a 0x188c2e8819f0282) (w 0x1db4419863d03e6 0xee4339859d0a1e 0x311451b8733070a 0x15543a68ad91c7e)) (q (w 0x1aa41b086c70e0a 0x20243f58be713ce 0x3041888601106e 0x28e43f289cb0b2e) (w 0x24dc4bf414188d2 0x17cc53986010282 0xf4446584810762 0x1aa451c87eb17ce))) (q (q (w 0x506060846906c2 0x29a20f9c9371315 0x5040f9838909ee 0x12041d885f314e6) (w 0x29945b480c11196 0x50655e83970476 0x1d0a0f9c56f0851 0x8ee323886f0846)) (q (w 0xf4606082b31205 0x5cc73d44238282 0xf7a0b9c46919ae 0xa7c474442980ca) (w 0x15be060833309ef 0x159445a46238282 0x29c44d78173084a 0x249c53c41738762)))) (q (q (q (w 0xc0407c8a5b134e 0x27a444d80ef146f 0x188c03b8173130a 0x26bc21186bb0182) (w 0x13da0b9c6a90282 0x108c0b98991062e 0x5ce06083330282 0x279c37889cd1169)) (q (w 0x27a43f2889b1396 0xcb44c886a91472 0x120424f82b711d2 0x5cc4aa842308d2) (w 0x26bc4c280c10e9a 0x16644d346f18282 0x2c4c3218a1b0b33 0x14940f9884b08a2))) (q (q (w 0x266c45a80ad0a6a 0x180417181030216 0x1c14196899106c2 0x2b64d080c30d76) (w 0x5cc4aa86f11076 0x108c0a089af14e2 0x2b3c1668c6882e7 0x210c51d8df683e7)) (q (w 0x249c0f942cd8dee 0x212c3488a7909fa 0x3a2465e80e301e6 0x123403b85c50476) (w 0x316c37b810b116a 0x8ee47481f39d5a 0xcb44cd86011321 0xb3608588b5059a))))) (q (q (q (q (w 0x30419981f30c45 0x5044aa81730846 0x214c0f18e7a83e7 0x261417f8a0705c7) (w 0x127c18d832d00a2 0x255435d89a10902 0x188c0b9842303e6 0x10aa0f9c1410182)) (q (w 0x4f44c88985083a 0x7cc16685bb065a 0x5cc37b86230186 0x127c06084230d76) (w 0x1baa0b9c1411342 0x7ce0a081730986 0x25540f9820d1309 0x5040b984c50986))) (q (q (w 0x39ec0f187be8283 0x7ce18b82e282e7 0xb8e26184c51295 0x15ba17fc7b5072e) (w 0xbfe17f89850986 0xe244048e6b1315 0x130c2348a2d0b42 0x1aec1768b72872f)) (q (w 0x162419586528847 0x37dc11e8c608adf 0x188e33485f08b8b 0x78217fc83b05fd) (w 0x23ca0f0c1c70c0a 0x241a329c88b01b2 0x113419746eb8b16 0x11364c78958865f)))) (q (q (q (w 0x14e4587860111f5 0x29b447f80bd11e6 0x2af417f84810f6a 0xdd403383528de3) (w 0x47e73f8d5f023e 0x6cc0cb895314e9 0x1dc18b812b06c6 0x1cca18bc4ef1a8e)) (q (w 0x201c59f89e70bd2 0x294c4458d4b0322 0x2bdc4a7868b1062 0x3043a68469126e) (w 0x1d3400083110aaa 0xc5c4a58951089a 0xbfc13d8481093e 0x3043788141019a))) (q (q (w 0x6442898396862f 0x224c300800086c7 0x15541b18897112a 0x5d2000c6c70e9a) (w 0x2604279897d0c02 0x24dc57b88310002 0xec42f9827b0d5e 0x232c2f98a730902)) (q (w 0x30417f86f10902 0x2af45b483170762 0xcac2e987428003 0x41e841758c92) (w 0x8ec18d8050862f 0x2614060833303b2 0x25544d0811f0d76 0x33417f83170002)))))) (q (q (q (q (q (w 0x1aec51b40518282 0x1d741b38a188477 0x20dc4f3810d090a 0x20244038b3f19f6) (w 0x3446a581910a26 0xc4411d889b01ae 0x29c43a6855500ee 0x26443548051135e)) (q (w 0x5040668469023e 0x261417f80c11276 0x14618b800112aa 0x2d7a08fcacf134d) (w 0xc0411d835101f2 0x8ec3c0889a8477 0x334234832d1322 0x261417f80c10282))) (q (q (w 0x4536890300a2 0x10ac19689908477 0x1bdc166841d0b76 0x29b4481823b135e) (w 0x268417f80c3093e 0x1460288001130a 0x109450381f302e5 0x5ce196859512aa)) (q (w 0x5cc4d78a710159 0xbfc24f848100a2 0x4f2056c001062e 0x127c0b980ad059a) (w 0xbfc06180c10902 0xc5c35d80511342 0x2d744aa40518002 0x14426184c5130a)))) (q (q (q (w 0x50406682ff0002 0xf2c203837c8003 0x2b607789b480a3 0x38da060c6bb023d) (w 0x7f43228dcd1c8e 0x4f60318352823f 0x12520a0c47716a1 0x3ec0b54173805a)) (q (w 0x87c0e140fb810a 0x212a0f9c1eb004a 0x80a11dc5290a76 0x3a45a342398472) (w 0xb361748c9481d3 0x3702173c2e7095d 0x341a942ff89f2 0xc5e1bd83770016))) (q (q (w 0x28c44a0842718a5 0x270a18dc6c7094a 0xc6c51884a70466 0x1b1c554431b8d8e) (w 0x272c4f3831a86a3 0x157c23784a68637 0xd9e23886e286c7 0x35ba1bbc06d16bd)) (q (w 0x1c006835706a6 0x219c417845b0016 0x138429888c90b6a 0xe5e35b884086f7) (w 0xd141a3823d1555 0x125c0258db08797 0x1c8c11d43d18256 0x1f4c02583d103ae))))) (q (q (q (q (w 0x7ba1e8c6b90256 0x23a413380770796 0xacc15a841d923a 0x109655e84c712aa) (w 0x31a470081f70381 0xa6421186970d3a 0x13ec17a86c3052a 0xf440f744238d72)) (q (w 0x1dc0ba82551b9a 0x30648188e90182 0x3044aa8423053d 0x108c48e874d135e) (w 0x127c48189551496 0x131c26085950002 0x3062608a15084a 0x21b40bace870bd9))) (q (q (w 0x1c6c522859e87a3 0x24ac2c644238a06 0x10963a185290e36 0x255421183890db9) (w 0x155411d841d0c96 0x1dc55a441d9336 0x19cc43187368857 0xe242528a0515ce)) (q (w 0x18dc11f842b12aa 0x14040628496847f 0x31635c86f908ea 0x11361748c950689) (w 0x125c0f780e50279 0x19fa09ec4931a7e 0x16e430086330e56 0x119c67589910d56)))) (q (q (q (w 0x1294573813d0d2a 0x107421589550712 0x1ae4555844d047a 0x764085826d0666) (w 0x99c55b889b030e 0x26bc2aa899b0bda 0x22d406083d114e2 0x17b209ec5ed147e)) (q (w 0x4f609e841d9d7a 0x1c6c21680c51095 0x196c3308e3716f2 0x165424f858f0bda) (w 0xba464a82fb05f2 0x23a2062caab0c8a 0x9ec0628ebd1756 0xf4409e85ed147e))) (q (q (w 0x196c31281f2818b 0x1d3448e413d9642 0xf4406282fb935e 0xf460e383ea818b) (w 0x3541b28057003d 0x1d7404081a70132 0x4cc1f18b910eea 0x11141af401f826e)) (q (w 0x264200fc01f00af 0x2b9431c801f1532 0x89c4d0893b047e 0x1fdc4148b351396) (w 0x5c40b78ae710c6 0xe2425287fb0f1e 0x2adc44d81870aaa 0xac40e5877d04ce)))))))) (q (q (q (q (q (w 0x42c25287fb0f6e 0x1554555826d063a 0x4501838904ce 0x22d42f68267068e) (w 0x191409e85ec803f 0xbe41748aab192a 0x7c2a0899b04f6 0x5d420e8a71135e)) (q (w 0x7e43680c50182 0x1662040c0f713e1 0x204564842f01ee 0x2661948d6a8103) (w 0x30a45eb8c4d04fd 0x1bdc64c8a5f05ea 0x126c2728cc6818b 0x35607b8a0b13b6))) (q (q (w 0x1a3c3488ce713be 0x1ae424f8b41084a 0x2b3c32482ed1d4a 0x389c66341759206) (w 0x126c06a84e50512 0x249a11fc0f71416 0x11dc4ed8a7900c6 0x1ae44ef823f0d3a)) (q (w 0xcb41768ea5159e 0x337c4aa423f9206 0x22f4403844f1396 0x61c2ab823b0846) (w 0xbb475280fd1136 0x8f4324810b047e 0x165445a84f702ea 0x35211fc903159e)))) (q (q (q (w 0xabc2f0871b0d32 0x8fc4cd85c5126a 0x2b3c7528175047a 0x316c2ca86b905da) (w 0x20206ac4f71206 0x240c61486470d72 0x30406284f701aa 0x3002040c01f1206)) (q (w 0x7e419840c181ee 0x30417d40c583ee 0x7c481808101ab 0x8ec04c82028103) (w 0x316c2468e891a9a 0x20400f89031976 0x7e00f890301aa 0x20617c83210339))) (q (q (w 0x1b4404083f70641 0x35615a80048133 0xba40bacc951425 0x346400f419d85f2) (w 0x942ea871e803f 0x125211fc1f303d6 0x15b419142898822 0xba60e3893c855f)) (q (w 0x173a194c5891a99 0x69630381a506ca 0x2612196caab0e11 0x248200fc37b003e) (w 0xe942ff435f8566 0x7a0e9c65103a6 0x235c17f401f9a32 0x204694827f1412))))) (q (q (q (q (w 0x259c52786d10132 0x6760ce8bd88133 0x71c41487b31156 0x23744b0838905d2) (w 0x44af809912d6 0x251c4b38937003e 0x237213fc001003e 0x243c000801f056e)) (q (w 0x9fe00f800104fe 0x22ac0e2810b1bdd 0x15542508ebd047e 0x2bdc4b0896b0d16) (w 0xccc1338aed0132 0x293c4b3827f098e 0x44a3895f12ba 0x1c944b54099803e))) (q (q (w 0x293c04c890f0e9a 0x400f895d12ce 0x400f89668133 0x14e404c8b69047f) (w 0x7e000801f12ce 0x8fa04ccb6912cd 0x193a00fc01f0f6a 0x10a211fcd6b0652)) (q (w 0x884010427f89ca 0xd3c25140218166 0x17c09240b3869a 0x2cc1b38e4a85ff) (w 0xca64e188be8167 0xca2129c07304a5 0x265a194c9cb13ce 0x333a1a6c60d11e2)))) (q (q (q (w 0x23c449e876d0462 0x5c1b5434f869a 0x175a00bc3c70782 0xd421b5c40b080e) (w 0x2c9a1a8c9cb13ce 0xe443ad43a588ea 0x116400343f78f42 0x13c1d54411889e)) (q (w 0x255220ec5f50bee 0x2eaa211c985098e 0x12212c0051a32 0x34644744429856e) (w 0x1134060829e889b 0x1cc2060cd19084a 0x150a212c6f5062a 0x58c20485ab09fa))) (q (w 0x10420b5c0b702d6 0xd8462a441199a6 0x11c63218b36889b 0xd4a250c6870969) (w 0x4a39952 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,1376296),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,1008886589873487968),(10,812120101089475198925517660165),(11,54504919585414888494128214616442478662),(15,16979599447),(16,62871669742819887648219278),(18,96768366002309),(29,130868802688602808906743815),(30,1843241),(31,999917878961578119),(34,122607224676495),(36,1035941177416278159),(40,954878033323925636),(43,812120101569198641129231818822),(44,812120101421584147895967621137),(46,174245343525695836867151463478174633500732),(48,7674750854955969683591),(64,1148557009710751933),(68,923334691171475592),(70,7121258456903845126292),(76,15101231188),(86,1098977826559041693),(89,1012738319646873103806698283012),(94,6235476935654773530676),(95,10404368998033204142103),(96,16980287656),(97,74959636293042663672438869),(98,139650795937950),(105,262470492295739760873408970758),(106,1376309),(109,15089819494550180372486),(110,1918587496001439842308),(115,6936791010669057196179),(116,8117526762517597233299),(118,110511455912069),(124,846776247090651269),(125,8117526762517462917253),(126,139102516584605),(140,7932901679850289528979),(143,69823362217059868673933481),(152,85839452097665674579779604),(156,871548476862213607912533917727),(157,138555176222816),(158,626469599487903020087214702761),(160,64381867651527906635710611),(161,8117553784115361456276),(171,316951038063939522226207498313),(172,160630060596891669320068071977207424327702),(179,66497967581804913314947220),(180,8117414171977157157004),(181,41875083675052245073436103541651505288),(185,8117540287062857785477),(186,106115355738271),(203,68916741666350639430566020),(204,8265145769249180598430),(205,125907840344228),(206,16980123807),(209,2535551290943898797158613677056029),(210,107598678045244540498288645),(213,1648386740299874350),(221,1099004218327867565),(223,127007486189734),(233,9076838540037728886919),(234,109413085282471),(237,59489605696771159777096836939048624165),(238,314474553190408551085539557407),(239,7674638255618496987271),(240,255042247670922662602304987158),(241,972895180477939845),(249,8744783610621226983590),(250,269902967459890680502558244892),(253,1071976571437711533),(255,124826203092717423957786683),(256,123709353427077),(257,12483674284),(260,114852675792878126175232045),(262,15101141161),(266,8412526038464355958916),(270,125355601207437),(276,108203214755541699464142895),(277,86441664311034065799340054),(278,1135000024628928636),(279,1648378493358686257),(284,105015844151468),(285,1139547059999383758),(287,140201625485471),(291,106115020087441),(297,936844941103194257),(301,936844940431990920),(313,1139547060267884750),(319,959381083329708167),(321,4686035998007800537141),(324,8744747601617900642452),(325,103065612158155590640083004),(326,16980123829),(328,124806717800596),(330,103366241058964),(335,16644571177),(341,257522056942897136030431387656),(343,1148555359436939483),(350,127008023060627),(351,126035017979635242799349786),(357,86321730297989),(358,139101174472881),(362,114852675792886372512522269),(366,114852675792889671047356461),(369,1008916273667170389),(371,1148557009576845505),(372,13208332683068834390057),(375,871539107576435633693464453137),(381,1144050657679908961),(383,82473305383047),(385,74961665921338909133037584),(389,1819512527936544812),(390,1032501537083552653159231561788),(395,1031444175731146949),(397,562167740377441488140241453561688577196036),(400,140200686117036),(401,140204511650014),(404,8376952117345392167870998744997950),(406,1139544860908855470),(407,76774980764686125540491406),(410,38388006895679902000398401),(413,140204511649982),(417,130305081458861),(420,80273342496835),(421,312048047561845286035970809474571681425499417196249094),(422,13208904643520984965193),(423,487322567291501352247799435107966036549698),(424,1022577162761848156671816744982),(425,108311694327940),(426,109411205955716),(427,116008275722372),(428,124804368744580),(431,139650862661685),(433,103367843581520306378563606),(435,12618104422856315822099),(437,1099004218328096973),(443,136350784438409),(445,16980386005),(446,954875284611965060),(447,1026932878649892996),(448,1026937276964839556),(457,12027736550504854511622),(459,1139540463600836772),(465,999917878962151559),(466,9408830389920711565469),(468,106115489955999),(469,963883583378350214),(470,1035941177416278150),(471,1035945575865442438),(485,139101174366375),(486,66498779337646440900370566),(487,8707894637619850805385),(488,1022569908321500267456127115305),(496,69521204585161854402232454),(497,15053020595190753755202),(499,112709740839044),(501,1022569908321500267456127115302),(502,113809252466820),(504,135802303979684),(505,120406322233476),(506,33551602663459632861003820),(507,17614360247762339142214889415664353284),(513,1071983720075550921),(520,77076990962261284754079877),(523,92919404068999),(524,8302021240249378193558),(526,74357719596934553090506952),(527,19275996696640531701791573239889805385),(528,108203214755541699263078479),(529,1117015866312695895),(530,14093889002893308837947),(532,1376321),(533,110513871986854),(541,1139547607807819828),(542,571993285661066193087746924678),(549,8265145769249046364316),(550,107598678072269438676803657),(561,6235476935654773530689),(562,9076770979996205637767),(568,1108012517295775942),(575,981902380739747986),(579,12544200349672429617172),(582,1148554259388268703),(583,21270000932260853722454807573319385108),(586,990910679573102740),(590,9335115471769868869780),(592,9076901588234093125830),(593,65289669010057028581867654),(594,12617996333166656798742),(597,108313439240333),(600,108202919607636519910301769),(601,8781614059370522738822),(603,549710667369995835210221011076),(604,8523395679932774531204),(606,1013428127551529110),(614,9408956488511255027847),(615,1121517267924459668),(618,139104932864215),(623,118761685418131),(628,16711950537),(634,139104933036248),(635,16644571304),(637,1008923427472842921),(639,103367511432038389325045791),(645,126035018231857714398117941),(654,2393611564639857041178473961611284),(659,1013430327178879133),(662,1031448572972146821),(668,1139547610292060360),(674,1134994527406293116),(679,2596462901704283057712883156107296),(689,314468205850222213968555532350),(692,2555846082366163931527589801771038),(695,9408965512752537133215),(700,108505593847455487841943602),(706,7969961827575153287318),(709,9371648620261259255829),(712,130857387475110),(715,67),(721,2596462903819903255551481781420063),(724,99517480599709),(728,1144001726661034110),(733,16644751479),(735,15436906723),(749,129757741613220),(751,1121519460974100576),(758,16644374581),(759,139104865919076),(761,9187509989583680348329),(764,8412688192242479177875),(765,75264155684703896891342982),(766,14020097521897922011165),(775,110510986133639),(776,131404592971951),(777,1135032463242166447),(778,314474552969101674194794111049),(779,31133566511758590756855830),(780,1032478869355459468289835941907),(784,1116978476005171285),(785,108203214814089044510162982),(791,38388006895682650980876319),(792,4686035998007800537161),(794,1135037413527748780),(797,8458052038247732569181269674049613),(798,1648378493358686254),(799,255046177048825345263880806473),(809,7379508363184359145493),(818,316941969902780279295687516189),(829,136904499298400),(848,16643784745),(865,1139536613296578748),(879,16712122581),(883,136905708282037),(885,9371756723147742289941),(889,139103590695076),(896,74357940935341590908985522),(897,1144031963700273247),(905,63140865368410444705342629295335899156),(914,17114800372),(915,1098984424098644125),(922,1139547059999326365),(929,140203706269886),(930,869296994006646920),(931,136350045757463),(936,118759403692165),(937,56497301374353818056886856690868830228),(938,128450951049373550557331463),(939,1121527164602957921),(940,1787965337157812228),(941,1823994134176776196),(942,1842008532686258180),(943,7748447747163028619411),(944,1139542110049312935),(945,1032480683002335215376782622780),(946,765085634516693075998571724820),(947,1121526064957112516),(948,3547445),(949,76473634987712128990462130),(950,14499618272979467206722),(951,14942340130748496445506),(953,9924825742699498405954),(955,3547409),(956,8523265059048020844708),(957,118761685688467),(959,3350805),(961,3350811),(962,140203236270257),(963,3514653),(964,3547421),(965,3383583),(966,108203214782563847118823462),(967,3547423),(968,3350817),(969,3219749),(970,126455716831366),(972,3350821),(973,1098977826827509908),(974,14093884498192089227295),(975,1783483730447679532),(976,1819512527466643500),(977,1842030525603495980),(980,314471832406338143370275766292),(983,21269757543345609902387198359876403208),(984,139654687866952),(986,2040009),(987,3547447),(988,9335115477815639122096),(989,1139536612759666865),(990,1026900988382969956),(993,21269615559049534883946869228933873696),(994,3547457),(995,3252549),(996,3252585),(1000,3449161),(1001,117658348609669),(1002,3514697),(1003,127243944051482240049889330),(1004,900800198816596040),(1005,2040023),(1006,881448370657337257603008897060),(1007,954843394345042004),(1008,864771401797632064),(1009,1062963875161702575),(1011,1108012517094449353),(1012,3449173),(1014,75564874335441879278280861),(1016,38388006850642804872568861),(1018,115759369887351677789798432),(1020,31435871735624144177840135),(1022,1134987379439861884),(1023,8117414159882394960005),(1024,1143994578694602878),(1025,103366958002694580072947734),(1026,963850593599782998),(1030,3514721),(1031,1035908187637710950),(1033,139100369068205),(1034,140200551743647),(1036,1032474637598514425730978979908),(1037,3449189),(1038,604183958513321706073128992900),(1041,3383655),(1043,3449191),(1044,3481959),(1048,139104798285981),(1051,3416405),(1053,1843368),(1054,314466089676631058707153936406),(1055,124826092412252981700476978),(1056,1099008066954502308),(1058,127008694149255),(1059,8449581680390435315848),(1060,711654512695975969),(1061,136354073264332),(1062,314474553190431071833931915324),(1064,59157542297214160414181783057531052100),(1069,3137889),(1070,76170776109298042581254292),(1075,123709823844559),(1076,26296571781038489540403204),(1077,106114684674191),(1078,16644571189),(1079,140201625723056),(1080,136904633532512),(1084,136905574113496),(1089,999920074226901139),(1090,433311053604868139712348897324),(1091,81919253839900),(1100,959376132037197956),(1104,106114684666013),(1105,102762421323925919114084425),(1107,118207634505758),(1117,14496882823),(1119,103366958029716727928602697),(1120,123709958062225),(1121,5111771402567281864138860839272581),(1122,125908377215123),(1123,120960709206197),(1124,15101296841),(1126,1148555360644874430),(1127,139103590383803),(1128,8117540287063797440645),(1129,16710893640),(1132,15839387824),(1133,86321663098964),(1136,1040455223679312073),(1137,118211795378312),(1138,32039670540121858879045636),(1139,74357424381469331744473255),(1143,1148557007630278815),(1144,13208364209366677250121),(1152,115457138711704185628008527),(1157,130857253478605),(1165,871548477895258300936702566432),(1169,9408654724793481027741),(1170,73752924623208216073109653),(1172,9408969986663605567636),(1174,125906229469331),(1176,12617969311018801242119),(1177,9113723013288842141860),(1179,16980582631),(1180,77078356160941473930887326),(1182,13208332683068834390054),(1185,564565947841447420655591022724),(1186,9371972920119111884869),(1202,10773132750418941878293),(1210,118208171507848),(1217,31133566511758590756855849),(1228,871548477969045276132096270416),(1233,41875732791398606323322789417916661956),(1235,9002857884217687482516),(1237,174245343525695838983103707213150439489609),(1241,103366958043230825345597513),(1242,9002826355171669549204),(1243,1032480683002357733374919475260),(1244,314474552157368362210888507414),(1245,115457138711705835902058558),(1246,14093889002893778599967),(1247,103367511432038939215175702),(1248,63145226135999178799926349408452124740),(1250,114852638899398225093468220),(1251,3416421),(1252,9408812373322977894598),(1253,3383639),(1255,2089320948503085798949074168365064),(1256,1720444885033295903),(1257,3416445),(1258,21270183520993844115684454984462073888),(1259,314474552895283167754157989920),(1260,140203706269907),(1262,12617996333166656643094),(1264,7969952817076222886035),(1265,140202162692255),(1266,1013428676904665224),(1267,3383679),(1269,2596462903820604222816333502840863),(1270,118211795779765),(1271,9408839381174900383916),(1272,135802303979668),(1273,73752444949314405024301189),(1274,7969952822025367494789),(1275,309521886043736398337828888605),(1276,16443154556),(1277,2576175540340953888138649257287712),(1278,106115691282591),(1279,108203214782563847118823494),(1280,136903760969800),(1281,14563311688),(1282,2231322579063310946033274303594518),(1283,14563409992),(1284,1148557009576755388),(1285,990910679573217461),(1286,316941969902780279295687794719),(1287,19275672069133640936976286897315938316),(1288,3121473),(1289,106114684649631),(1290,2040024),(1291,274854729019115366590001463342),(1294,2596462899286431431994423353262112),(1295,103669669072943054303297556),(1296,389300641935232441916208542080267184160785),(1297,1148544913472061599),(1298,1135044010663985276),(1299,2892117),(1300,124522938512046053061689376),(1301,103668968123693699798007840),(1302,21270041497080665636292930020198367264),(1303,2048751176628746425861783922286597),(1304,7748727258272121498166378772488214),(1305,73752777004220180550230217),(1306,1148557009576886460),(1308,102762421305909871135760404),(1310,8117540287063462060180),(1311,12953551017),(1312,123708548612232),(1313,136905774579798),(1315,900801844728102964),(1316,16711999701),(1317,136349441753140),(1318,139103590645948),(1319,16980549716),(1320,262470492037476332793191841836),(1322,136905574064343),(1323,1098997069756678216),(1324,16980549684),(1325,1098981675319402643),(1326,1098995419684708499),(1328,968384434159108228),(1331,140200685994143),(1333,9076798003793396162710),(1335,1139548159443640477),(1336,139654620700759),(1338,68916741666347340694356100),(1339,105015844151461),(1340,136349240836228),(1341,139102986543292),(1342,14564270166),(1343,14563328072),(1344,1148555909729329329),(1345,2924885),(1347,3514709),(1349,103366240837765),(1350,106114214822024),(1351,1031430429688012936),(1352,14093884498193632993367),(1353,8302007728899599098006),(1354,2941285),(1355,115457138711701986202050622),(1357,140204444647640),(1358,130855844028613),(1359,1013428677374435525),(1361,869294245496037512),(1362,12953567401),(1363,1148553159809269919),(1365,139101174472878),(1366,102763306749625409194074141),(1367,83021986971678),(1369,130853696282789),(1371,139101174366365),(1372,3121509),(1373,314474553264218049226603929629),(1374,2039897),(1375,118757793005701),(1376,972894631259349128),(1377,3449175),(1378,1135011022027219100),(1379,21270183535851542254262790756862754836),(1380,1148557009711120606),(1382,1067449880321269896),(1383,139100905971886),(1384,126035239624324992524320828),(1385,106692426510490925729022012),(1386,21270183535851542438748247541600976928),(1387,106115489980583),(1389,995412079304810661),(1391,21270224100671354205007912149505785888),(1392,959382732328190084),(1393,115759370031484460199510096),(1394,7748766872050519959116362566647870),(1395,3514711),(1396,12953493677),(1397,102762273731957281459183645),(1398,16712106215),(1399,16712122549),(1400,940906367436973010336407584828),(1402,126035239624313445773123661),(1403,16980582646),(1404,12617996333166656921670),(1405,21270183535851542438757256940415844384),(1406,15973613741),(1407,103670111835338168452448288),(1408,1135037963283595468),(1409,140204578291884),(1410,130855776870576),(1411,106114684543133),(1412,871548476862227120910640980041),(1414,106393183441624262758826016),(1416,14056833363716612849684),(1418,63145226135999178799854289615189409812),(1420,16712122597),(1421,1135037963283333292),(1423,1040457422434017446),(1425,14610298737421724516418),(1426,106115557138606),(1428,103915996954781),(1429,114852675792886372512718908),(1430,21270000932259644685932203904264806420),(1434,3481929),(1436,12618144956902162473030),(1438,9408947493956786569375),(1439,2596462895357238023783994054197280),(1441,1031448573777313925),(1442,972894631594852533),(1445,2596388618048038957796489825615894),(1446,2596388616234613303355701144576022),(1447,115457138711705834291388478),(1448,63475173286816934754680979),(1449,9408947493956987871391),(1450,860283745827127432),(1451,114360551874702),(1452,1139529467276443805),(1454,123708548391060),(1456,136905708208309),(1457,623995531359238162279860240532),(1458,954849988260298775),(1460,2040033),(1461,139654687866976),(1463,9002984003701568995476),(1464,59156568563266547544185103954687098884),(1466,2393611563733162676467502080507924),(1467,314463369556620914147390177311),(1468,15973589168),(1469,1026918033095172228),(1470,102763306749625409193877524),(1471,2535603290470878943056945564057636),(1472,106115624247441),(1473,841837009925958029095454613524),(1474,140200686092433),(1476,73752444949314401467441285),(1477,17114341557),(1479,314470321470415540720478142508),(1480,2150128559605231334346751075393563),(1481,9002984002601855647877),(1482,8302003217603390636168),(1483,1121523316177813670),(1484,16711999669),(1485,136904298913973),(1490,106115557081245),(1491,9408965512753745215647),(1492,314474552120375782775898505247),(1496,19608222563471558921442954922405707798),(1497,8412706195644597207197),(1498,9076770979996407218326),(1502,1013428676904648840),(1503,14647106653327127003140),(1505,287233222348656069942127542292),(1506,1098997068482363525),(1507,14093889002893778542623),(1510,115457138711705835902189630),(1512,309517654471344368206515503124),(1513,2535603289261842429467073706270749),(1516,12953551007),(1518,1148556458747240655),(1519,123709555400911),(1520,139650057355305),(1521,8458230324885248585012813404741700),(1523,3481957),(1524,14496743557),(1525,136904701681880),(1527,106115624198311),(1529,106115489849489),(1531,106115355779217),(1535,103366958029716727928627222),(1537,38690312263661193588809759),(1538,841874186793267153692955156562),(1540,124807187701924),(1542,9298059818841827450941),(1543,1134993975838171159),(1546,7896021713497137275014),(1547,106115489988671),(1548,954849990944653375),(1551,968373436358566035),(1552,1148557008100319422),(1553,9408956492909435797708),(1555,959366238379032733),(1557,316950433490394291414177030221),(1558,1117015317564457119),(1560,7674638254518985359493),(1562,115758115495227372037423126),(1563,114852675792886372512530491),(1564,115457138711704186634248239),(1566,108203214755541699463929863),(1567,106115489931423),(1568,140203236393136),(1569,107598678076773038438522948),(1571,1148544913740849353),(1573,108312969494662),(1576,1148555359436914878),(1579,5111771402567281864138860839272596),(1580,1148557009576493229),(1581,140204712566957),(1582,932341890560434316),(1583,8043748802220925706372),(1584,140203236565158),(1585,981902380337037398),(1586,9408947493957323702462),(1587,1148553159809441964),(1590,556749474090244277097970156648469169831942),(1591,106393183302011025042898976),(1592,8523368657784785150088),(1593,136354073288905),(1594,9261364528668149719208),(1595,604183655912936430039030988932),(1596,68916741666347340694462600),(1598,4237604393010014409053639395205983208064327762),(1600,1108012515215138985),(1602,21270224108098389977810386484313161760),(1603,4665484109443757495728421985124487),(1605,4949472509843348838667799039115412),(1606,1148548762367148230),(1607,2941239),(1608,14093889002893577404478),(1610,12953534641),(1611,871548476862200095464049188896),(1615,7822288781492372094992),(1616,12953550993),(1617,13208337187768711561257),(1618,123709353525384),(1619,968391031363379333),(1621,73752444949314404689027219),(1623,21270000932261458332952081026183856148),(1624,65289669010057028514799751),(1625,118211661054084),(1626,21270224100671354684636769964616515616),(1627,115457138711705835902189662),(1628,136354877857879),(1629,140204712829133),(1633,107599010100150317097787465),(1635,1067478469435760772),(1640,871548476862200092715202641951),(1641,1148538315999994054),(1644,16712106199),(1647,103366958029716727928528918),(1648,17114800357),(1650,118760746164357),(1652,9335065929974743072916),(1653,139105000005852),(1654,1121527164602982497),(1655,118757189001256),(1657,16711950551),(1658,125908041703600),(1659,130870499888153826834022420),(1660,130872307921278477994967060),(1661,21270041497080665636292930020198055958),(1662,115759370157600644539318332),(1663,954862087519248519),(1664,139102986404013),(1665,21270183520990519459000050312175648800),(1666,2576128491667288936085707345477676),(1667,37480722203628425615786021),(1669,950370032092782724),(1670,4990042280206309504225034221305990),(1671,118757927223431),(1672,118757927297159),(1674,16711868597),(1675,139104932790487),(1676,2040021),(1677,2576153250166027710283027342082068),(1678,118761685319815),(1679,106114214781085),(1680,14496727175),(1681,21270142961123072312800723517537779734),(1682,118761685508244),(1683,92919269867653),(1686,959370086871089300),(1687,869299194305134737),(1688,106115624304815),(1691,102762421346446116274118676),(1692,21270041497080665636306441369171525654),(1693,2596457949944125916191783693582358),(1694,15101313225),(1695,9003002018649834406021),(1696,118758598484101),(1697,9002898420463094104198),(1698,136905708437705),(1705,1013430876733325493),(1708,1148544913740783817),(1709,1031427680908943508),(1710,114852638899398225093468189),(1712,8523368657784919343254),(1713,1067452079008948356),(1715,968384432145875092),(1716,8458066897759923964227587458506773),(1723,92918800089233),(1724,9002984002601856114836),(1725,92919873806472),(1726,118758598410373),(1727,118760477458565),(1728,871547570167862407739535269919),(1729,1121499673456427156),(1730,117110136520868),(1731,1720444885033271361),(1733,9076798002144061571207),(1734,16980582615),(1735,118760477474949),(1738,972894627567829125),(1739,123709823844557),(1740,604183655912882370899107561620),(1741,1099004218327802025),(1742,17114800359),(1743,14093884498192760496193),(1744,96768366002311),(1745,869298093988085919),(1747,118760745910407),(1748,7969952816526467080339),(1749,117111478624404),(1751,139101174407337),(1753,118209647952019),(1755,106114617516196),(1757,1071986467646464175),(1758,1013428677844263047),(1759,1040457421158785193),(1760,981901280825409620),(1761,1071983719337238694),(1762,9076798003793396162695),(1764,314468809833471633322033012780),(1765,1121517267924459677),(1768,1148548762367180998),(1769,140203236311206),(1770,14564368470),(1774,959366236768223379),(1776,136903760986196),(1777,9335178535359059845294),(1778,792726454291046533),(1779,136349979156614),(1780,117111478452360),(1781,871548476862227118710610714641),(1783,255046176938117856474140295190),(1784,21270183535851542438757254739848855581),(1785,12618469214426132832278),(1786,954875284611965065),(1789,1121513419298078901),(1790,881448370657337264749968695332),(1792,959382182841196677),(1793,1148557009576632508),(1794,1098994319703179412),(1797,871548476862218111511356252177),(1798,17114800341),(1799,136903493329060),(1801,9408974511706863960236),(1802,1031430430090764457),(1803,74961665921338910543364244),(1807,9298059812248247607377),(1808,31058203380797880962463520292804677593601029873670),(1816,626471413061271037147977580700),(1818,123709823836368),(1821,1040455773166313607),(1824,972894081436418245),(1825,120960574890117),(1828,118761551528117),(1830,4665484110048257434146167604781192),(1831,940873120095352198417305051181),(1832,1013428676904665284),(1833,76169743042072724611563644),(1835,623990696688986379089479696412),(1837,140203236565190),(1840,1099008066954502340),(1843,1031430429688086685),(1845,126034243351507530727178313),(1847,1148524020670898357),(1848,140200686035113),(1849,140200685994141),(1850,140200685936797),(1853,123708548612265),(1857,1035923583149596809),(1858,1031430430224982185),(1860,9408979010358152175775),(1861,9408979010355534749844),(1864,9408974511706864222412),(1867,107598678058758090038738980),(1870,8117414155483945795731),(1872,6494042131301458346120),(1873,1148554806257565748),(1876,1010191111469124477347149619227),(1877,9408965512753544028359),(1885,869296994207998111),(1886,139101174309023),(1890,60452526696382086975094856),(1898,96218610188421),(1901,1108012517094187174),(1902,136350113390724),(1907,103367511445549738097287199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1692041c4050105 0x7542fa44058326 0x159427f41d58bee 0xb9464a44af8d92) (w 0x2ba45ec8a1309e7 0x26b431886a089ff 0x142c48145418002 0x2c6c4cd81b50bca)) (q (w 0x88c228811f1b6e 0xb0432d86610662 0x99c0618345068e 0x1cdc31b854111d2) (w 0x1fcc573891d10c6 0x159408584af1372 0x11a44d088b5063a 0x127c2dd84c50762))) (q (q (w 0x18c44c286ed0e52 0x2fba061c001135a 0x14942d74541847a 0x15b66c583ac8a87) (w 0x34022c4cb6912ed 0x447b458d85f2 0x4527458f91ea 0xe5425a459992ee)) (q (w 0x17161b08c428b57 0x16ae2b884d30b55 0x1c1a98c5f1ca1 0x174e269800b001a) (w 0x175663180011b81 0x322f0c6d91591 0x40408e83ad0832 0xdec0f7813d19fe)))) (q (q (q (w 0x7f40fb8daf09ae 0xd141218ab70a82 0x38d2080c83b04a2 0x40429a813d88b6) (w 0x34840888a788203 0x363426b81010252 0x4046f28d7c8203 0x20ec26b82510a82)) (q (w 0x7f62b585428203 0x20ec0808aab147d 0x128634084a08203 0x40626b8bdf0201) (w 0x404106c20d1075 0x7c3a489ac8203 0x1c4433387148a87 0xe9629583a48bd3))) (q (q (w 0x17fe32683a11ba1 0x18ce16c82d11a09 0x193672d804f18c1 0xa62327c1470609) (w 0x9ec16782db110e 0x19fe49b89688ca3 0x492338c67119ed 0x157c45f469580f2)) (q (w 0x18d432e455f88de 0xf5c23284a28d43 0xe6c36d82bd09b2 0x17746b1876688cb) (w 0xacc3f044a38d62 0xe5e31283968d57 0xf022d9c4d70b65 0x10862108387870e))))) (q (q (q (q (w 0x12522d9c5730b65 0x148c2d746bb8a66 0x45454946dd8ad6 0xecc2e546e389ae) (w 0xd0453b83468767 0xd1454083408b97 0x13bc54d46f18e86 0x1c4635289aa8e13)) (q (w 0x1c5635984e71345 0x362a35dc4e10d75 0x15ac6c547238ae2 0x19b433a84a88e57) (w 0x435289ac8e67 0x7dc19283048e87 0x199c20f47678582 0x126220fc6750ce6))) (q (q (w 0x107c385466781ea 0x38c0798804883f 0x1dd607b8d2c8ce7 0x20123bec0ef0249) (w 0x2b1a3c0c06900be 0x1d9414386770cfa 0x14444d846778d4a 0x12123b2c0010cfb)) (q (w 0x1aa441b89c70fba 0x1efe68c896a8f67 0x1f7622285150b4d 0x26ba238c3a108e1) (w 0xc40b947bf8f7e 0x2dc21980ae8063 0x5ce2bf8a6a815f 0x10ce00f874f1361)))) (q (q (q (w 0x20be2a984431695 0x9941a2821b13f9 0x1b04655484397e6 0x225e2978d9690a7) (w 0x214a0a9c4fd02a5 0xe6c728485388ee 0x25643da89ae917b 0x1acc37448cb8992)) (q (w 0x199a374c4c112d6 0x1ba44d7466786e6 0x38406546e99196 0x235e29584969197) (w 0x125a35dc0f10d75 0x2376360847701d6 0x12da2f7c6af0bdd 0x9c57044b78aea))) (q (q (w 0x1aec690812f092e 0xfbc2a345758a66 0x155464246bb87ca 0x260c47e48e98e92) (w 0x91405348fd91f6 0x9161218202814f 0x163a493c80d103d 0x163e482849f1a32)) (q (w 0x23da495c4db10f1 0x1b5427a858f09b6 0x13d6482858f11ee 0x198c33082230489) (w 0xecc4ff42458582 0x213c42a88231036 0x1a143ab43b38b72 0x346a2c7c6d30dc2)))))) (q (q (q (q (q (w 0x1b562aa86a50986 0x14443528469195d 0x2506569859c926b 0x3a8a4a9c6a50a22) (w 0x2c6405e88fb0c02 0x23f247dc6d111fe 0x1b9247ecce11b3a 0x23fe36987570d0a)) (q (w 0xbdc4c7c6451635 0x9645d24997974a 0x2bb24d1cb0717b2 0x116467a49ab8d62) (w 0x96455587ba88b3 0x1fd63fa89ba8f77 0x11c24e1c2790195 0x189c73044718db6))) (q (q (w 0x334c6e283ac939b 0x29e21f80a6875b 0x101c1e986bd06fd 0x12d21bfc495092e) (w 0xd1a1e9c47309a2 0xeaa203c6d90102 0xf4a21fce5b0c9a 0x15742d143d38db6)) (q (w 0x10b44ec89c88b47 0x92c3d144318862 0x19361888c908497 0x342a3d1cc4b07b9) (w 0x160c2f0406f80de 0x18ec68345e18c8e 0x18ee4e38dfd0b8a 0x110c39684270781)))) (q (q (q (w 0xd41c9472d8ab2 0x167201ac3c10792 0x319a1e4c5590886 0xe9c6b049c98db2) (w 0x26cc5df8b2293b3 0x2e224edc5550c72 0x18c41d49df81ea 0x286613580b693d3)) (q (w 0x95c5fb8ba502d1 0x378c1218ac882d3 0x33423a0c6f70e82 0x1ae43a04a1b8886) (w 0x28de16482388e83 0xdf251dcdd5092d 0x222a015c02b0826 0x1e8a1bec8f301de))) (q (q (w 0x104e26c82bd0736 0x8e23d1c1150259 0xd3a10bc2c1042e 0x6446f842398bc6) (w 0xf9421686a0869f 0x1a8612a8c81023e 0xd942378c3d13b5 0x330c2e788bf094a)) (q (w 0x21844e38ac3104e 0x1a8c2aa86c510be 0x180430a83890b72 0x276c1b280148b9f) (w 0x1294661803708de 0x180449e88bf11e2 0x271c2aa83890b9e 0x209c3e88ac310be))))) (q (q (q (q (w 0x1f5a00ac5b910c2 0x280c23489bf055a 0x155426086a30dda 0x16e44308ac30d8e) (w 0xda40ad80dc806f 0x121438780bb04fa 0x14441c884890fae 0x17c4234891b137e)) (q (w 0x20dc26086a31406 0x209c561885f13a6 0x16e4431880d10c2 0x11a42888c7c84fb) (w 0x1bb401b827d1406 0x155426086a30e92 0x217c4e988370d8e 0xdc1a68014806f))) (q (q (w 0x209c26085970bc6 0x1cc6bd401590c2 0xc0318214806f 0x2bb457786850bf6) (w 0x85627784db0da6 0x6ea13ec47d0e01 0x11e43b541bb8d7e 0x259c0008976869b)) (q (w 0x39407a83ec86cb 0xd541a983dc86d3 0x7d615d81f488fb 0x18947308adb072d) (w 0x17dc0e78b28872f 0x24944998d5b10ba 0x173e2de86bf036a 0x32da17fc11305fd)))) (q (q (q (w 0x212a2fdcb4f0466 0x2712380c5230a5e 0x1abc2cc476b9422 0x20e10980828b33) (w 0x2972109c74d0865 0x1b3c1b344338d82 0x209e26e8a3286cf 0x1092226c6a90899)) (q (w 0x11e439544258d92 0x217626988bc8e57 0x10c2445c68318e9 0x1aa42e244318b06) (w 0x22f63548dfc8b8b 0x7d2122c2170489 0x18341fa41f58c16 0x2ce36780b287eb))) (q (q (w 0x20ba478c4c31269 0xd843d9482f870a 0x168e3a485a28f67 0x47a1a7c74f069d) (w 0x1d2c3fa411f83ee 0xece30083b28feb 0xf7a20fc6a9083d 0xa2c5be493589d6)) (q (w 0x38543bc428b8a3e 0x1de62de81bb036a 0x7524e6c36f1399 0x75632e85f7046e) (w 0x2322157c6fd055d 0x2c02464cd3d09f2 0x8dc2fb49db953a 0x8de36b86931606))))))) (q (q (q (q (q (q (w 0x1afc6df81b51039 0x19540f845f78b7a 0x17dc2e785d9004e 0x16f435f8dbf036a) (w 0x14644f540278ef2 0xdbc2e945cf8e92 0xdbe42e847111c2 0x21a22e9c445192d)) (q (w 0x20dc242801d0566 0x246c6578cfb1012 0x144426184690e9e 0x18240d085d08bb3) (w 0x2664615844507f6 0x20d43b687c90a2a 0xfd431e861f1066 0x215c40688551036))) (q (q (w 0x279c2fd8a910dda 0x19ac2aa86c7109e 0x17320d0c46f0cf2 0xdd42ee43fb840e) (w 0x1746079829488df 0x6f40da805103a9 0x21042de86db0bea 0x12da028c6bf1cc2)) (q (w 0x135c5f4812d0086 0x200a0eac1150dc6 0x128225bc469143e 0x131451c456d8ada) (w 0x34c1e245f788d2 0x2a7c5de4609966a 0x1b8e5b489ac8cab 0x181c3bcc7b512ad)))) (q (q (q (w 0x24123e4c9ad11d6 0x18143bc481d81aa 0x1f244c989ab133a 0x2bb23e4c8eb135a) (w 0x26744d6881d13f2 0x140c2898e5690bb 0x334077875290d3 0xe440868bb08ea7)) (q (w 0x260c3bc48e18d9e 0x264c15b891f10d2 0x23ac42e86e3130e 0x4a23bcc81d135a) (w 0x1a34296812d1ca6 0x20744d684ef16c2 0x387a296c1030ef2 0x49402983c7048e))) (q (q (w 0x1d4c15b891f078f 0x1fdc41485f10cd2 0xfac4d987cd0fca 0x303c29689570712) (w 0x261c26184690206 0x71c36787c90dc6 0xfae40e88eb10ba 0x28921e3c3c712ad)) (q (w 0xf1e1e388b7063a 0x2c642a281bd1265 0xf1c5128b77116e 0x255c1c481e10542) (w 0x71c3e484690902 0x1de440e89ad11d6 0xfac5ff87f7166a 0x1b8c4c384c310ba))))) (q (q (q (q (w 0x188c3a942a1923e 0x1ed44ab82a10712 0x71c36787c908d2 0x20dc40e89ad11d6) (w 0x2ffc3fb88290fe6 0x261c261885d07d6 0xa8647582b70dc6 0x20921e3c7b51359)) (q (w 0x1aa42dc893d0c76 0xf1c4ab8ce11326 0x1f242618469127e 0x26b4475885d038e) (w 0x15544d8854d0aa6 0xa8637189870542 0xe242b187f90c11 0x8b44ce87f70172))) (q (q (w 0x1d142c784af00a6 0x2c1c2a08243116e 0x1414289889d1142 0xc243da895708d2) (w 0x26b413383470582 0x2694231891f154a 0xa8437189870986 0xd9c1c2834a878f)) (q (w 0x121459c89311366 0x202440388371396 0x91422083c70b3e 0x247c1338aa5068e) (w 0x130c23489a508c6 0x26b415087b512ae 0x1b8c4c385550d8e 0x2ce41dc859e8697)))) (q (q (q (w 0x1f9441b89cb1012 0x2ce21b3c5550986 0x12141db83bb1456 0x1554261846906ce) (w 0x14c24183c286cf 0x15040cf8745050e 0x228416782c11b6e 0x247c1338aa5068e)) (q (w 0x227435685a50e9a 0x2cd43fd87690a26 0xee64e588070fee 0x36c0e2810d0ea9) (w 0xf8c24580370122 0xefc1dd8e1f16ae 0x26941dc84410886 0x14142618469127e))) (q (q (w 0x9b41a583670a1e 0xa843da89570aaa 0x1b8c4c386ad135a 0x2463f988370fee) (w 0xe2c1c283b71c41 0x26943f988370122 0x14142618469127e 0x9b41a583670a1e)) (q (w 0x1ab44d687b512ae 0x232a048c6e3130e 0x8540e887fd027e 0x2bb44d586870d12) (w 0x40c607899d1a4e 0x227404889bf1366 0x9b41a583670a26 0x130c23486c70aaa)))))) (q (q (q (q (q (w 0x285435686e3130e 0x26b415087b512ae 0x303c2ab81588123 0x299c184889d116e) (w 0x247c1338aa51cea 0x2674365860108c6 0x26c46708d9d1326 0x26943da89570122)) (q (w 0x26b415086e3130e 0x99442181f08123 0x247c45b887d00e6 0x2440c88187031e) (w 0x36e37189870542 0x15040c5803710f9 0x99c68f88a1116e 0x1b8c4c382b3123e))) (q (q (w 0x36c44e80910542 0x17cc30089928123 0x1b4c4ce87b512ae 0x26b427a848115de) (w 0x26941508091017a 0x277c34e8bc48123 0x339469087fc81b7 0x1ff2132c4e513c2)) (q (w 0x354a150c1170222 0x261a1a5c4750a46 0x36a411643678dc6 0x8b607b8dab025e) (w 0x273c4ce8a491359 0x22dc2ab84c706b6 0x1ff42a2897910a6 0x14c06d89570542)))) (q (q (q (w 0x348409782650206 0xd9c36080f70252 0x36a116c22d11d6 0x139c4d640db8d82) (w 0x195c201422d845a 0xa863438e0484cb 0x34a1b3cd151359 0x121c244846b08da)) (q (w 0x45c26c8da68717 0x2441b38978876f 0xd1a116c22d12d2 0x3c40974367992a) (w 0xdb473d883a8773 0x187428d8710877f 0xfae21b8b00878f 0x15b2201c6b114a9))) (q (q (w 0x157456f44378d0e 0x23ca231c313031a 0x144426d88f711fa 0x13d450a84e711ea) (w 0x23ca241cb6911f2 0x2da447c84f50c62 0x136c47b84e711ea 0x23ec46a448b942a)) (q (w 0x23d424589070906 0x285426d84e711ee 0x20242e9448391e6 0x20a411c448b95ea) (w 0x13bc24144f58fee 0xffc3854483942a 0x1821ffc5150b3a 0xac2030c26b08c2))))) (q (q (q (q (w 0x21843db8ac313ba 0x120c481450590ca 0x12621c80488907 0x2d5405a840d011d) (w 0xbc410b8241081b 0x95c2064439964a 0x10e4650425783ee 0x3bc07980e30f02)) (q (w 0x13cc1a2440d9702 0x184458d44398682 0x99c7428b1a89e7 0x2c941a2824305e2) (w 0x90e133828d147e 0x120a287cb8b0905 0xbd4241451b964a 0x1cac391800a85eb))) (q (q (w 0x15162de81ba8a5b 0xafa2b1c4cb0db9 0x9c637a8271062a 0x3a8215fc51312d1) (w 0x50a0b4cba502d2 0xf241c541438a56 0x163e2c18c228adb 0x120a2cec11713b1)) (q (w 0x19d456a46099252 0x20dc35282df15d6 0x184628885a71012 0x194a311c7b51151) (w 0xd1421c8259174a 0xa0c048463b97b2 0x147431142838002 0x1ec47398a670ca6)))) (q (q (q (w 0x120c06a82670506 0x144435284ef0982 0x280450380010122 0x14765778a7f0d9e) (w 0x1fa4122863b0911 0x1c3c4a988550882 0x300c4548bd9059e 0x1ec42aa86ed0e92)) (q (w 0x11a4260851d0da2 0x24428886a509de 0x28045038a7f0002 0x194687451d942a) (w 0x25e404889688c47 0x122628884888c77 0x23c211ec23d03ad 0x2b7a329c7490aaa))) (q (q (w 0x195e2aa8cfb0cea 0x19a636c857d14d5 0x2dba36ec52f1479 0x359a371c6c11a86) (w 0x315a37ac0e30222 0x9bc30c46698cd2 0x186620a863484df 0x26ea36ec4dd0db9)) (q (w 0x6e42e847118aba 0x144428c888c8373 0x8e01183ec8e47 0x25b213ec27d0019) (w 0x2bfc252472b8002 0x2234000888e8e8b 0xd3c3368d228ea7 0x2b0c252466d8a32)))))))) (q (q (q (q (q (q (q (w 0x2b443f9475590c2 0x195622f86548ef3 0x1e0635286a312bd 0x4c23d8cab31635) (w 0x200443f80cb031e 0x484036812300e6 0xb7c143819f151a 0x99c450889f0dd6)) (q (w 0x1e241af84830d4a 0x1a2445187ef0ed2 0x26540e781d10d0e 0x11a44d5821515da) (w 0x9b426080010122 0x120c27689890eca 0x25ec5cc84ef12b2 0x130c2444131942a))) (q (q (w 0x404886a508d2 0x23b45cc8be086bf 0x21e2098c7db0262 0x2bbc24146eb8d6a) (w 0x18d611186348ecb 0x1f2613b80eb0539 0x7dc3228ced1635 0x4c4524896a8ff3)) (q (w 0x250240ecd9d0263 0x1a82421c5070dde 0x22344da81f70c8a 0x1bb42aa834f110e) (w 0x1c143c08d9d0262 0x378424f84c10d6a 0x25743758a030762 0x1b4c15984830dce)))) (q (q (q (w 0x280c1d88705004e 0x1b7c15984830dd6 0x292433f46a18da6 0x347c487467f8d42) (w 0x13046f946a18cfe 0x2852373cbeb172e 0xac40e286e7042a 0x219443087b71586)) (q (w 0x22ac4de810b063a 0x4c42aa87490d42 0x25a44ad86cf1b3a 0x9b45b4895d126e) (w 0x236c26f46a18906 0x35043428e3b0fbe 0x1f7a26fc4db1256 0x3e40e782511b42))) (q (q (w 0x3bc17989b514b6 0x243c26f86a10d6a 0xf240d044df8cfe 0x16dc2608a030fae) (w 0x33b43ab88ff12be 0x279c4068a910c6e 0xc54427885510ae 0x9b43538abb0bfa)) (q (w 0x15543a48b990906 0x1b3c6ce81310dda 0x258c2cb85e312b6 0x25a426f8723111a) (w 0x1f6c5b4895d126e 0x2c442fe41a19492 0x25bc447836101b2 0x2c6424187f91142))))) (q (q (q (q (w 0x4c43188aef04ce 0x144428e84c91b3a 0x120449b863b0da6 0x2da44b643158342) (w 0xaac2e1828689bf 0x1f940298769107e 0x36455681f10fde 0x80c448821b0a3e)) (q (w 0xb0416789970882 0x19ec13681cf048a 0x120c10a8aa5068e 0x2bbc50a82671632) (w 0x1a9449b86d316d2 0x131437686c908d2 0x18ec09881a10a3a 0x137c0d08481126e))) (q (q (w 0x17210acd9d062a 0x220c1f6405d8d4a 0x47c6408ed5086a 0x3bc0568417039e) (w 0x3514281851f1122 0x47e45786d30d6a 0x18cc44882270159 0x47c0ab805d05b6)) (q (w 0x9c601897d078e 0x1bac6a284c1140e 0x1bb415984830d6a 0x11a46ce81310e96) (w 0x2da44c0896d1226 0x68424085970da6 0x21e208fc705042a 0x1abc000896d09da)))) (q (q (q (w 0x47e0d0811f0276 0xb5c09dc84d1039 0x55e0d085110d4a 0x68428886a50275) (w 0x18c440e413b823e 0x3b121e3c1a1062b 0x22a460680f914b6 0xb3c16d83c706fa)) (q (w 0x55c24186b50276 0x13bc260874f141a 0x47c2888705142a 0x243207cc1a108d2) (w 0x13bc10a80f9062a 0x3e608f81a1142a 0x4ee48882b30905 0x19cc0d98aaf1aed))) (q (q (w 0xdc13481d103e2 0x22144d3415780e6 0xb6416880cd0ab2 0x123c2a78adf059e) (w 0x64c2248ad50916 0x118c1b0815710ea 0x25bc36486ed0622 0x1ad46ce80270262)) (q (w 0x244453f874f0276 0x1a9428880f912e6 0x68424085970e0a 0x13bc260811f042a) (w 0x24dc31d4027942a 0x9e0d08481004e 0x155442683370bb1 0x144435286cf0b2e)))))) (q (q (q (q (q (w 0x9e3ed802681f3 0x1b4c57780d50905 0x1b7c4ae4027804e 0x1cac4ae411f96d2) (w 0x4ee15b89128263 0x1f3a0abc6e30905 0x16120d0c0590f66 0x21442414215822a)) (q (w 0xc740c38ade85b3 0x2e0218ac6c90aba 0x3b9a19bcb851cde 0x11d446b437d8d9e) (w 0x105e6c18482878f 0x14445f182cf136d 0x118e0c88b2c886b 0x381226fc00706ad))) (q (q (w 0xc646880ff0062 0x13b648882db111d 0x34e226fc00b09bd 0x9f22a7c54d0a12) (w 0xacc489427984f2 0x161628e890c84fb 0x1a0c2508eab086d 0x130c2888484886f)) (q (w 0x2e0c04845b788d2 0xdcc1f045c38002 0x1766179848287c3 0x1fb2319cb8f0e6d) (w 0xbce1798275063e 0x85218fce490905 0xb341a04215872a 0x36ec39f42cd868a)))) (q (q (q (w 0x161c55346738c92 0x3be07784828cf7 0xeb61f7857d0759 0x28b213bc2770905) (w 0x1a3c372467f9a06 0x2bea350c6b3092e 0x2752357c6ef0a0e 0x16ca223c61d088e)) (q (w 0x216458a44318862 0x57a359c6a50fde 0x1b4e28f86b30f12 0x120a17ec2fd0905) (w 0x1c9c24141ad835a 0xa5e14b84828dc7 0x120a14dc29b0905 0xb9424142998532))) (q (q (w 0xbc6178848285cb 0x120a07bc0f70905 0xa54241429d853a 0x38e0718482852b) (w 0x120a075c0eb0905 0x3fc24140f381e6 0x1ad635a848281ff 0x120a360c6c10905)) (q (w 0xa4c24146bf8d7e 0x6ce0d984828527 0x120a183c27b060d 0xbac241427584ea) (w 0xbb6176848285d7 0x120a0dac1b50905 0x9ec0e141bd837a 0xa3e14784828387))))) (q (q (q (q (w 0x120a180c3010905 0x27e424146e79416 0x1c9e53784828dd7 0x120a395caa30905) (w 0x2ba424147379652 0x1f5e54584828eaf 0x120a3f6cb450905 0x204c24147f993da)) (q (w 0x1e6e3cd84829027 0x120a40ecb630905 0x30142414851959e 0x21765c0848290a7) (w 0x120a434cc090905 0x9ec56242918522 0x21f660f848290f3 0x120a441cbe30905))) (q (q (w 0x316c2414885982a 0x22de47784829153 0x120a2fcc5f90905 0x27d424148cb93c2) (w 0x1d863b0848291a3 0x120a46acc270905 0x91c24148d7993e 0x236e6728482848f)) (q (w 0x120a475cd5b0905 0x354c24148ed9a86 0x23c66d9848291df 0x120a479cd150905) (w 0x366424148f59b0a 0x1d7e3af848291ef 0x120a47ccddd0905 0x380424148fb994e)))) (q (q (q (w 0x231e463848291fb 0x120a47fc92d0905 0xf34241490393e2 0x24167078482879b) (w 0x120a27dc4fb0905 0x1d44241477b8ef6 0x3f607e84828ea3 0x120a483c27b19fd)) (q (w 0x2ecc24143f187e2 0x24ae4f784829253 0x120a496ce890905 0x399c24149319d16) (w 0x24fe5478482926f 0x120a491c9230905 0x39c424140e781ce 0x236046848292af))) (q (q (w 0x120a2d4c5a90905 0x17cc24149339266 0x25a64d384828be7 0x120a418c8310905) (w 0x9ec0f947758eea 0x1946328848283e7 0x128a27fc4ff0905 0x1df4241427b84f6)) (q (w 0x1df646e84828947 0x120a46ecdfb0905 0x10cc24149739736 0x222e44584828867) (w 0x120a0ddc1bb0905 0x144241434b8696 0x8b6116848280a3 0x120a150c2a10905))))))) (q (q (q (q (q (q (w 0x36c24145d18ba2 0xa36146848281b7 0x120a21cc4390905 0x90c241440d881a) (w 0x2b605684828487 0x120a3e4c7c90905 0x1bd424141b98372 0x15162a284828deb)) (q (w 0x120a19bc3370905 0xc42414435886a 0xbce17984828063 0x120e4b3802712c1) (w 0x25524c3c4d70759 0x25dc4c9c9af0186 0x11be2de846e932f 0x2676241800112e1))) (q (q (w 0x1a7e37f82750d3d 0xa7237fc4d318e1 0x53a14ec27505d6 0x317434a414f89fa) (w 0x23c182884b04b2 0xb0c09f81490406 0x23e53c8edd0ebe 0x212a0a4c4e10ae9)) (q (w 0xd9212cc4f90812 0xbae13985310bc2 0x1a8c6218ab90e25 0x19ac33a834e89f3) (w 0xe746588bb489fb 0x19ae72188988aeb 0x15d472180e507cd 0xdb423988270d02)))) (q (q (q (w 0x115e36e84d308ae 0x134c25e84190015 0x4745ca4419873a 0x14b43358353176a) (w 0x390c22b847309a6 0x45c20c411d81ca 0x474340849306a6 0x11cc2698e4301ca)) (q (w 0x133c53c411d88ae 0x1a04296849506e6 0x115c239811d092e 0x31c280437389a6) (w 0xdcc006856b14d6 0x125c34086830b56 0x11cc2698457023a 0x3408884bc818f))) (q (q (w 0x476063852f0a46 0x12441ec803f0045 0x8c4f983ec8047 0xe8c1ca84a108e6) (w 0x47406384d30ae2 0xd4c1eb402388be 0x8c005800706aa 0x148c297811d08be)) (q (w 0xfea011c4d3018e 0x15f439e403f8416 0x47a063c6d90dfa 0x7cc32d411d8da2) (w 0x47e50281c50c6e 0x42c1c485571bde 0x18042dc84c11bc2 0x2c6450a811d12be))))) (q (q (q (q (w 0x147413386d10eca 0x378208ec48312ce 0x259c0f9ca15093e 0x28145338b648417) (w 0x233439f854b0c6e 0x22aa1b9c4c10da2 0xe241b98327023a 0x16e4300820b12b6)) (q (w 0x1c9450a895f0d06 0x1b4424182671632 0x4764b3851d12d6 0x82e08585571bdd) (w 0xdce1e783d50969 0xa6a048c0010121 0x226a1d1c6810d22 0x3a0c0f543cf9252))) (q (q (w 0x152443343d583e2 0x16ba1ebc3e507de 0xf662b985b30812 0x4bc08b80f314f1) (w 0xf963bd8377025a 0x9ce5ef82730b69 0x19426c8117024d 0x13b43b58338824f)) (q (w 0x95443a80ad0326 0x24443a7824904d2 0x196c5668b1a815b 0x1cbc43a863700e6) (w 0x2b4404885f1c16 0x25bc3008361086a 0x17cc28886a50992 0xacc35a8d1912b6)))) (q (q (q (w 0xc4437687b51292 0x25dc01389710d9a 0x25b4488874f0e0a 0x1ad439240ad8b12) (w 0x11dc63b43ef92ee 0x25ec15983ee87f7 0x1712056c911015a 0x33430d8d371506)) (q (w 0x180434589030e3e 0x1104129870287df 0x382c2d385a110ea 0x67c06683a284a7) (w 0x202441b87b3090e 0x6441f7885104a6 0xacc418888f0a26 0x14e44b7860106c2))) (q (q (w 0x130453f8a7d0e9a 0x2bdc50a87251486 0x16244b6802712e2 0x2444240859912ee) (w 0x256a056c0ad12f2 0x2b64bb80ad1a32 0x25da129cbe71d2d 0x184c55243ef9632)) (q (w 0xf5220cc2671142 0x67c45e44579b6e 0x121c3f58be708ae 0x99c20c888f01b2) (w 0x14441b086010486 0x25b42608de114fe 0x16e438280ad0b12 0x25dc013897112de)))))) (q (q (q (q (q (w 0x25dc1f78a150833 0xfbc57b897887df 0x940e143ef92ee 0x14e406283cb08ae) (w 0x90c68c82cd04ce 0x2b401387b51d7a 0x964bb83ef0da2 0x11044fe862f1159)) (q (w 0x106412281b10a22 0xd1c22b84c11bc2 0x9c1338a15154a 0x290c056858912da) (w 0x944bc897707de 0x34da056c429004b 0x37843504243906e 0x1464288888712b6))) (q (q (w 0x25dc2c4896d0a06 0xc04077829887df 0x2b414689108833 0x1124264862e88af) (w 0x2f6428e897b115a 0xfbc2c4896d0a1e 0x103443a845712f2 0x256c056891112ee)) (q (w 0x9d42e5440d81ee 0x103420b82950927 0x10364bb80ad1222 0x1bb43a48cfd13a1) (w 0x1d9c4fe897b115a 0x1a9421c82cf12f2 0x16244b68d1912b6 0x25e41f7897702aa)))) (q (q (q (w 0x1034178851b08ae 0x237a0aac0ad1222 0x5560aa8025056a 0x1b8c2ec827506cd) (w 0x244401280d50d6a 0x5544478977015a 0x2b613b8140804b 0x4ba0a0c2770531)) (q (w 0x1394423415581de 0x137a1b3c8c500de 0x175c1ee840b085a 0x1a6427283710d7a) (w 0xd9c462806f08ea 0xf7403b827a80df 0x23141aa8a7906b2 0x1bc33383710fda))) (q (q (w 0x21b213dc6bd09ca 0x13c3da85ed0856 0x1fb413d806507ba 0x1be1b884e500de) (w 0x9ee23b847509bd 0xa6a1b3c68d18c9 0x155451840eb81d6 0x10121b8c9e71396)) (q (w 0xcc65943ef8892 0x127c1c18393097e 0x4921c9c6db0bc6 0xf0202fc05f022e) (w 0x2421aec35d088a 0x1a9414544058fe2 0x102e019838a8517 0x29ea07cc0f90121))))) (q (q (q (q (w 0x337c4bb440d8a6a 0xdec1b2442d92aa 0x15ac425437b96d2 0xdee080837a88af) (w 0x11364a8844d1319 0x30224bc0730181 0xd9415985d10366 0x128615982948183)) (q (w 0x1d141c481d31335 0x1a6c2608a0314f2 0xa6418f89690866 0x3dc25081c11206) (w 0x3042ab810b0566 0x226c0c8823f116a 0xd9400f80010a7e 0x1c6c28185e112ee))) (q (q (w 0x261431686250e32 0xb1c1a640c185d6 0x19ec19189390b7e 0xd942258c210db2) (w 0x30439a823b1096 0x105438c871705d6 0x306199862d0c4a 0xd8430082530fd5)) (q (w 0x120e9c6a91a6e 0x242129c6071c76 0x18042e242eb8c62 0x26b428884828897) (w 0x2272250c5e3004e 0x25ea15fc723057e 0x184225ac96b0002 0x63c2d344bd831e)))) (q (q (q (w 0x20dc4e989c0899f 0x137e26b8d7c89a7 0x6439800110e9 0x23c2276cc350e61) (w 0xd4c2ec82e5029e 0x1fe446386c111da 0x148e07b84d11a4a 0x14b626880f71a41)) (q (w 0x12297c8f31309 0x14bc012453f83e2 0x152426f883a8a93 0x29e226fc02501e6) (w 0x15ae26b877b12e6 0x26222bac5d90529 0x15ac29745898a1e 0xa6226fc02509be))) (q (q (w 0x12297c6850d36 0x6d4002456b84ce 0x45c4f4812c8b33 0x9426f854909ae) (w 0x1a1c34e829889bf 0x15d607785748a93 0x16ae07182770535 0x17420dcc2f10371)) (q (w 0x14b40ab41bd837a 0x29d20abc0f709a2 0x2a3449f81b314c2 0x16ce37a84d900ee) (w 0x2322e2c28d0459 0x29c05a408d81de 0x21ec32e807300be 0x18bc30d84410892))))))))) (q (q (q (q (q (q (q (q (w 0xd84288885f09a6 0x264411689d10d52 0x234475828d116a 0x132413380ef0bb2) (w 0x16cc479895512ce 0xc5202fc59509f6 0x1caa046c5130992 0x368c0d682950246)) (q (w 0x259c376808d116a 0x133a053c59509f6 0x3346bb887b0892 0x202442a87e91a6e) (w 0x29c16787630e1e 0x1a9428984c906c2 0x165427d89670dda 0x6d41bb81f0814f))) (q (q (w 0x29c1f241f191fe 0x1bb404688b5022a 0x17142ca84fb12ce 0x17c44d81f11322) (w 0x16cc47989af12aa 0x165427d802504ce 0x1d242e2405f89be 0x17c47989af014f)) (q (w 0x137a02fc4df004a 0x24da053c9af014e 0x25520f8c5750926 0x23c40468a79076e) (w 0x2f641a38a37116a 0x6f40f8889b0eae 0x7c6376815712ce 0x13641db877b14f1)))) (q (q (q (w 0x506071814086ef 0xa3411681f10681 0x29c4d784df004a 0x14b429141f19322) (w 0x32dc31b865c87cb 0x23c2a5845d0c4e 0x1e404e8bf702fe 0x29e4071847b024a)) (q (w 0x146c17289af0d92 0x27f41bb82f5045a 0x15fc0a8408f85e2 0x24050817f02f2) (w 0x213c4fe89e7011e 0x23438788b5114e 0x25541f289670d4a 0x146c17282f106ee))) (q (q (w 0x176444d85190dda 0x26bc16782f5045a 0x11243528ad4811b 0x134443d8967031e) (w 0x25d469280690982 0x1d4443d40698a32 0x61c2d184c10892 0x146403488b5062a)) (q (w 0x236a047c0f30dda 0x23c0a8c95514fe 0x1764116889b011a 0x26440f882cf05ea) (w 0x26bc02f84df004a 0x274445a408d814e 0x7c626c8d25011f 0x7c44aa8069011d))))) (q (q (q (q (w 0x1464387884f13ce 0x3cc16785d91136 0x217c4e840698dda 0x181c2648361086a) (w 0x25d445a8151011f 0x1a40ab87d712ce 0x3cc26f80250d46 0x54664782b080d3)) (q (w 0x1a600280690b89 0x255453f8a610975 0x123a0abca79022e 0x1aa426483610892) (w 0x1a1c34e829683e3 0x144c0c781f102ae 0xa5444d80cd01c6 0x259c26f857507e2))) (q (q (w 0x29e20abc02507ca 0xf3a1f8c111022e 0x6821e7c5030a26 0x68630384c906c2) (w 0x67c0d0837712a9 0x259c1e7800502ae 0x26bc053806907ca 0x17c04685c1004a)) (q (w 0x1620abc87b09be 0x255430384c906c2 0x1c3c42a87d106ee 0xb3c17a822d0dda) (w 0x1aa4002887b02ae 0x1a41f28967079e 0x170401289af014e 0x16626f805f011a)))) (q (q (q (w 0x5fc528854b0849 0x2743968bd31986 0x19e4235881b13fa 0x22d43e7885f0cde) (w 0x23c4db805d10aa 0x226c11386ed0e1e 0x1764178851b045a 0x26842cb82cf05ea)) (q (w 0xd8426486070d52 0x55e1358da2813b 0x6863f4881b05b1 0x2d4071809b14f1) (w 0x11041e2805312ea 0xfc44cd80350726 0x137c1bb89550992 0xd601283e512ce))) (q (q (w 0xb5432e81951619 0x1e443e58035171e 0x186c30e83e30eda 0x1cbc2a58637083e) (w 0x165c11686ed1376 0x2a435489a10666 0x215440483c90f9e 0x2a5c13082050342)) (q (w 0x55c0fc8d2f0612 0x220c42f816d0d92 0x1430383f1013a 0x13241b085c1079e) (w 0x137c02c837712aa 0x23403483e512ce 0x9402f89af014e 0x23c2e24035851a)))))) (q (q (q (q (q (w 0xddc4aa8035116a 0x23403483e512ce 0x137c01289af014e 0x94479805f000a) (w 0x94c4cd40358a1e 0x12ea02cc7b30c02 0x45c09580430a92 0x28240608a3480bf)) (q (w 0x17a034c22d0dd6 0x202202fc0250db2 0x1a42888d8100b2 0xa542978991033e) (w 0x22d414f800511d6 0x23648e854b0b0e 0x14bc4c8819f00b1 0x13dc047c8eb052a))) (q (q (w 0x24742888d811012 0x4c651805a8137 0x18043b883c51c16 0x202441281d30b72) (w 0x1644cd876d0f9e 0xe0c1d3848b06c2 0x1a1c35f84bf1322 0x144401989a10b2e)) (q (w 0x23c21440138e9e 0x10c09240599012 0x4c14c869d097e 0x45c14a852f033e) (w 0x63404d855b0aa2 0x4e48e80690db2 0xbfc43d80591c15 0x14443a78013116a)))) (q (q (q (w 0x259c046891d00d2 0x29fc26b898509a2 0xd4012805f0982 0x10e08189be8027) (w 0x194c36a818f0605 0x127c28884810b2a 0x8cc1fb83f480b3 0x23a410882bb084e)) (q (w 0x275c56f8cb5145a 0x130c23486a50a22 0x21ea02dc5550dda 0x61c0c788b5048e) (w 0x29c449d89a100b6 0x26bc02c80d101ae 0x1a9426188e880bf 0x236249877480d3))) (q (q (w 0x194278408f852a 0x29e404781250252 0x19601a849f1dba 0x368a04dc1130c1d) (w 0x27614a81ad04ce 0x226c64a888b05e5 0x6e40de8da300be 0xd44d78543013a)) (q (w 0x23c4b3819d045a 0x35c02d405f930a 0x39c44d818f00b2 0x17c0328edd0172) (w 0x23c43d822d12ce 0x26142a18247033a 0x165c53889a1135e 0x1a5c14c4059806a))))) (q (q (q (q (w 0x54c494405b8d06 0x155c455405f82c6 0x87402f406592ba 0x265c4b3405f852a) (w 0x1dd401a849f011f 0x253204ec50f082e 0x29e4be899505d6 0xa5424f808d09e1)) (q (w 0xc7c047408d806a 0x143c01a849f011a 0x124c20b408d97b2 0xc52046c295011a) (w 0x1bb445a889b0a32 0x1d2456f40b98e92 0x267a0a9c6ed0183 0xafc060415783c2))) (q (q (w 0x1412060c6ed0e06 0x22ac4e8831d0216 0x2b0c0218e16832b 0x1bb424f873110c2) (w 0x7140ca8c170e92 0x29c4215826709f6 0x261401a849f0e06 0x143c04687b500b2)) (q (w 0x1e7c06b87588087 0x8cc15d81f50072 0x33ec05d860b0422 0x275c4fd8069167e) (w 0x11a43a481530ca6 0x1f4c07640698a22 0x9d4424893716f6 0xd424f8c9504d6)))) (q (q (q (w 0x56c01c80dc81db 0x26fc59c80bb003a 0x2b0c1af85b70e1e 0x217c430883713a6) (w 0x3b419e83090e62 0xccc3a1851100d2 0x1bb43da80350b2e 0x17c05c401d8e92)) (q (w 0x10cc3ba806f04ea 0xa54021801d12ce 0x1644c2870314e2 0x127c287808d0f6a) (w 0x2343da89af006a 0xc7c4b3401d8a1e 0x1ed426080350986 0x2343da801d130a))) (q (q (w 0x236c5bd401d8b8a 0xa6404e86bf09d6 0x172c1a38a3f04ea 0x7614a801d09fe) (w 0x143c01cc3d70b25 0xd424f811b1196 0x34f427585d905ea 0x7409484ff1192)) (q (w 0x10e2758b5d1a42 0x35e418b84530041 0x23d414781c10932 0x90404787510696) (w 0x146c19b8bf710ba 0x127c08d88850192 0xb9417885d9006a 0x34845b48043003a))))))) (q (q (q (q (q (q (w 0x5dc1a240218252 0x4a401088c104d6 0x127c19b89968043 0x13841238967006a) (w 0x865b480430042 0x138406d8d2100f1 0x143c4cb4059994a 0xd424f8b690132)) (q (w 0x13fc021802100b2 0xbc475d89928043 0x146a02cc03505ca 0xbd40da81e709e6) (w 0x36dc28d405f85e2 0x74010812f00be 0x17c270896680bf 0x2da4021801d00b2))) (q (q (w 0x8601089570042 0x10e4e584491451 0x22bc448818310ed 0x33f45a740599092) (w 0x257468c898480bf 0x108c68c894680f3 0x1304263812f00ea 0x61c36780c080eb)) (q (w 0x127c446896b11ae 0x346405c89ae811b 0x1e41848075011a 0x176401a824710ba) (w 0x8400e82f5045a 0x147203ac0a90a1e 0x42c4d7802702ae 0x11a44c486e91172)))) (q (q (q (w 0x1c0c3a4805e80f3 0x1bb4352849f0a22 0x25fc17181e080bf 0x261401387b50a3a) (w 0x1e402f88af0216 0xcc42a08037000a 0xb3c13583450612 0x7417a822d05ca)) (q (w 0x1d4234850f0042 0x5d203ac247006a 0x1e600e82e505e2 0x259c351806f1321) (w 0x2e402f85cf0846 0x261444d89af063a 0x17641678035116a 0x8400e82f5045a))) (q (q (w 0x30202fc0790a1e 0x127c38180691832 0x22e4021837c80d3 0x1c8c034896b10fe) (w 0x10e24f8703098e 0x78405385f30009 0x131418e810b0c2e 0x22bc4bf851f08d2)) (q (w 0x10c4c4889112ba 0x14743da86cf1a32 0x1e402c805f004e 0x165c199850f00ea) (w 0xbd411685d9006a 0xe200ec021003a 0x26ba010cd3d1192 0x8201cc50f16d2))))) (q (q (q (q (w 0x292c27f899309d6 0xd424f8b6906ca 0x1ca400e80f701de 0x63c32940218072) (w 0x184287887b135e 0x272c1be8039916a 0x29e4261835f0fca 0x3cc06689851136)) (q (w 0x147400e80e301de 0xd404880210762 0xec400e851d1496 0x10e418481528087) (w 0x1d2418a88d7031e 0xa3411682bf0dda 0x221c36580ef0aaa 0x25740218a47098e))) (q (q (w 0x7407b80350042 0x17c287896a80bf 0x1ea202fc01d01ee 0x18604886a50e46) (w 0x22fc2b284ff115d 0x22442e187e51396 0x3dc07780cd00c2 0x2443528469003a)) (q (w 0x84021805f05c6 0x1a601a851d0712 0x22e203ac0210b11 0x22fc2ab850f09fe) (w 0x1d41af87e51396 0x11a400e80cd00d2 0xd4021805f05c6 0x2552034c51d0042)))) (q (q (q (w 0x26ba030c0610712 0x33403080758a1e 0x17c00e80f701de 0x261403480350086) (w 0x1202fc02100d2 0x199401c406180c6 0x3cc53c8469019a 0x3bc44d851f01c6)) (q (w 0xd42618091003a 0xe42a180748073 0x21144c24039806a 0x38c0798a790072) (w 0xe602f899b003a 0xd427f850f1325 0x7407b84830072 0x18c44a7403980be))) (q (q (w 0x267411689610086 0xd400e849f01ee 0x9c02f802112fe 0x143c4cf401d8072) (w 0x17c01c8027003a 0x299c1be88b2803b 0x262c0d1800504ce 0x1f944e5802719c2)) (q (w 0x364262846916fa 0x860138871003a 0x225401ace7501a9 0x1474013801d0042) (w 0xe637888cc8043 0xb7c06c8cf907a9 0x228c44080050fde 0x98c4588e731306)))))) (q (q (q (q (q (w 0xc94190832719c2 0x8423486ad004e 0x9b4288851d098a 0x152c01c4043803a) (w 0x2df43f289cb117e 0x1314010846901b2 0x35201cc01d0a3a 0x10e00e8043154a)) (q (w 0x35458c8e751125 0x42c31f8bc301b2 0x7435680430aae 0x144428e80210da2) (w 0x2c6449e88b08087 0x42c01c82a9064e 0x2df45e187e51046 0x7435680d90a3e))) (q (q (w 0x131401086d108d2 0xd444840218a3a 0x10c0108b69003a 0x21fc22082ee8043) (w 0x2a941a38037048a 0x99c2c588a10a82 0x272c06a8bc3100e 0x1c0c45c89b30216)) (q (w 0x11a424f801d0d5a 0x9c175899f0986 0xe60cf83d4806f 0x3543b48267050e) (w 0xb3c43c8aeb0fde 0x268c5ec889f0b16 0x144428e82eb006e 0x1c1435680270986)))) (q (q (q (w 0x74136802108d2 0x860108b6b006f 0x218c2f585e715c9 0x1fdc573850b1052) (w 0x159418e8b770fe6 0x1b3c1368469095e 0x21e401c40438712 0x1da461f8267050e)) (q (w 0xb7c06c85c30fde 0x10c45789a31122 0x1ab40138b6912fe 0xdc00e826d0e0a) (w 0xdc46980210dda 0x1472010c01d01aa 0x92010c021098a 0x8601080378fb6))) (q (q (w 0xda01cc5370279 0x18ea010c0210122 0x82a01bc7db1a32 0x22ac032810b023e) (w 0x180406a8ebd04ce 0x131c29c895f0b72 0x257428e83b10712 0xdc68c848306f6)) (q (w 0x8400e87db004a 0x2c6c1848342806f 0x155431b89bb0cb6 0x257430a80150e92) (w 0x28545b482671bc2 0x1b3401b8705023a 0x84241895f0c02 0x7cc01240438a3a))))) (q (q (q (q (w 0x10c06a405f8042 0x2f1a021c01d0b82 0x284c455810b0eaa 0xad40028d9b04ce) (w 0x257426087490aaa 0x1a344b58b69142a 0x257c58c8ce10d62 0x147402f83890086)) (q (w 0x842418037003a 0x3c40a440219a32 0x10e1da859e806f 0x11f202fc1ed0009) (w 0x2c12031c4d9057a 0x396c320843f0f0a 0x17fc349832280cb 0x1bec64a40698b06))) (q (q (w 0x89203ac6630e3e 0x135c218407984c6 0x2554264856c811b 0xd7c0198977076e) (w 0x226c41b880d1bce 0x274455d885f10c6 0x844d0831d0d92 0x7435680cd0aba)) (q (w 0x2202047c5110e92 0xa2a04ec191031a 0x8b423480a785b6 0x2a64ae813112da) (w 0x2ee355802114f1 0xd4c05d88dd14f1 0x363442540bb86ae 0x1ff41f980bb0baa)))) (q (q (q (w 0x9205dc3ed07ce 0x1b043e440c1803e 0x35626c82148193 0x24206dc42f04b1) (w 0x1b641d640ed866a 0xc63608030823b 0x106208fc4e50ccd 0x135c1ec413194b2)) (q (w 0x5261928d30827b 0x2420abcc030121 0x131c417415b9236 0x5de35b839682eb) (w 0x174a0c1c6c70bf5 0x1a8c727418f8992 0x6863528488832b 0xd720d1c6d9130d))) (q (q (w 0xb5c32841b58992 0x6f626284b68373 0x23820f0c60507a1 0x183450b41ed8396) (w 0x7d6120825683e7 0x82a102c681086d 0x214c525420b898e 0x85636386568423)) (q (w 0x185c22587071ad1 0x1405e85b90d96 0x1fdc4148b3503b6 0x6f41d885c1089a) (w 0x200c3f989c71d2e 0x1a943008469098a 0x1205ec3610122 0x97c00241bd84ba)))))))) (q (q (q (q (q (q (q (w 0x6be0d7800483b7 0x120d6c1ad0009 0x9a4002421d84a2 0x8ce12a8004844b) (w 0x120f3c1e70009 0x1dc002407380e6 0x1b6036800480ef 0x12035c06b0009)) (q (w 0x6cc002406780ce 0x7360e680048367 0x120e7c1cf0009 0x6c400241d183a2) (w 0x6de0db80048363 0x12038c0710009 0x7ac00241e583ca 0x7a60f4800483d7))) (q (q (w 0x702002c1ef0009 0x16642ee41c183b2 0x1ac466c41d98d7e 0x90603b83dc83df) (w 0x2a5445e424789b2 0xc1a128c5b9127a 0x139412042538582 0x26dc1428d368483)) (q (w 0xd8428888370f66 0x95e50a8a7884ab 0x15340dac1b50471 0x18fc3e788250aa6) (w 0x1ef435a860104aa 0x20043688ce10dc2 0x20143ec838901da 0x95c26084db09de)))) (q (q (q (w 0x1c543a787df0a22 0xd4c1a48b69001e 0x1f8440780bb0e0a 0xfcc1f383570042) (w 0x2132007ca79004e 0xd542fa40bb85b6 0x1b5c40083590c82 0x1dc00240ed9002)) (q (w 0x95e22f86fe84ab 0x9660138021122d 0x80a12ec1db0a7d 0xf8212fc1db0466) (w 0xf7a130c00309ca 0x15c422b426380ee 0x9a615986b484cf 0x116c313856b0cc5))) (q (q (w 0x806036820084d7 0x3472142c061001d 0x394007428b80c2 0x44c087800e851b) (w 0xa6603b812e851f 0x4ea0a2c1451385 0x2e440ae42bb8042 0x7442c842bd830a)) (q (w 0x1b46ca42d5873e 0xb666868bb485af 0x6de2de81b71685 0xa52171c0610259) (w 0x1e32172c0f30366 0x28544c2415182a2 0x11cc16c42ef8982 0x9f6010827c85b3))))) (q (q (q (q (w 0x33407780a91121 0x1e5402f40a985de 0x26e42ef42f18a7e 0x244c177810b017a) (w 0x9c4bf894b0042 0x139c4ae84690122 0x972179c8af142a 0x7dc01381d700c2)) (q (w 0xbd40ed81ea85eb 0x80c0e6800e83b7 0x2a414d827504ee 0xacc35a80211226) (w 0x139c0108913093e 0x1c92054c1db142a 0x244c054898904d2 0x18402f40a98042))) (q (q (w 0x2a435a85ab001e 0xff42b440a984fa 0x1bbc1e084211146 0x1f545438af90dda) (w 0xab44e58823107e 0x22f41288817103e 0x16e430080bd06c2 0x24bc13e859912fa)) (q (w 0xe2436582ef1302 0x11a4013897f1296 0x139c4ae80910d4a 0x67c179816d142a) (w 0xbc2054c0a902db 0x2a4001806d02da 0x261415d87b5004e 0x5b62e485e88153)))) (q (q (q (w 0x1a9c30f81a70b99 0x9a62b58ab683b7 0x19ca040c6d90101 0x380c38e88510812) (w 0x9f652c86f70c56 0xd3461082c71271 0xaee32082d4855b 0x10410181ad0a7d)) (q (w 0x21e40a44041839a 0xb1e17c83468293 0x1ee452686c302ed 0x3b6a0bbc7bb0c4a) (w 0x3400742d5839e 0x1494003c0070016 0x1674146400b8a6a 0x643b98082801b))) (q (q (w 0x660ae815f026e 0x8da041c5990bb5 0x8de3208c4115fa 0x4f404681a3000d) (w 0x10602081ea811b 0x2de409ec451000d 0x1904157856b1882 0x158c44b80068347)) (q (w 0x1a177c4cb17be 0xe65ef85270072 0x184179c06d001d 0x86410f853e85eb) (w 0x87e054896c8433 0x14fa17cc1ad0b51 0xa74119804105e6 0x1afc2d580ef0b52)))))) (q (q (q (q (q (w 0x27c003429d8b32 0xbce17c8922813f 0x68212ec1ad04b9 0x144441b89d31656) (w 0x13ac03b815485f3 0x17c02782f082ab 0xc562be80068607 0x18a429f83730bb5)) (q (w 0x15f423c89c90362 0x15ac4378459000e 0x19544f243178db2 0x18a18fc07709d6) (w 0xe6c03b824706ea 0x18a123cb1f03a2 0x1dc26c84650822 0xe6c3208dc30576))) (q (q (w 0x1a031cc470d32 0x1a4c11b85ff08b6 0xc9615785730646 0x19040638069000d) (w 0x9f4063800680d3 0x9d414d40c78bc2 0x1afc16a89250406 0xcc62de85450b32)) (q (w 0x3b219ac275052d 0x12033c06700e2 0x3b2038c233039e 0xb546ac820304f2) (w 0x166435f89cd08de 0x1b5c39485bd0a8a 0x2de403440ed8576 0x7ea034c56b0c82)))) (q (q (q (w 0x2d4c5118c8d04be 0xabc32086d70af6 0x63c50d876e83f7 0x9f418a41398272) (w 0x63e36c8c210bc2 0x1a13cc2d3186d 0xb4e32082af1216 0x2c0a18ac529000d)) (q (w 0x1904628836705aa 0xd0e07a800e866f 0x11cc26880f71af1 0x1dc56043498d82) (w 0x22404f80b4869b 0xd4e0398225013f 0x22404f8455000d 0xac2ed4089844a))) (q (q (w 0xae31481b100f2 0x156422186391439 0x11241a9887a80f3 0xdac003409f8882) (w 0x198c32d86930c96 0x1d0465d858e86a7 0x11cc00643558db2 0xbfc165800e801b)) (q (w 0x16bc22d82668597 0x144448f426784e6 0xd5e48782739226 0xd4e675862506a5) (w 0xd4a1acc67d12d5 0xcb42b58ceb0df2 0x214035816886a7 0xa2c146406b81f6))))) (q (q (q (q (w 0x11cc6ea8a3b1a7e 0x3ee24f8967149e 0xad428182690c42 0x2614159891d135a) (w 0x4a408882f482d3 0x375407882b5025e 0x144428c89671136 0x5a624f898502d2)) (q (w 0x26b428f82ef12cd 0x5a4159891d0202 0xe626b8038851b 0x5a60b4828d1136) (w 0x222428c8d8d123d 0x5a401082b31226 0x372c68b8356851b 0x8426d8503051a))) (q (q (w 0x5a45b482b302d2 0x189446c823a82d3 0xa3635c856b06a6 0x11422e80870161) (w 0x14ac00340458b1e 0x8ec1aa40878a7a 0x5cc00340b18bc2 0x176c6fa853e82e7)) (q (w 0x349407282f485df 0xfc21a9c115025a 0x11cc16c811d1186 0xd5636c849f1baa) (w 0x6dc1f8800d0cd1 0x375423986bd06aa 0x47c007400d893e 0x293c239828b11c6)))) (q (q (q (w 0x47e03b84d912ce 0xda40dbcb9318ed 0xa2c07d828d0476 0x259c6ea8473123a) (w 0xd7615a8a4f093e 0xd4e24f8dd506a5 0x279c4e888b5056a 0xd744d685fd109e)) (q (w 0xd764c2889b12ce 0x100403e86750c65 0x121c5758137026a 0x20dc4f3815d02be) (w 0x204440488070f12 0x132406c84490b3e 0x7d20afc55d030e 0x4940f48aab005a))) (q (q (w 0x1cc1e582cd068e 0x102403a402d8ad6 0x17bc3128a4d1c62 0xb3c14081d31322) (w 0x3642408985123a 0xa45aa40759136 0xd1c1f881e91556 0x1cc01683cb059a)) (q (w 0x1d40af402d8ad6 0x22d418e802d10f6 0x247449d8169033a 0x1d64c2889b0d9a) (w 0xeec03984bd10f5 0x72c1c685f10a7e 0x121c575838b0cf2 0x20940cf87e90792))))))) (q (q (q (q (w 0xbe433b88551012 0x26b416f87490bfa 0x26840b4856b00ea 0x36435686cd123a) (w 0xad44c284c91136 0x1d64cd895506ba 0x20344ff80431d2d 0x1eac3d6882317ce)) (q (w 0x542021c6010f4e 0x25c75441518d9a 0x20843c7817102de 0x1d6c3ae87a103b6) (w 0x9b40a881cb0392 0x24c01d40978b72 0xef43d083b50eb6 0x203474b81db0b3e))) (q (q (w 0x20b4412882b138e 0x25c18c82a50f1a 0x18dc0218287019e 0x1054101865f0572) (w 0x67c0d784490812 0xde40f4887b092a 0x4407a804507f2 0x18042a5858f05ea)) (q (w 0x40c08883f10b72 0xb644c881d7040a 0xa2c006814906aa 0x24ec4d081690ad6) (w 0x266c366826d12aa 0x127c6ea891d0db2 0x2c44d682df0d4e 0x26bc4f188b5030e)))) (w 0xad444d898500ea 0x1b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139528367697166352),(2,96768164429864),(3,14631420108),(5,139103322218702),(6,5030607101831464497812983069016117),(7,9798992004),(9,77078171432251272691630132),(10,948327659004351385512732008535),(11,54504919585414888494128214616442478662),(12,212523987742980980700956184073507477238047535863595024),(14,1581108),(15,16979599447),(16,2040001),(17,123709488275657),(18,1753174),(19,2040039),(21,69218825493250814065877032),(22,76473708644065888464674856),(24,990910679572586548),(26,140200685838389),(27,134155519828125),(28,15101255837),(29,130868802688602808906743815),(30,1843241),(31,107598678058756990325628973),(32,6862981519123384008744),(36,126457260597391),(40,71939794170730649237487668),(43,812120101569198641129231818822),(44,1008893188419747873),(45,138001326964788),(46,21270183535847008782439235897457713212),(47,91270472073256),(48,9195020328),(49,1148544913002537000),(50,9408879935014238224577),(51,8523301065852458090536),(52,1148544913002471464),(53,544757999706621171073201250344),(54,9195003944),(55,15369674953),(56,127005338173480),(57,9731907624),(58,5030607101831464439241996711231541),(59,13490004008),(60,2596462897170811220642276261216288),(64,1148557007630377149),(65,1062975419294580776),(67,121510330744989),(68,8043496574799511093288),(70,1148544363917926600),(71,58336168498165701788999711),(72,8322211925),(76,15101231188),(77,110511590113415),(78,711654509541597217),(79,614084151809489347552872046632),(83,314474552157359355011633750036),(84,15033172055),(86,64381166666242057993084980),(87,932341889620869256),(88,1148557009845149909),(89,123625283051928999770120196),(92,74959230689865670297657432),(93,314474553190431071833931915293),(94,3800484190580992712726),(95,10404368998033204142103),(96,16980295809),(97,9150296699125889671241),(98,139650795937950),(99,9408979023553499947060),(100,959370085729984564),(105,262470492295739760873408970758),(106,118211393167519),(109,136354408931537),(110,1918587496001439842308),(113,10000425012),(115,6936691930377273630772),(116,8117526762517597233299),(117,9002970472558433034292),(118,9408879935013364596776),(119,10537312308),(121,10000310324),(123,14295408692),(124,4685909891720541642780),(125,9335169514965329149992),(126,139102516387892),(127,117107988668468),(128,139103322169537),(140,7932901679850289528979),(142,9408875425917187055816),(143,9335169512215610556456),(147,118210990080135),(152,139100167577652),(156,551315923040145748984515081891478914727967),(157,123158187999273),(158,123709689569484),(160,134153036259380),(161,8080633274370178130068),(162,7748474770410060284051),(164,9408974490812586098741),(167,995397782834741403),(169,2576175540340474259280834415018016),(170,1013420427613470760),(171,4722938488406672056351),(172,160630060596891669320068071977207424327702),(173,106390194929471083759968288),(179,66497967581804913314947220),(180,14429167669),(181,41875083675052245073436103541651505288),(182,940873120095275628976698597436),(185,74356907868126720044556438),(186,38689205287875036433350678),(187,1139537714687410369),(193,115457138711705834291388463),(199,1148557007630352436),(202,114852675792889671651434541),(203,68916741666350639430566020),(204,8265145769249180598430),(205,125907840344228),(206,16980123807),(208,102763306790159455309414420),(209,1148544913673560104),(210,107598678045244540498288645),(213,1648386740299874350),(214,95118829191208),(216,125905692565544),(217,90718635196456),(218,267917366304858986892813368242517855957049888458981442),(219,73752887684684622807498900),(220,9002812817429047550013),(221,125909249400884),(222,106114751766568),(223,127007486189734),(224,1026915284114505769),(225,1026915284114505781),(230,96218475716648),(231,127005338427432),(232,127004801294376),(233,255046177048816334215395442708),(234,1013428127484412063),(236,1031448572635545640),(238,314474553190408551085539557407),(239,7674638255618496987271),(240,124825391341390493196558377),(241,972895180477939845),(242,91820295004200),(243,97317853143080),(245,96768164659240),(246,31435871780660690543067143),(247,16711983319),(248,2596398522475195170491200480378897),(249,33551455035463848864268334),(253,1148544913673281576),(254,1139534415481471191),(255,124826203092717423957786683),(256,123709353402408),(257,12483674284),(260,114852675792878126175232045),(261,31133566534276588088115231),(262,1843401),(264,102767844923409109648818228),(265,1143985230362370113),(266,2596462895357238023783992711708694),(267,12819341489),(268,130303738839080),(270,106114751782952),(271,15034138720),(274,11879456808),(276,108203214755541699464142895),(277,86441664311034065799340054),(278,16912449588),(279,1648378493358686257),(281,11879702568),(283,140204578758864),(284,59485508650031222213458178638443257922),(285,1139547059999383758),(286,126456656355462),(287,140201625485471),(288,959377234837667880),(289,126034243374027727887212564),(290,13960208573),(291,1040457422434017320),(293,123616576058105324443631633),(296,257522661737848336671320621092),(297,9298019304593834606645),(298,110512731111464),(299,1040455223410761864),(300,16710942784),(301,936844940431990920),(302,95116883034152),(303,12483698728),(304,8486466161338129383557),(305,972891882211819560),(306,8523413693781125963953),(307,9335169517714444845271),(308,139101174210600),(309,1031448023484866600),(311,1032478869355459468289835966483),(312,1878070867628875802),(313,9298167925025503092800),(314,12550823988),(315,12013690932),(316,114852675792886372512522293),(317,117112150016204),(318,1148557009710850100),(319,959381083329708167),(321,572010484829167669),(322,80273543823400),(324,8744747601617900642452),(326,9335169519912998150184),(327,10671546500),(328,124805576818740),(329,134701248585780),(330,103365100077108),(331,1098981675118133300),(332,118760745893928),(333,1098976176620339252),(334,125904617898024),(335,16644571177),(336,116009483796532),(341,257522056942897136030431387656),(342,42374274424414169463757937175984341150),(343,140203236532443),(349,1148544912062472232),(350,25942836127355921462632722268036149248402267545620),(351,1135023664799686749),(355,139101174366381),(357,5866771763054439973009),(361,1148544913942257870),(362,1108012517094187048),(363,972894627567804456),(366,114852675792889671047356461),(369,118757323235368),(370,103363018915880),(371,1148557009576845505),(372,13208332683068834390057),(373,572010484829167689),(374,139100906020916),(375,584376917368210758812447309864),(376,1035918083376594984),(377,9408623191348744716328),(378,9799016488),(380,8458081755156015568616188358918164),(381,1144050657679908961),(382,103915459944500),(383,87421107708039),(384,139100905775156),(385,1035937326709145640),(387,9298010295745312423989),(389,1819512527936544812),(390,1032501537083552653159231561788),(394,1139532216055480524),(395,9408870920117529616424),(397,562167740377441488140241453561688577196036),(399,15101141032),(400,140200686117036),(401,140204511650014),(402,140203236532439),(404,8376952117345392167870998744997950),(406,1139544860908855470),(407,76774980764686125540491406),(408,74357461333502624379863080),(410,1098981675722113076),(411,77078097838970447452274728),(413,140204511649982),(417,117107988775046),(420,118211795853364),(421,123709756710964),(422,972894631259349032),(423,309521886338924840862033125405),(424,1022577162761848156671816744982),(425,118211795476520),(427,9298167936027263213632),(428,9372081013107238641757),(431,1531277205459083284),(433,103367843581520306378563606),(434,139104865665236),(439,1040457423105220809),(440,1022577162761920219213724311574),(445,16980385985),(447,544758907139085357161963921540),(448,1026937276964839556),(451,812120101642945080629511397444),(465,135800693096500),(466,1148538315798208669),(468,106115489955999),(469,963883583378350214),(471,1035945575865442438),(473,7727890247903465320234632484626505),(476,118761551274120),(479,123709353992393),(483,9002997515050206601364),(484,871548477969045276132096204873),(486,66498779337646440899985460),(489,1040453574143418566),(497,15053020595190753755202),(501,9298185948227756982471),(503,871548476862227118710610993169),(504,136353871487108),(506,4095636594410358423596),(509,604183655912936424537983180932),(511,63145469524914422841368397206182887501),(513,136904567431383),(514,4685864854623413854237),(515,1148557007630377136),(517,56494928233389546616944317454810161172),(518,139103322087612),(521,8523364146485690171526),(523,1121499673254854708),(526,74357719596934553090506952),(528,59489605733910268203474826212166672452),(529,1117015866312695895),(530,1720445434923302971),(534,846825948168123455144152727574),(537,117110606028852),(538,69288605738234452908259457786001784884),(541,1139547607807819828),(542,571993285661066193087746924678),(547,174245343403964239835137059907215454109713),(561,21270000932259644685932203906479398932),(568,127008962699471),(575,981902380739747986),(577,14227914836),(579,12544200349672429617172),(582,1148554259388268703),(586,990910679573102740),(587,139102516289673),(590,9335115471769868869780),(592,1135034113918247005),(593,86321730224180),(594,12617996333166656798742),(597,108313439240333),(600,108202919607636519910301769),(601,8781614059370522738822),(602,1144053407936053374),(604,8523395679932774531204),(614,9408956488511255027847),(618,139104932864215),(628,16711950537),(630,21270224100671354094183299529998286870),(634,56993206157934504951763540400417611842),(636,20771378191899166632398626289141383188),(638,37782510954694210417598493),(663,124807187431476),(668,1139547610292060360),(671,96768030212136),(673,1116963634611494999),(674,127008962355252),(679,2596440612436493993450895095078934),(687,103367843513966311968006217),(693,12953460776),(695,9408965512752537133215),(700,108505593847455487841943602),(706,136902620020800),(710,139102986444973),(711,1148554259388358860),(712,130857387475110),(715,67),(716,125905154768936),(725,134151425646644),(728,1144001726661034110),(733,16644751479),(735,15436906723),(749,129757741613220),(752,140204712845519),(763,12544240881519320178708),(764,8412688192242478899252),(766,14020097521897922011165),(772,9408969986661927780404),(778,314474552969101674194794111049),(780,1135037413527888044),(785,118760745984135),(791,38388006895682650980876319),(794,1135037413527748797),(797,138552828133500),(798,1648378493358686254),(799,255046177048825345263880806473),(806,14093889002893577404481),(807,623979815212817127169307402387),(818,316941969902780279295687516189),(822,174245343403954335407980833691256127463446),(824,130870610820823696716103700),(827,2596457942085776020266374077382676),(831,1427417853497886287820331148575534320028450848),(847,77078097897519442973646900),(855,2596457949339663019896917323120672),(857,1069618884180896623623756283924),(858,16712114228),(861,1135030266232430748),(863,16443547700),(864,16443416628),(865,1139536613296578748),(873,2596457940876739407581917187571724),(879,16712122581),(883,990910679573217332),(884,139646433239129),(889,139103590695076),(896,1117016417478811854),(900,140204444647625),(904,945824880326294207709865033759),(914,17114800372),(915,1139548159443443764),(921,12618126937555850543126),(923,103915527053364),(931,136350045757463),(936,118756987674676),(937,1139528367697264668),(940,1787965337157812228),(941,1823994134176776196),(942,1842008532686258180),(944,1139542110049198132),(945,1032480683002335215376782622780),(948,3547445),(951,14942340130748496445506),(954,117110606282804),(955,3547409),(956,103670111961454352792256572),(957,118761685409844),(958,990910679572701236),(959,3350805),(960,125358553669749),(961,3350811),(963,3514653),(964,3547421),(965,3383583),(967,3547423),(969,3219749),(972,3350821),(973,1098976177224319028),(974,14093884498192089227295),(976,1819512527466643500),(977,118761685508232),(983,21269757543345609902387198359876403208),(984,1135037963283333285),(985,1032473428561973812063675949092),(986,2040009),(987,3547447),(991,17046683732),(993,21269615559049534883946869228933873696),(994,3547457),(995,3252549),(1000,3449161),(1001,117658348609669),(1005,2040023),(1006,871548477895258297637496496160),(1009,1062963875161702575),(1011,1108012517094449353),(1012,3449173),(1018,2576175540340363448195508410384416),(1020,118211795779636),(1023,8117414159882394960005),(1030,3514721),(1033,139100100599860),(1034,140200551743647),(1036,1032474637598514425730978979908),(1037,3449189),(1038,623995531359238160629116338228),(1041,3383655),(1044,3481959),(1051,3416405),(1054,314466089676631058707153936406),(1055,124826092412252981700476978),(1056,1099008066954502308),(1057,2596457949339663019896917323284540),(1061,136354073264332),(1062,314474553190431071833931915324),(1064,139100905914420),(1069,3137889),(1076,124807187562548),(1077,106114684674191),(1079,140201625723056),(1084,1135011021691519029),(1086,968361341596360756),(1090,7896012694752540540980),(1091,81919253839900),(1105,102762421323925919114084425),(1108,140204712501300),(1115,1148557007630098484),(1117,14496882823),(1123,120960709206068),(1127,139103590383803),(1128,7969952822025367101492),(1130,959364588843016244),(1133,118760745771060),(1138,32039670540121858879045636),(1139,74357424381469331744473255),(1140,2576175539736011340464121482543136),(1143,1013430876733325364),(1144,118207835955252),(1145,16711868468),(1147,604183655912882369247961055284),(1148,959351393092788276),(1149,968391031362986036),(1150,959382182840803380),(1152,115457138711704185628008527),(1153,135802303709236),(1154,136903493189684),(1155,954848892909838389),(1171,2924897),(1173,9408839381174766108724),(1174,9408979010358151995444),(1176,9408979010354058264628),(1177,9113723013288842002484),(1178,1013424278858154120),(1182,13208332683068834390054),(1184,21270183535851542438757256940416008252),(1185,564565947841447420655591022724),(1186,9371972920119111884869),(1193,2596457951153051749317211616575548),(1202,10773132750418941878293),(1210,118208171507848),(1217,31133566511758590756855849),(1223,9298199470019674759340),(1225,9372062992113806794837),(1228,871548477969045276132096270416),(1243,1032480683002357733374919475260),(1245,115457138711705835902058558),(1247,103367511432038939215175702),(1250,114852638899398225093468220),(1251,3416421),(1252,1148539965200146604),(1253,3383639),(1256,1720444885033295903),(1257,3416445),(1261,1135037963283595461),(1267,3383679),(1269,2596462903820604222816333502840863),(1275,309521886043736398337828888605),(1278,106115691282591),(1281,14563311688),(1282,2231322579063310946033274303594518),(1283,14563409992),(1286,316941969902780279295687794719),(1287,19275672069133640936976286897315938316),(1290,2040024),(1292,936854835097075848),(1294,2596462899286431431994423353262112),(1296,389300641935232441916208542080267184160785),(1299,2892117),(1302,21270041497080665636292930020198367264),(1303,2048751176628746425861783922286597),(1312,123708548612232),(1317,136349441753140),(1319,16980549716),(1320,262470492037476332793191841836),(1322,136905574064343),(1323,1098997069756678216),(1324,16980549684),(1328,968384434159108228),(1331,140200685994143),(1336,139654620700759),(1338,68916741666347340694356100),(1340,136349240836228),(1342,14564270166),(1347,3514709),(1355,115457138711701986202050622),(1365,139101174472878),(1366,102763306749625409194074141),(1373,314474553264218049226603929629),(1374,2039897),(1375,118757793005701),(1377,3449175),(1386,21270183535851542438748247541600976928),(1387,106115489980583),(1391,21270224100671354205007912149505785888),(1393,115759370031484460199510096),(1395,3514711),(1397,102762273731957281459183645),(1400,940906367436973010336407584828),(1403,16980582646),(1409,140204578291884),(1411,106114684543133),(1412,871548476862227120910640980041),(1425,14610298737421724516418),(1434,3481929),(1438,9408947493956786569375),(1445,2596388618048038957796489825615894),(1446,2596388616234613303355701144576022),(1447,115457138711705834291388478),(1448,63475173286816934754680979),(1452,1139529467276443805),(1460,2040033),(1464,59156568563266547544185103954687098884),(1466,2393611563733162676467502080507924),(1468,15973589168),(1471,2535603290470878943056945564057636),(1474,140200686092433),(1479,314470321470415540720478142508),(1480,2150128559605231334346751075393563),(1490,106115557081245),(1491,9408965512753745215647),(1492,314474552120375782775898505247),(1502,1013428676904648840),(1505,287233222348656069942127542292),(1510,115457138711705835902189630),(1512,309517654471344368206515503124),(1518,1148556458747240655),(1519,123709555400911),(1524,14496743557),(1558,1117015317564457119),(1560,7674638254518985359493),(1564,115457138711704186634248239),(1576,1148555359436914878),(1580,1148557009576493229),(1590,556749474090244277097970156648469169831942),(1591,106393183302011025042898976),(1592,8523368657784785150088),(1593,136354073288905),(1595,604183655912936430039030988932),(1596,68916741666347340694462600),(1603,4665484109443757495728421985124487),(1605,4949472509843348838667799039115412),(1618,123709353525384),(1627,115457138711705835902189662),(1628,136354877857879),(1629,140204712829133),(1633,107599010100150317097787465),(1635,1067478469435760772),(1648,17114800357),(1652,9335065929974743072916),(1655,118757189001256),(1657,16711950551),(1658,125908041703600),(1672,118757927297159),(1676,2040021),(1680,14496727175),(1691,102762421346446116274118676),(1693,2596457949944125916191783693582358),(1710,114852638899398225093468189),(1727,118760477458565),(1731,1720444885033271361),(1734,16980582615),(1735,118760477474949),(1743,14093884498192760496193),(1745,869298093988085919),(1758,1013428677844263047),(1764,314468809833471633322033012780),(1769,140203236311206),(1770,14564368470),(1779,136349979156614),(1780,117111478452360),(1781,871548476862227118710610714641),(1783,255046176938117856474140295190),(1785,12618469214426132832278),(1797,871548476862218111511356252177),(1798,17114800341),(1801,9408974511706863960236),(1824,972894081436418245),(1825,120960574890117),(1830,4665484110048257434146167604781192),(1845,126034243351507530727178313),(1849,140200685994141),(1864,9408974511706864222412),(1867,107598678058758090038738980),(1870,8117414155483945795731),(1902,136350113390724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75a021c56b080d 0x1160f5853f00c2 0x163c4068c6f19e9 0xa1c4e487ad0a96) (w 0x5a4022819f0362 0xea049c56b04da 0x724084838d00aa 0x2e4400c875d012a)) (q (w 0x108409b813307c6 0x208c59a861d02ba 0x1f943f584f90f12 0x18040d481a70fde) (w 0x74c2dc8d3706c2 0x52416f80931322 0x22d40c38043135a 0x26840b4856b14ce))) (q (q (w 0x24744cd86cd1276 0x132444d80d90d5a 0x26bc0068967056a 0x364c2895500ea) (w 0xe8433080db07a5 0x259c07d823b0c86 0x90c40440198ad6 0x13240bb859f1322)) (q (w 0x112400c848101b2 0x22d443d80590aba 0x226c0b4819d005a 0x247403489af130a) (w 0x27f461681808033 0x189c0528203028e 0x73c03982f50c52 0x14fc23885db0066)))) (q (q (q (w 0x26441ad80d303d6 0xf240cf846d08d6 0x19dc0d08d37090e 0xd4c4b380d90992) (w 0x20344e888b5022a 0x215442b89e70fd2 0xb7c3a485fd109e 0x1a44d78019135a)) (q (w 0x226c4d081690ad6 0x3415a8985123a 0x8ec2c6400d92aa 0xd1c06282528033) (w 0x4042b5834503aa 0xf401dc4d717be 0x10e48e800d011a 0x10c01e80690075))) (q (q (w 0x36159891d001a 0x75a01dc443070d 0x1d6c48387a1044e 0x42408281350256) (w 0x1e1c510815d0206 0x1f403f807b0f16 0xa1c50787a70f5a 0xc11e404384da)) (q (w 0xb3c361833f0386 0x364356887b0086 0x47c01682c70902 0x5a418e8abb135a) (w 0x67c00289a11276 0x226c0c3856b0a7e 0x26bc2ae899b0d8a 0x136403b87a3116a))))) (q (q (q (q (w 0x1a1c62c402d801a 0xcfc56b832111ce 0x250a021c6d90102 0x5240eb8003099a) (w 0x1401683170086 0x3426c856b00ee 0xacc4c282b5123a 0x140e884128007)) (q (w 0xad42b580770a7e 0xacc0068003123a 0x5ea001c00d041a 0x11ec09f84bf0092) (w 0x2d4417a400d822a 0x1a44347811512ea 0x3342058de6805b 0x38417a40439342))) (q (q (w 0x2afa024c12d0252 0x12408883f105ea 0x368c01589908093 0xb745c782cf0c3a) (w 0x2a5c38782790e16 0x2a1c4f38857179a 0x1a9c2b5893b0fca 0xae37687490d8a)) (q (w 0x166480885b0791 0x152c2248ae31375 0xbd4039800d10f6 0xac0218975005a) (w 0x13444b386c50d4e 0x1d2437684c100b2 0x25540018269135a 0x254a015c1691336)))) (q (q (q (w 0x3443d854b0892 0x25d401682f500e6 0x1c3c42a87e90086 0xac184833d059e) (w 0x13444b386a70ad6 0x1d2437684c100b2 0x25540018269135a 0xfc2006c1691336)) (q (w 0x1cc05b8125010a 0x18bc220844910f6 0x259c00688b5011e 0x25540b484c109a2) (w 0xc13489ad0ad6 0xae0248002801b 0xac0068e73135d 0xad448e80030ad6))) (q (q (w 0x1d3c4d6400d8566 0x360068984805b 0x3426c82b50055 0x113c1ca8262801b) (w 0x135c6de404389b2 0x3426b802a80b3 0x12006c00d007a 0x1d60918de703a2)) (q (w 0x58c0bd808b1859 0xb545d28203087a 0x22d409f81190d36 0x51443d84490c5e) (w 0xbd4030807308f6 0x130436d8169024a 0x1a44d78269135a 0xac48e856b00ea)))))) (q (q (q (q (q (w 0x21ea03dc003001a 0x2e94014844902d6 0x22d4038853f0c5e 0x1ec08a83f10242) (w 0x13444d689af00ea 0x15ac13480690982 0xc0b4891d0056 0x25544c282b3001a)) (q (w 0xe0018039056a 0xad400184d90055 0x2c1c0de83a88007 0xe3ed8002801b) (w 0xd02014c5430635 0x299c193821d1556 0x15542ab89af116a 0x4bc07a8edc8057))) (q (q (w 0x21ac05a4069825a 0xcb443d844100e6 0x201c2818deb0b4a 0x15ac00f8351042a) (w 0x9a444d81870056 0x108c4aa819d116a 0x67445a831d0b2a 0x1f4c16b4075923a)) (q (w 0x1dc29f82c70386 0x15ac4bb807509ca 0xd9448e828d033a 0x111411c40758006) (w 0x153c3fb8b4b1052 0x108c21681750712 0x16544bb893b12aa 0x98400c81c280f7)))) (q (q (q (w 0x1ec03b886f0a7e 0x26bc173899b1972 0x264444d818700ea 0xa34134802b116a) (w 0x7c48e856b033a 0x66001836512ee 0x26b40488a4f056a 0x2e92015c00312ee)) (q (w 0x36583800d043a 0x7ca035c06b1db9 0xd8c0c184271612 0xdc4406842d094a) (w 0x213c42b89cb13ce 0x255449d85190bfa 0x155453885950846 0xc4bb89af0a86))) (q (q (w 0x5c2f2826e80eb 0x1dfc3e3828701be 0xf8c591861f041e 0x2d3c65b89011b92) (w 0x274c59a88630e1a 0x1fcc3fb8ae70ed2 0x24ec1c4842d0ff6 0x108c4aa86a71342)) (q (w 0x25dc2a185550b2a 0x5e13686ed0006 0x1c429f8ba50ffd 0x21ec22480171336) (w 0x140c283851500d6 0x25dc53889af12aa 0x3b7400884810006 0x1d444d80f1024a))))) (q (q (q (q (w 0xa200bc56b14ce 0x1c3c42789cb085a 0x49476e8011002e 0x108c4aa86a71276) (w 0x25dc2a185550b2a 0x3c44d786ed0006 0x15ac53380751136 0x59417b84aa8023)) (q (w 0x4fc23b80e90936 0x5c2818940802f 0x21ec06584490d12 0x1cc23b810f027e) (w 0x1a9c078801105ea 0x15542ca842312aa 0x1bb400189770a86 0x299c03a889b135e))) (q (q (w 0xbac4b340118ad6 0x299c4d780110053 0x25542b5800312ee 0x1943d8853e8023) (w 0xc82032c56b0c82 0x2e1450c83450442 0x167c220844910f6 0x266c21689cb100e)) (q (w 0x108c4aa856b00ca 0x2bc2032c59512ee 0x129c4cd86750c82 0x201c4e989cb085a) (w 0x16ec224859f1012 0x1d4032807310f6 0x1a9c3828519030e 0x165421189550ad6)))) (q (q (q (w 0x25dc00888b50aae 0x218c4e840658006 0x3a7453c406b95ce 0x143e98ba503a2) (w 0x1ac216899b00e2 0x155c2ca84230ad6 0x25dc0788125116a 0xcf40b080ae80d7)) (q (w 0x27ac0c5830910f6 0x1ac281808711d2 0x25dc211856b0a86 0x39ca035c8b50b2a) (w 0x60c0f940758ad6 0x14541c489e706e2 0x2b540ba8b4b100e 0x11240c58deb1086))) (q (q (w 0xa2040c6ed0aae 0x20443d807300d6 0x226c03a89af0a86 0x108c00888b500ca) (w 0xc4bb893b12aa 0x1a2008c6a70b2a 0x26fa014c9671406 0x19626185110ef2)) (q (w 0x15542a186ed0052 0xa653389af14e2 0x155c44d831d1575 0xc4bb8a71135e) (w 0x1ae27283b880d3 0x1a4035806512cd 0x26bc53885430dda 0x1dc01488b50aae))))))) (q (q (q (q (q (q (w 0x1a9c2b580110762 0x196a032c00312ee 0x15ac3208e130432 0x904248850080d3) (w 0x12c027814d0256 0xcfc39d81d70012 0x7e410c821b0cb6 0x1bf403482610386)) (q (w 0x1bc1a6884b04f6 0x14fc002800309ca 0x5242b5886f00ee 0x19c45ba404f80ea) (w 0x130c57580d90fde 0x1464027896708d2 0x155c03280751136 0x14fc0cf8029116a))) (q (q (w 0x15ac00883b100ee 0x1c1448e800312ee 0x4615a802b0d4e 0x24744d6819d0e8d) (w 0xa600189770022 0x4fc0658689002d 0x49417a807308ee 0x14644b3889b01e2)) (q (w 0x2d3a00bc5030a22 0x1c3c42789e7054e 0x26bc2aa85430dda 0xc4bb856b14ce) (w 0x40c01480170d4e 0x25dc3a3891d0022 0x4615a80110006 0x293c0ce87470031)))) (q (q (q (w 0x6648e800312ee 0x26642818167002d 0x226c0788143013e 0x218c406896705be) (w 0x108c19e8309169e 0xb3c48e856b0b2a 0x644d685550022 0x26bc2a1895505d6)) (q (w 0x1200bc00312ee 0xac443d81c500e6 0x5c45a810b1bd6 0x219443187b7101a) (w 0x26b419e8309169e 0x9b4175856b0032 0x255400882cf123a 0x155453885950846))) (q (q (w 0xc4bb89af0a86 0xad400c4017856a 0xc4bb89ad0122 0xb7c01a889a8033) (w 0x4448e80170032 0x1ac1418966802f 0xb7c44d801700ee 0x6400189770022)) (q (w 0x226c01a89af056a 0x2474008801905be 0x9ec1cc827e8023 0x4200bc4e5069a) (w 0x3941a140118566 0xa600f802c8033 0x64428c84fd1459 0xb603980888057))))) (q (q (q (q (w 0x3b7417180190251 0xd64c2820109c2 0x3294343837f0b69 0x14cc10080f1006e) (w 0x264a027c98509c2 0x9ac177406580ea 0x20fc14385c71322 0x2ab43f787e50ed2)) (q (w 0x11a406c84c513ee 0x314376803512ce 0xc2dd8977135e 0x25544d686a704da) (w 0x88c44d82cf063e 0xd1416083070436 0x26142b5834706f6 0x11201ac91d0022))) (q (q (w 0xc1c10d80350346 0xd14160837b10f2 0x444c2856b068e 0x1944b34035923a) (w 0xc7c01a804f001a 0x26140018977123a 0x261401e82b30022 0x14c41b2400d8022)) (q (w 0xd601089208023 0x243a022c0211229 0x153435740218042 0x3468c8020809f) (w 0xfec00740658566 0x34159803480d3 0x194001802505d6 0x208c59a81b480df)))) (q (q (q (w 0x1f943f5854d0aa6 0xe2430088a30c7e 0x11a42cb8259008a 0x338415980910a22) (w 0x94175800d00de 0x87a022c0650006 0x34001804516d2 0xc3da85848007)) (q (w 0x3455e82b3001a 0x3622d813c8007 0xc8a022c53b0629 0x1dc12b4065846e) (w 0x11442bb806480df 0xe94016406585a6 0x45406a8172805b 0x1cc092407589b2))) (q (q (w 0x166414886f28103 0x363414f40858006 0xc07b80848113 0x7468c829e810b) (w 0xc1168003010a 0xc17688ce810b 0xa740dd83048117 0xa5414d82750006)) (q (w 0xc056408d8522 0xa7c2cc808c811f 0x1c1435f80f7003a 0x3aa042c003010a) (w 0x212a046c00304ee 0x5fc0be80a30296 0x21668c80848127 0x8cc02080e3001d)))))) (q (q (q (q (q (w 0xa4442882ed005e 0x1894379808310d2 0x295a017c0030b32 0x10600184c10d7e) (w 0x1dc02f88bb05e1 0x20e0018599048e 0x20c02084c912cd 0x20a020c0850982)) (q (w 0x5e405c408389b2 0x9d414b82170586 0x14fc02f825f008e 0x166435f8061022e) (w 0xbc204ac003053a 0x26ba04bc00f00da 0x24cc1988097012a 0x1afc2d580410106))) (q (q (w 0x8b40018599010a 0x1060018025005e 0xa6c40480cd05f1 0x97c43d82751c16) (w 0x25c030853f044a 0xb6c4aa83310992 0xa742d5889b0106 0x1b644b386a50a22)) (q (w 0xbc116874f0082 0x942cc80850d7e 0xcd410140418006 0x17c40981cd10a2) (w 0x20e00180610a7e 0xb9402f81cf10a1 0x20c007809700da 0x102041c0030b56)))) (q (q (q (w 0x2472020c333053e 0xc0208095803a 0x3e40c881528083 0x144426185550622) (w 0x24c12f40a38122 0x14fc2468113102a 0x1dc0cd809704ba 0x166435f85ab01da)) (q (w 0x289c70540938006 0x3444095887b0422 0xcc404b80610226 0x24c4aa84f11266) (w 0x165435f85990b56 0x130c2348a0d116a 0x26bc01480910a22 0x16ec04289670146))) (q (q (w 0xa7c0018041093e 0x10600180950666 0x1ed411680850a71 0x102049c0410006) (w 0xac44640958f6a 0x131c1c48555053a 0x251c4b5874f056e 0x9404284830042)) (q (w 0x860018ce111e6 0x29617580a30b09 0x14fc02f8047065d 0xac03081130a96) (w 0xa742d5889f012e 0x1b3c00e86bf0b32 0x944ac83890e9e 0x9c670899f11e6))))) (q (q (q (q (w 0x22e415b80030082 0x29401a874f141a 0x11a4261851119c2 0x24c04a86cf0042) (w 0xc02088f3004a 0x34843a8800e8043 0x9201ac00301de 0x2644ae40418122)) (q (w 0xbf2023c021010a 0xc14b40938006 0x266001829a812b 0x38a056c0030529) (w 0xc07940af8006 0x2de00180fe816b 0x1ad205cc00304ed 0xc52c40c58006))) (q (q (w 0x33e00186c08197 0xa4a069c0030d7d 0xc13a40d58006 0x36e001830081b3) (w 0x1b9a06fc003110d 0xc52540e18006 0x396001872681c7 0x1fe2074c0030e6d)) (q (w 0xc3cd40eb8006 0x3c6001881c81db 0xa42079c00310a1 0xc43e40f58006) (w 0x3ee001888481f3 0x22a207fc0030c11 0xc45b41018006 0x42600185f8820b)))) (q (q (q (w 0x1d8208cc00311a1 0xc46a411f8006 0x4ce00188da8247 0x23c209bc003082d) (w 0xc47b413d8006 0x50e00188f8827f 0x23f20a3c00311f5 0xc46341498006)) (q (w 0x53600189028297 0x3720a8c0030799 0xc48240dd8006 0x576001877a82a7) (w 0x3f20afc0030ea1 0xc21d40fd8006 0x58e001892a82c3 0x24c20b2c0031259))) (q (q (w 0xc07341678006 0x5a6001893281cf 0x1dd20b5c0030945 0xc3be416f8006) (w 0x5ce001843282e3 0x3da0bbc00316e1 0xc02840f78006 0x5e600182a080a3)) (q (w 0x3220bdc0030459 0xc2a240c98006 0x5fe001834a82fb 0x10d20c0c00311dd) (w 0xc07741838006 0xc6001803081df 0x4c20c3c0030d3d 0xc1d141318006)))))))) (q (q (q (q (q (q (q (w 0x66e00185988317 0x50200ec0030039 0xc29741418006 0x16e001805a833b) (w 0x4a0cfc0030365 0xc0d640138006 0x68e00185aa8343 0x9f20d3c0030539)) (q (w 0xc17241a98006 0x5560018154835b 0x9720d7c00305e5 0xc0ec41b18006) (w 0x6d600189648367 0x31a0c7c003031d 0xc19840c78006 0xe00183488377))) (q (q (w 0x92017c02f02f5 0x2440bd801d0112 0x2612017c02f008e 0x22ea044c21f03de) (w 0x25c030805f09ae 0x6f60cd80d30346 0x11a405384c10259 0x70e22f8934814f)) (q (w 0x25545d387471785 0x29c4d781c302d2 0x9444d891d0a3e 0x3340448b69037a) (w 0x25404c82c1058a 0xc0c12f804b01b2 0x25c030853f00be 0x34c00e81a70346)))) (q (q (q (w 0x1a942f18021010a 0xbe01780470336 0x7401780210275 0x4a2017c02f007a) (w 0x4cc147800f015e 0x9c4c2404b8c46 0x86017802112fe 0x5f402886450405)) (q (w 0x22c201899b010a 0x5ec0488625004a 0xf404281ba80a3 0x100c4cd836f0db6) (w 0x13040258e4080bf 0x22d442a87e9090a 0x147c20282db138a 0x210444d835b0c4e))) (q (q (w 0x34c0cd81a70366 0x16f423486a5010a 0xf45b48065135e 0x11c028805f004a) (w 0x845b4802f1336 0x8400e8b69123a 0xbe01a887a8043 0x255201ac0d90405)) (q (w 0x135c024404796d2 0x14600e890e8093 0x7e416181c10191 0x840a5813d029e) (w 0x17c093800e80bf 0x6da02fc0f7028e 0x3dc23980cf0086 0x840a580450087))))) (q (q (q (q (w 0x19402f81b680cb 0x8423980cf01ee 0x21c268804280bf 0x3572021c0210296) (w 0x844c8889b0d46 0x22d4187871080cb 0x1b24032884f13ce 0x52c281872905f6)) (q (w 0x22614f8042810b 0x5ec04480851239 0x2145ac805e810b 0x1a02fc47309a2) (w 0x17c01240858fce 0x4fa02fc967130a 0x363c63b80750d22 0x3ac00184d1022a))) (q (q (w 0x8423980cf01ee 0x1394025407592ce 0x17c03a80248113 0x2dc0cf809880bf) (w 0x298463c4075819e 0x1dc09580af016a 0x5da045c02109b2 0x99463840958f2e)) (q (w 0x67c04b853f01ea 0x45c08883f1016a 0x26626c80770116 0x168440486751cd5) (w 0xb2a053c4c915be 0x22d443d811501f2 0x2644aa40b78326 0x36c02d80e48193)))) (q (q (q (w 0x3bc281851102f6 0x3bc0c680b681a7 0x34e0698984816f 0x3e406dc2f50249) (w 0x29c2ae88b5022a 0x3bc06480b701a6 0x2644364805f0902 0x1ca44c282fb0622)) (q (w 0x322069c021053e 0x32602f829f0902 0x20643ad85c70129 0x34402a89c70f66) (w 0x7c43d7880901ae 0x144c35484491c16 0x2561b084c90322 0x118c007844103bd))) (q (q (w 0x49406680af016a 0x2aa066c22500e6 0x1fc31e822f046a 0x1543ac88e5106a) (w 0x193425f83830786 0x228c36d867508ce 0x20dc4f387d11336 0x35c06886010eee)) (q (w 0x204440488071016 0x112470581f1012a 0x1aa44d080cd10f6 0xd8426481910a26) (w 0x22d401081151322 0x29c2a5855d0ab2 0x226c28981910192 0x1b242cb829f01a6)))))) (q (q (q (q (q (w 0xbec02f89910622 0x1560108729130a 0x17e2d2885b0849 0x80a02ac0551239) (w 0x4f405682c90342 0x1fe0d6800f015e 0x2b202ac05512ed 0x5cc07b800f033e)) (q (w 0x29e0cf800e812b 0x1f6170807d0da5 0x1f72055c19f0a7d 0x152057ccc3124e) (w 0xb6c02e4055803a 0x943ed805480bb 0x326010899080ab 0x11d408d8c73002d))) (q (q (w 0x108c09480e102e2 0x5e07b849f0982 0x5c413d8399001d 0xd34721826301c2) (w 0x1e3c63640d389ca 0x281411881cb07c6 0x82c03c84490ff6 0x255421683890c02)) (q (w 0x5c41e844101a6 0x127c28185090a2e 0x16e42cb85430aaa 0xc4444d81911342) (w 0x15445a810b123a 0x130414c8422802f 0x42c00b821500f3 0x3dc0648543116a)))) (q (q (q (w 0xc4407e889b0322 0x25200bc055123a 0x125c17f825b01e6 0x16941f7844110f6) (w 0x25542118329100e 0x64418880170112 0x3dc07e889b123a 0x259c02a85430aaa)) (q (w 0x5e02a817b0122 0xf7c044c3eb000d 0x8403b834d18e6 0x4241f7802e81af) (w 0xf1c06b89550846 0xbe01080f7019e 0x2ee44d85190175 0x218c00a880d005e))) (q (q (w 0x1542a185551b3e 0x28c4b386a30e0a 0x3243638017123a 0x3dc03c401580aa) (w 0x80c06c816e802f 0x1e603881b101e6 0x16441fa841b0755 0x89c0e78645049a)) (q (w 0x3cc02f8a1d0f86 0x2544aa8449059e 0x125c030807710f6 0x644188801700f2) (w 0x3f444d891d1336 0x542a18555093e 0x2440bd896700aa 0xd4091401780aa))))) (q (q (q (q (w 0x21ea01ac0710362 0x1cc2608a0307de 0x2ec2408035005e 0x266c6c38863101a) (w 0x1542a18555123a 0x28c241402f8e0a 0x154363802f123a 0x5406480170d46)) (q (w 0x1c8200bcd19002b 0x11043308005023e 0x169411280730a06 0xfbc0c880010b42) (w 0xca409888070ea6 0x1a2c34884c11406 0x30457b8a150622 0x5c31d8483121e))) (q (q (w 0x5402080c50aaa 0xeba000c055093e 0x95453a8197039a 0x62c12480e9033e) (w 0x166c06f87f5026e 0x1dc4268519057e 0x251c34883110372 0x130c26386e5121e)) (q (w 0x1554363849f0982 0x1e0438280c5004e 0x37cc53a402f8042 0x62c09f819f0206) (w 0x84348807701de 0x1b1c051888c80bf 0x13bc02f86e48147 0x1e0c05f405f818a)))) (q (q (q (w 0xf8c16882710216 0x65431c8b8f094a 0x180430a83890abe 0x251c241895f12c6) (w 0xffc051805f014a 0x218c4e98ac3101a 0x361c1a7885f10c2 0x1d2437685550d8e)) (q (w 0x17e01087810b2e 0x29445284ef0095 0xbc02f890f02ae 0x5c3a480550d8e) (w 0x212000c001002a 0x125434c847506da 0xa7c000401581c2 0xbe15b8000802f))) (q (q (w 0x5c0178161123d 0x2160a686de80bf 0x1a3c10d81190381 0x138c36f8153010a) (w 0xf8a042c02101ee 0x15c0d2855f0166 0x1f3440b8def15ce 0xba40f081c71056)) (q (w 0x131c30185b90aaa 0x243430a86390712 0x1a8c48c8909010a 0x245401389170c06) (w 0x15402f802f0042 0x2292000c0170002 0x130c27781570096 0x18fc2c28749121e))))))) (q (q (q (q (q (q (w 0x243c1ab8917123e 0x4017891502c2 0x1542aa8017004e 0x1a7463b40018042) (w 0x600e8000802f 0x152017c4c312cd 0x29a000c0010152 0x22c1ce83030222)) (q (w 0x8c22f826300ee 0x1b4147402389ae 0x264202ac129025e 0x15e010800116d2) (w 0x5040038059001d 0x7f4065840d035a 0x2fa4142405989ae 0x4540ae805f825a))) (q (q (w 0x1bc011408589ae 0x1c6c22887e28047 0x4aa005c0f30016 0x2c133406f87e2) (w 0x135402c80f30466 0x1f6c48e400b89ae 0xe40004059803a 0x401e800a8073)) (q (w 0x3ac6bf8c768117 0x38c4b380cf08e6 0x6d2051c02109ae 0xfc15e83e30f32) (w 0x1a8c2dc8e971986 0x81c0da403f85b6 0x20cc5bf8bd10f26 0x7cc117861d1986)))) (q (q (q (w 0x30e42b38561007e 0x206c19c8d870c9a 0x21543e2878913ce 0xd840328859109e) (w 0xb6c02380a30a3e 0x226c01181850626 0xf436489a1116a 0x165c02b80390002)) (q (w 0x22c0bd874b0dda 0x401e808500b2 0x2954012403992ee 0xe60008039018a) (w 0x2aa01fc3f10971 0x9242a5803f00da 0x1f144f383391b0e 0x266c0328859109e))) (q (q (w 0x11c05186010a3e 0x22d401181850626 0x2140bd874b05b6 0x2c02c889b09ae) (w 0x401e80570092 0x2e0008cf30072 0x13a44b886011291 0xe40058977004e)) (q (w 0x152005c00100ae 0x34a011c4e101ee 0x12740188cc708be 0x3dc270801119d2) (w 0x39c14240318042 0xe60d68edd02d6 0xfe0108233131d 0x1264aa8a070095))))) (q (q (q (q (w 0xe40748093007d 0xfe28f805c8073 0x3c076864f0285 0x1d406780950032) (w 0x5ec00880d28033 0x98a008c45f093e 0x117c0bf83bf0112 0x8426e803d0097)) (q (w 0x4601e80110e0a 0x22d202ac09112cd 0x226c4b384050092 0x16541d8801102aa) (w 0xc2008c001007a 0xe142564059893e 0x8ac0ca846714a2 0x1e3c4e98ac30302))) (q (q (w 0x140c2868521026a 0x13b4432885f10c2 0x1e740c281dd1752 0xc4416d85650216) (w 0x268444d8047116a 0x5ec37686a30e96 0x33c011803700b2 0x401e86c700ae)) (q (w 0x17600580110b2e 0xaa415185791279 0x19623485b9017a 0x266c01c803f1135) (w 0x11a406184c500ca 0x1a8c3a58967008e 0x17402a87050dda 0x2c36380570022)))) (q (q (q (w 0x45b48001007a 0x8426e804a8017 0xe600e891c8023 0x60008b690016) (w 0x17c1f880b519dd 0x1dc035400b82ba 0x9405889ae807f 0x1dc6f440478002)) (q (w 0x27444d855700f6 0xc408580fd130a 0x32e400f80e3116a 0x3242f18047093e) (w 0x7e000848102f6 0xc60cf81790291 0x26bc0b38cbb0919 0xc476e40478002))) (q (q (w 0x38c03b84e50256 0x6b400b40318902 0x321a00bc02102de 0x80c05081cd0ade) (w 0x44c03080d90342 0x2540b7814d015a 0x7c07180468097 0x1a00fc17b0902)) (q (w 0x17840d4873b055a 0x1b6406580c7031e 0x26bc2f185bf0666 0x26bc08280010042) (w 0x5ec00f89670082 0x16040b2401f8002 0x40411f8045000e 0x51c03740079976)))))) (q (q (q (q (q (w 0x1dc53e809901ee 0x4742a3404592ee 0x375400180430296 0x110461883f08007) (w 0x2dc07785a7024a 0x15608a80cc808f 0x6ac30f83b30411 0x1e9441c8229049e)) (q (w 0x22d418781390672 0xb6c0c885a700aa 0x89403980471136 0x209401d8e0b10f6) (w 0x60c3e087cf1012 0x259c28883610992 0x1144aa86010006 0x165c2f185950e9e))) (q (q (w 0x32400f86a30e0a 0x1b344bb89af1342 0x135c00540038002 0xe4bb8003130a) (w 0xa2201bc0cf006d 0x8431a82230c32 0x2b9c2a584ac8077 0x322c41585ad08ce)) (q (w 0x18dc32384b10e02 0x26bc06785e31972 0x844aa8389001a 0x444c240458002) (w 0x43c0cf8096808f 0x3bc04d81251dba 0x67c178405580ee 0x1760898edd00af)))) (q (q (q (w 0x1d3c2a9838f0055 0x12e02d804a8057 0x16e077808f01b5 0x64c5a5854b02c5) (w 0x7dc016809f10f6 0x26bc1d281af0656 0x40c76e80750002 0x4ba016c95500b6)) (q (w 0x17e260807701ee 0x16b406a8739030d 0x103c095820308fe 0x24026864907d2) (w 0xebc0f189db0702 0x2f740d88bbd0606 0x1dc2df845f04c6 0x44d787050042))) (q (q (w 0x130c4c280098092 0x178c1d8805f12ce 0x1304001849f003e 0x3402286588093) (w 0x22d401d810b02fe 0x33c011c023002e 0x1804262896701c6 0x130402489550846)) (q (w 0x7c38280c90b72 0x13f4332403b8006 0x155c01f889b0a32 0xec001801f0e9e) (w 0x1c140238031116a 0x92c19c403f803e 0x1f9418587c503fe 0x3441af807d0d66))))) (q (q (q (q (w 0x28bc1f1876f0eba 0x13c2888469088e 0x1a8c0c8874f05b6 0x11841ad8e4c808b) (w 0x11e03b80cd044a 0x1fcc4e9816d136d 0x4341c881ed0952 0x12628884690b72)) (q (w 0x226c03b805d008d 0x124022887b00aa 0x15444d82db0056 0x1d3c2888a0d116a) (w 0x7c35185b90b2e 0x178c65c849f0192 0x259c234803b1342 0x22026c003007e))) (q (q (w 0xfc0268985140e 0x127c00f85e30762 0x13d421640098006 0x155c69d8175015e) (w 0x127c2dc810b031a 0x255430085e31972 0x20201fc0010e9e 0x382c399887b0206)) (q (w 0x274c573880d0e1e 0x2bc11c88251056 0x14640158191009e 0xb4025889b059e) (w 0x165c3a7803f116a 0x127c00f86a30b72 0xec4d785e31972 0x25541c480c90c02)))) (q (q (q (w 0x407b80030012 0x26142708022805b 0x16e406780f7005a 0x1804001801f0e0a) (w 0x8e064800912aa 0x228c00d851f01b9 0x94441288370bee 0x7b408382a9127a)) (q (w 0x8c4b38469017a 0xec00489550c02 0xc00f80c90b72 0x6fc04381508007) (w 0x11dc04681e51ba6 0x33c01a82bb00ce 0x2e400c40098002 0x1b4030828f001e))) (q (q (w 0x345bc8e908033 0x6e0108641055e 0xb5423d81450405 0x6741f8800f0342) (w 0x1b5c00981ad015a 0x40778977135e 0x1cc705887a8027 0x3a43b180711012)) (q (w 0x13241b08013059e 0x264402184830942 0x26b43a7806312aa 0x261436b8641018e) (w 0x266c4d78977064a 0x4e01080010006 0x2a00fc4c10015 0x1fa005c9771baa))))))))) (q (q (q (q (q (w 0x80c19b81d10582 0x89403881b1000a 0x168443d854b00e6 0xd843b188091c16) (w 0x146400f800b0906 0x4c44d82db0322 0x255406389ad0e9e 0xc940318641130a)) (q (w 0xc4cd86d71322 0x840008977135e 0x3ec0788c50800b 0x3fc03c86bb0332) (w 0x139415d80150252 0x1b5c018800900ee 0x407b80cf135e 0xe0c0858b4c8013))) (q (q (w 0x79402d8dd3116a 0x23409081930892 0x1cc007806910f6 0x26bc01a806d00c2) (w 0x255407b80cf0052 0x266c24f80090846 0x142ca83330006 0x492005c0010042)) (q (w 0x80c06c80751dba 0x1c00c80710362 0xc4cd89af01ee 0x1e000800b0666) (w 0x7940f384b31ba5 0x33c03c808300c2 0x1a8c33640138c82 0x42c2ab8013135a)))) (q (q (q (w 0x226c0c88007116a 0xccc00484230016 0xc4cd89af1322 0x140148595093e) (w 0xf6a003c0210002 0x56c1c18809061a 0xb6c2a58c730cfe 0x226c6288b3d0322)) (q (w 0x6c40d78b03102a 0x1b3c36b807700e2 0x283445a89910d52 0xa424f80410a22) (w 0x1c2418469005e 0xc4cd8641000a 0x260108001135e 0x1cc0af8edd0259))) (q (q (w 0x20dc4048e0b10f6 0x26444aa84f11146 0x1042888a0d116a 0x16540178029093e) (w 0xc003848308d2 0x1e0048021000a 0x4439f8245002d 0x1b5c02c8641001a)) (q (w 0x5fc27080f7019e 0xccc01b80f701fe 0x14001899b135e 0x260008007130a) (w 0x226a005c0771481 0x10740ac819d01de 0x9140c4800b12aa 0xc8c19d887b0a96))))) (q (q (q (q (w 0x8dc112810b061e 0x6c5ee89db116a 0x19040fd82af001a 0x26bc4cd86d71322) (w 0x120c00389850d9e 0x127c00483650006 0xe0008021000a 0x1600084810f7d)) (q (w 0x21fc02389450199 0x5ac44f802b008a 0x3c0198061000f 0x3140d681410b62) (w 0x267c2dc86cd1352 0x26543548041004e 0x25ac2348a0d1172 0x12d41ac86e90426))) (q (q (w 0x2da44c487db000a 0x2601080010006 0x256422486010555 0x14c039807710fe) (w 0x2e0108001132a 0x1aa42dc89a9000d 0x1242348a0d1172 0x1ba41098009059e)) (q (w 0x2c4ca80410d9a 0x25ac3ed84b506b2 0x267c5b48989000a 0x840008003004e) (w 0xa3c0898056800f 0x283445c800b000e 0x25ac25a835908d2 0x1ba40128213000a)))) (q (q (q (w 0x165c5b489890fb6 0x40018027133e 0xe00180c50e4a 0xe2002c01d1241) (w 0x1c9449040078006 0x40018007018a 0x1e14f8003803a 0x14004c2b70005)) (q (w 0x383401c40058002 0x142002c009000a 0x1a002c0050012 0x314384400b8fb6) (w 0x9cc4c1890d1242 0x245c48a80410e0a 0x2c4888007004e 0x8400180050012))) (q (w 0x74001803d0002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h27 h28 h60 h76 h80 h81 h91 h116 h120 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3739,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1073 85),(R u37 Z1912 37),Z2650⟩,⟨⟨Z264,Z3940,Z264,Z264⟩,(R u28 Z1299 28),Z2117,(R u121 Z2930 121)⟩,⟨⟨Z510,Z4045,Z510,Z510⟩,Z1545,Z2325,(R u121 Z3150 121)⟩,⟨⟨Z776,Z4135,Z776,Z776⟩,Z1763,Z2424,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1110 85),(R u37 Z1961 37),(R Z2776 u56 56)⟩,⟨⟨Z343,Z3961,Z343,Z343⟩,(R u28 (R u27 Z1342 27) 28),Z2188,Z2946⟩,⟨⟨(R u76 Z600 76),Z4078,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1583,Z2349,(R Z3207 u128 128)⟩,⟨⟨Z896,(R Z4156 u60 60),Z896,Z896⟩,Z1808,Z2458,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3835,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),Z2011,(R u120 Z2837 120)⟩,⟨⟨Z429,Z3993,Z429,Z429⟩,(R u85 Z1475 85),Z2223,(R u121 Z2982 121)⟩,⟨⟨Z647,Z4100,Z647,Z647⟩,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2375,(R Z3260 u128 128)⟩,⟨(R Z932 u81 81),Z1839,Z2541,Z3615⟩⟩,⟨⟨⟨Z174,Z3883,Z174,Z174⟩,Z1222,(R u120 Z2056 120),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u76 Z486 76),Z4025,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1520,(R u76 Z2262 76),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩,⟨⟨Z717,Z4117,Z717,Z717⟩,Z1726,Z2398,Z3329⟩,⟨Z1012,(R Z1870 u116 116),(R Z2593 u116 116),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u101 Z1933 101),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z288,Z3946,Z288,Z288⟩,Z1319,Z2140,(R u121 Z2934 121)⟩,⟨⟨(R u27 Z529 27),Z4065,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1553,Z2333,Z3172⟩,⟨⟨Z785,Z4140,Z785,Z785⟩,Z1773,Z2428,Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R u120 Z2792 120)⟩,⟨⟨Z353,Z3969,Z353,Z353⟩,(R u28 (R u27 Z1349 27) 28),Z2194,(R u57 Z2954 57)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4082,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,Z1595,Z2361,Z3211⟩,⟨⟨Z903,Z4160,Z903,Z903⟩,Z1812,Z2462,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2029,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z447 65),Z4001,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1487 85),Z2234,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z657,Z4104,Z657,Z657⟩,Z1659,Z2380,Z3267⟩,⟨(R u27 Z954 27),Z1844,Z2553,Z3635⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3897,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 Z1227 120),(R u57 Z2067 57),(R u57 Z2916 57)⟩,⟨⟨Z492,(R Z4031 u60 60),Z492,Z492⟩,Z1530,Z2266,(R (R (R Z3104 u92 92) u116 116) u128 128)⟩,⟨⟨(R Z721 u80 80),Z4122,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1732,Z2406,Z3339⟩,⟨(R Z1036 u92 92),(R u101 Z1891 101),Z2600,Z3710⟩⟩⟩,⟨⟨⟨⟨Z35,Z3764,Z35,Z35⟩,(R u21 Z1085 21),(R u101 Z1937 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z300,Z3952,Z300,Z300⟩,Z1333,Z2161,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z542 76),Z4069,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u27 Z1560 27),Z2341,Z3182⟩,⟨⟨Z793,(R Z4145 u60 60),Z793,Z793⟩,Z1785,Z2433,Z3475⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R u101 Z1987 101),Z2796⟩,⟨⟨Z402,Z3973,Z402,Z402⟩,(R u27 Z1367 27),Z2203,(R u121 Z2974 121)⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,(R Z1605 u91 91),Z2367,Z3234⟩,⟨⟨Z922,Z4167,Z922,Z922⟩,Z1818,(R (R Z2485 u80 80) u128 128),Z3572⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,Z1213,(R u120 Z2045 120),Z2851⟩,⟨⟨Z466,Z4013,Z466,Z466⟩,Z1504,(R u76 Z2253 76),(R u121 Z3026 121)⟩,⟨⟨(R Z669 u69 69),Z4108,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),Z2386,Z3317⟩,⟨Z972,Z1855,Z2566,Z3654⟩⟩,⟨⟨⟨Z183,Z3906,Z183,Z183⟩,(R u57 (R u27 Z1248 27) 57),(R u57 Z2080 57),(R u57 Z2922 57)⟩,⟨⟨(R u76 Z498 76),Z4036,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1537,Z2270,(R u57 Z3112 57)⟩,⟨⟨Z749,Z4126,Z749,Z749⟩,Z1752,Z2413,Z3352⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1896 101),Z2618,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1106 85),(R u101 Z1941 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3956,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1337 u92 92),Z2167,(R u121 Z2942 121)⟩,⟨⟨Z551,Z4073,Z551,Z551⟩,(R u27 Z1570 27),Z2345,Z3201⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4149,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1798,Z2443,Z3496⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3824,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R u101 Z1997 101),Z2823⟩,⟨⟨Z406,Z3980,Z406,Z406⟩,Z1447,Z2219,(R u121 Z2978 121)⟩,⟨⟨(R Z640 u5 5),Z4090,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1630,Z2371,Z3254⟩,⟨Z926,Z1824,(R u57 Z2490 57),Z3591⟩⟩,⟨⟨⟨Z160,Z3879,Z160,Z160⟩,(R u120 Z1217 120),(R u120 Z2049 120),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z478,Z4020,Z478,Z478⟩,Z1515,(R u76 Z2258 76),(R u121 Z3037 121)⟩,⟨⟨Z678,Z4113,Z678,Z678⟩,(R u101 (R u65 Z1704 65) 101),Z2390,Z3322⟩,⟨Z989,Z1866,(R Z2589 u116 116),Z3663⟩⟩,⟨⟨⟨Z190,Z3910,Z190,Z190⟩,(R u121 Z1280 121),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z502,Z4041,Z502,Z502⟩,Z1541,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨⟨(R Z771 u80 80),Z4131,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1756,Z2417,Z3410⟩,⟨(R u85 Z1062 85),Z1905,(R Z2643 u116 116),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1913 37),Z2651⟩,⟨⟨(R Z270 u5 5),Z3941,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u28 Z1300 28),Z2135,(R u121 Z2931 121)⟩,⟨⟨Z512,(R Z4047 u60 60),Z512,Z512⟩,Z1546,Z2329,Z3155⟩,⟨⟨Z779,Z4136,Z779,Z779⟩,Z1765,Z2425,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),(R u37 Z1962 37),(R Z2777 u56 56)⟩,⟨⟨Z344,Z3963,Z344,Z344⟩,(R u28 (R u27 Z1344 27) 28),Z2191,(R u57 Z2951 57)⟩,⟨⟨(R u76 Z606 76),Z4079,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1587,Z2356,(R Z3208 u128 128)⟩,⟨⟨Z898,(R Z4157 u60 60),Z898,Z898⟩,Z1809,Z2459,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3837,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),Z2016,(R u120 Z2838 120)⟩,⟨⟨(R u65 Z434 65),Z3995,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1481 85),Z2224,Z2999⟩,⟨⟨Z648,Z4101,Z648,Z648⟩,(R (R Z1656 u80 80) u128 128),Z2376,(R Z3261 u128 128)⟩,⟨(R Z934 u81 81),Z1840,Z2545,Z3618⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3885,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u120 Z1223 120),(R u120 Z2057 120),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u76 Z488 76),Z4026,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1521,Z2263,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R Z718 u80 80),Z4118,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1727,Z2399,Z3331⟩,⟨Z1016,(R u37 (R Z1888 u5 5) 37),Z2594,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z293,Z3949,Z293,Z293⟩,Z1320,Z2141,(R u121 Z2935 121)⟩,⟨⟨(R u27 Z531 27),Z4066,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1554 27),Z2336,Z3179⟩,⟨⟨Z786,Z4141,Z786,Z786⟩,Z1774,Z2429,Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3791,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R u120 Z2793 120)⟩,⟨⟨Z377,Z3970,Z377,Z377⟩,(R u27 Z1353 27),Z2195,(R u57 Z2955 57)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4083,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1599,Z2362,Z3213⟩,⟨⟨Z904,Z4161,Z904,Z904⟩,Z1813,Z2472,Z3568⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,(R Z2034 u56 56),(R u120 Z2842 120)⟩,⟨⟨Z455,Z4003,Z455,Z455⟩,(R u85 Z1488 85),Z2250,(R u57 Z3013 57)⟩,⟨⟨Z660,Z4105,Z660,Z660⟩,(R u37 (R u1 Z1666 1) 37),Z2382,Z3268⟩,⟨(R u27 Z956 27),Z1845,Z2562,Z3644⟩⟩,⟨⟨⟨Z179,Z3900,Z179,Z179⟩,(R u120 Z1228 120),(R u57 Z2070 57),(R u57 Z2917 57)⟩,⟨⟨Z495,Z4032,Z495,Z495⟩,Z1532,(R u76 Z2267 76),Z3105⟩,⟨⟨(R Z723 u80 80),Z4123,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1737,Z2409,Z3341⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1892 101),Z2607,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1086 21),(R u101 Z1938 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z305,Z3953,Z305,Z305⟩,Z1334,Z2164,(R u121 Z2939 121)⟩,⟨⟨(R u76 Z543 76),Z4070,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1563,Z2342,Z3183⟩,⟨⟨Z797,Z4146,Z797,Z797⟩,Z1791,Z2434,Z3489⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,(R u21 Z1144 21),(R u101 Z1988 101),Z2797⟩,⟨⟨(R Z403 u80 80),Z3974,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u28 (R u27 Z1395 27) 28),Z2214,(R u121 Z2975 121)⟩,⟨⟨Z619,Z4087,Z619,Z619⟩,Z1606,Z2368,Z3235⟩,⟨Z923,Z1819,(R (R Z2486 u80 80) u128 128),Z3577⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,Z1214,Z2046,Z2852⟩,⟨⟨Z469,Z4015,Z469,Z469⟩,Z1507,Z2254,(R u121 Z3027 121)⟩,⟨⟨(R Z670 u69 69),Z4109,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),Z2387,Z3318⟩,⟨Z981,Z1857,Z2567,Z3656⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3907,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z499 76),Z4038,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1538,(R u37 Z2290 37),(R u57 Z3117 57)⟩,⟨⟨Z762,Z4127,Z762,Z762⟩,Z1753,Z2414,Z3372⟩,⟨(R u21 Z1044 21),(R u101 Z1898 101),Z2639,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3778,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1107 85),Z1958,Z2753⟩,⟨⟨Z331,(R Z3958 u60 60),Z331,Z331⟩,(R Z1338 u92 92),Z2168,(R u121 Z2943 121)⟩,⟨⟨(R Z564 u91 91),Z4074,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u27 Z1571 27),Z2346,Z3204⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4151 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1799,Z2448,Z3510⟩⟩,⟨⟨⟨Z113,Z3825,Z113,Z113⟩,(R u85 Z1159 85),(R u101 Z1998 101),Z2824⟩,⟨⟨(R u1 Z408 1),Z3981,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1449 21),Z2220,(R u121 Z2979 121)⟩,⟨⟨(R Z643 u5 5),(R Z4097 u60 60),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1634,Z2372,Z3257⟩,⟨Z927,Z1830,Z2511,Z3598⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3880,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u120 Z1218 120),(R u120 Z2051 120),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z479,Z4022,Z479,Z479⟩,Z1516,(R u76 Z2259 76),(R u121 Z3039 121)⟩,⟨⟨Z683,Z4114,Z683,Z683⟩,Z1712,Z2391,Z3325⟩,⟨Z992,(R Z1867 u116 116),(R Z2590 u116 116),Z3665⟩⟩,⟨⟨⟨Z258,(R Z3915 u60 60),Z258,Z258⟩,Z1288,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,Z1542,(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨⟨(R Z772 u80 80),Z4132,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1758,Z2418,Z3412⟩,⟨(R u85 Z1064 85),(R u37 Z1906 37),(R Z2644 u116 116),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u37 Z1915 37),Z2657⟩,⟨⟨Z284,Z3943,Z284,Z284⟩,Z1305,Z2138,(R u121 Z2932 121)⟩,⟨⟨(R u27 Z524 27),Z4048,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1550,Z2330,Z3158⟩,⟨⟨Z780,(R Z4138 u60 60),Z780,Z780⟩,Z1770,Z2426,Z3454⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,(R u37 Z1969 37),(R u120 Z2790 120)⟩,⟨⟨(R Z349 u69 69),Z3966,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 (R u27 Z1346 27) 28),Z2192,(R u57 Z2952 57)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4080,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1588,Z2358,Z3209⟩,⟨⟨Z899,Z4158,Z899,Z899⟩,Z1810,Z2460,Z3550⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3840,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1171 85),Z2022,(R u120 Z2839 120)⟩,⟨⟨(R u65 Z437 65),Z3997,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1482 85),Z2225,(R u57 Z3010 57)⟩,⟨⟨Z650,Z4102,Z650,Z650⟩,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2377,(R Z3262 u128 128)⟩,⟨Z936,Z1842,Z2547,Z3619⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3886,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1225,Z2059,(R u57 Z2914 57)⟩,⟨⟨(R u76 Z489 76),Z4027,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1527,(R u76 Z2264 76),(R (R Z3102 u92 92) u116 116)⟩,⟨⟨(R Z719 u80 80),Z4119,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1728,Z2401,Z3333⟩,⟨Z1018,(R u101 Z1889 101),Z2595,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),(R u101 Z1935 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1331,Z2142,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z532 27),Z4067,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u27 Z1558 27),Z2339,Z3180⟩,⟨⟨Z787,Z4142,Z787,Z787⟩,Z1775,Z2430,Z3463⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1132 21),(R u101 Z1985 101),(R u120 Z2794 120)⟩,⟨⟨Z378,Z3971,Z378,Z378⟩,(R u27 Z1355 27),Z2196,(R u57 Z2956 57)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4084,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,(R Z1600 u91 91),Z2365,Z3232⟩,⟨⟨Z920,(R Z4165 u60 60),Z920,Z920⟩,Z1814,(R Z2482 u128 128),Z3569⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1196,Z2042,Z2849⟩,⟨⟨Z459,Z4006,Z459,Z459⟩,Z1496,Z2251,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z665 u69 69),Z4106,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2383,Z3274⟩,⟨Z968,Z1846,Z2563,Z3652⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3901,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u57 (R u27 Z1239 27) 57),(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨⟨(R u76 Z496 76),Z4033,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1533,(R u76 Z2268 76),(R u57 Z3106 57)⟩,⟨⟨Z724,Z4124,Z724,Z724⟩,Z1749,Z2411,Z3345⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1894 101),Z2615,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z308,Z3954,Z308,Z308⟩,(R Z1335 u92 92),Z2165,(R u121 Z2940 121)⟩,⟨⟨(R u76 Z545 76),Z4071,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u27 Z1566 27),Z2343,Z3184⟩,⟨⟨(R Z798 u12 12),Z4147,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1796,Z2435,Z3491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1145 21),(R u101 Z1995 101),Z2804⟩,⟨⟨(R Z404 u80 80),(R Z3978 u60 60),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u28 (R u27 Z1396 27) 28),Z2217,(R u121 Z2976 121)⟩,⟨⟨Z621,Z4088,Z621,Z621⟩,Z1609,Z2369,Z3236⟩,⟨Z924,Z1820,(R (R Z2487 u80 80) u128 128),Z3578⟩⟩,⟨⟨⟨Z148,Z3876,Z148,Z148⟩,(R u120 Z1215 120),(R u120 Z2047 120),(R u120 Z2889 120)⟩,⟨⟨Z476,Z4017,Z476,Z476⟩,Z1510,Z2255,(R u121 Z3028 121)⟩,⟨⟨Z671,(R Z4111 u60 60),Z671,Z671⟩,(R u101 (R u65 Z1698 65) 101),Z2388,Z3319⟩,⟨(R (R Z983 u81 81) u91 91),Z1859,Z2586,Z3658⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3908,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u121 Z1268 121),(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z500 76),Z4039,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1539,(R u37 Z2296 37),(R u57 Z3118 57)⟩,⟨⟨Z768,Z4128,Z768,Z768⟩,Z1754,Z2415,Z3390⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R Z2641 u116 116),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1108 85),(R u37 Z1959 37),Z2770⟩,⟨⟨Z334,Z3959,Z334,Z334⟩,Z1339,Z2169,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z593 76),(R Z4076 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,(R u27 Z1572 27),Z2347,(R Z3205 u128 128)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4152,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1800,Z2456,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1166 85),(R u101 Z1999 101),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z411 1),Z3983,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1467 21),Z2221,(R u121 Z2980 121)⟩,⟨⟨(R Z644 u5 5),(R Z4098 u60 60),(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1653 u80 80) u92 92),Z2373,(R Z3258 u128 128)⟩,⟨Z929,Z1833,(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3881,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1219,(R u120 Z2053 120),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R Z480 u12 12),Z4023,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1518,Z2260,(R Z3050 u91 91)⟩,⟨⟨Z694,Z4115,Z694,Z694⟩,Z1723,Z2392,Z3327⟩,⟨(R u28 Z1006 28),(R Z1868 u116 116),(R Z2591 u116 116),Z3666⟩⟩,⟨⟨⟨Z261,Z3916,Z261,Z261⟩,Z1294,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨Z504,Z4043,Z504,Z504⟩,Z1543,(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨⟨(R Z773 u80 80),Z4133,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1760,Z2420,Z3415⟩,⟨(R u85 Z1066 85),(R u37 Z1907 37),(R Z2645 u116 116),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u101 Z1932 101),Z2663⟩,⟨⟨Z286,Z3944,Z286,Z286⟩,Z1313,Z2139,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z528 27),Z4049,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1551,Z2332,Z3166⟩,⟨⟨Z781,Z4139,Z781,Z781⟩,Z1771,Z2427,Z3456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u37 Z1970 37),(R u120 Z2791 120)⟩,⟨⟨(R Z352 u69 69),Z3968,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 (R u27 Z1347 27) 28),Z2193,(R u57 Z2953 57)⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4081,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,Z1589,Z2359,(R Z3210 u128 128)⟩,⟨⟨Z901,Z4159,Z901,Z901⟩,Z1811,Z2461,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,Z2026,(R u120 Z2840 120)⟩,⟨⟨(R u65 Z443 65),Z3999,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1484 85),Z2228,(R u57 Z3011 57)⟩,⟨⟨Z656,Z4103,Z656,Z656⟩,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2379,Z3263⟩,⟨(R u27 Z945 27),Z1843,Z2548,Z3620⟩⟩,⟨⟨⟨Z177,Z3896,Z177,Z177⟩,(R u120 Z1226 120),Z2064,(R u57 Z2915 57)⟩,⟨⟨Z491,Z4029,Z491,Z491⟩,Z1529,(R u76 Z2265 76),(R (R (R Z3103 u92 92) u116 116) u128 128)⟩,⟨⟨(R Z720 u80 80),(R Z4121 u60 60),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1729,Z2402,Z3337⟩,⟨Z1027,(R u101 Z1890 101),Z2598,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3763,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1083 21),(R u101 Z1936 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3951,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1332,Z2143,(R u121 Z2937 121)⟩,⟨⟨(R u76 Z539 76),Z4068,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u27 Z1559 27),Z2340,Z3181⟩,⟨⟨Z792,Z4143,Z792,Z792⟩,Z1782,Z2431,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R u120 Z2795 120)⟩,⟨⟨(R Z400 u80 80),Z3972,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u27 Z1358 27),Z2201,(R u121 Z2973 121)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z4085,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,(R Z1601 u91 91),Z2366,Z3233⟩,⟨⟨Z921,(R Z4166 u60 60),Z921,Z921⟩,Z1817,(R (R Z2484 u80 80) u128 128),Z3570⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1205 u56 56),(R u120 Z2043 120),Z2850⟩,⟨⟨Z465,(R Z4011 u60 60),Z465,Z465⟩,Z1500,Z2252,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z668 u69 69),Z4107,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2385,Z3280⟩,⟨Z969,Z1848,Z2565,Z3653⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3904,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u57 Z1245 57),(R u57 Z2076 57),(R u57 Z2921 57)⟩,⟨⟨(R u76 Z497 76),Z4035,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1536,(R u76 Z2269 76),(R u57 Z3111 57)⟩,⟨⟨Z747,Z4125,Z747,Z747⟩,Z1750,Z2412,Z3349⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1895 101),Z2616,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1104 85),(R u101 Z1940 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z309,Z3955,Z309,Z309⟩,(R Z1336 u92 92),Z2166,(R u121 Z2941 121)⟩,⟨⟨(R u76 Z547 76),Z4072,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1569,Z2344,Z3192⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4148,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1797,Z2437,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u101 Z1996 101),Z2806⟩,⟨⟨(R Z405 u80 80),Z3979,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u28 (R u27 Z1399 27) 28),Z2218,(R u121 Z2977 121)⟩,⟨⟨Z622,Z4089,Z622,Z622⟩,(R u28 Z1618 28),Z2370,Z3237⟩,⟨Z925,Z1821,Z2488,Z3579⟩⟩,⟨⟨⟨Z154,Z3878,Z154,Z154⟩,Z1216,Z2048,(R u120 Z2895 120)⟩,⟨⟨Z477,Z4019,Z477,Z477⟩,Z1513,(R u76 Z2256 76),(R u121 Z3036 121)⟩,⟨⟨Z677,Z4112,Z677,Z677⟩,(R u101 (R u65 Z1703 65) 101),Z2389,Z3321⟩,⟨(R (R Z988 u81 81) u91 91),(R Z1865 u116 116),(R Z2588 u116 116),Z3661⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3909,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1271 121),(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z501 76),Z4040,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1540,Z2299,(R u121 Z3132 121)⟩,⟨⟨Z769,(R Z4130 u60 60),Z769,Z769⟩,Z1755,Z2416,Z3399⟩,⟨(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R Z2642 u116 116),Z3721⟩⟩⟩,⟨⟨⟨⟨Z61,Z3782,Z61,Z61⟩,(R u85 Z1109 85),(R u37 Z1960 37),Z2771⟩,⟨⟨Z335,Z3960,Z335,Z335⟩,(R Z1340 u92 92),Z2170,(R u121 Z2945 121)⟩,⟨⟨(R u76 Z595 76),Z4077,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1582,Z2348,(R Z3206 u128 128)⟩,⟨⟨Z883,Z4153,Z883,Z883⟩,Z1801,Z2457,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3833,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z417 1),Z3987,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1470,Z2222,(R u121 Z2981 121)⟩,⟨⟨Z645,Z4099,Z645,Z645⟩,(R (R Z1654 u92 92) u128 128),Z2374,(R Z3259 u128 128)⟩,⟨(R Z930 u81 81),Z1837,(R Z2537 u81 81),Z3614⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3882,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u120 Z1221 120),(R u120 Z2054 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z481 u12 12),Z4024,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1519,Z2261,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨Z697,Z4116,Z697,Z697⟩,Z1724,Z2394,Z3328⟩,⟨(R u28 Z1007 28),(R Z1869 u116 116),Z2592,Z3668⟩⟩,⟨⟨⟨Z262,Z3917,Z262,Z262⟩,Z1296,Z2112,(R u57 Z2929 57)⟩,⟨⟨Z505,Z4044,Z505,Z505⟩,Z1544,(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨⟨(R Z775 u80 80),Z4134,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1761,Z2421,Z3420⟩,⟨(R u85 Z1068 85),(R u37 Z1908 37),Z2646,Z3737⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
