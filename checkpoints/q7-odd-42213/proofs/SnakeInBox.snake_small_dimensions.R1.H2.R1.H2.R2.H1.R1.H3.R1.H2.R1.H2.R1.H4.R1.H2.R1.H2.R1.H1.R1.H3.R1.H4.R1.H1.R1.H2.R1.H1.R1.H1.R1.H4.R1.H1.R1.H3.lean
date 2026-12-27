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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211553) (lf 57349) (lf 57349)) (node (lf 127005338443943) (lf 117661971955796) (lf 127005338443943) (lf 127005338443943)) (lf 110514274869385) (lf 123709890961617)) (node (node (lf 24740957921293) (lf 3375457) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 12396576851988690042896) (lf 13429788191944845393964)) (node (node (lf 117108525670547) (lf 116557896908816) (lf 117108525670547) (lf 117108525670547)) (lf 16845873339) (lf 66526426882133) (lf 8121131061)) (node (node (lf 85837127663781805736280076) (lf 125355600674856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115624304816) (lf 123709890928797) (lf 1139548161054703804))) (node (node (node (lf 2483134469) (lf 3522869) (lf 2483134469) (lf 2483134469)) (node (lf 11879653513) (lf 125359358771296) (lf 11879653513) (lf 11879653513)) (lf 1925327) (lf 13134604257418382180388)) (node (node (lf 43432789811215) (lf 3408231) (lf 43432789811215) (lf 43432789811215)) (lf 11879653521) (lf 5704933395) (lf 17114718415)) (node (node (lf 2080563207) (lf 123155772080156) (lf 2080563207) (lf 2080563207)) (lf 68723570745373) (lf 14564384969) (lf 16443416757)) (node (node (lf 86441664369572614550765582) (lf 12080472116) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 46734143692805) (lf 69825498701915) (lf 115457101795695841518534718))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 3020201997) (lf 139653412798566) (lf 3020201997) (lf 3020201997)) (lf 14027432077) (lf 1892581)) (node (node (lf 114908697059465) (lf 3506547) (lf 114908697059465) (lf 114908697059465)) (lf 103915996995733) (lf 102762974708232082422267924) (lf 1007733)) (node (node (lf 118757323341960) (lf 123155906297886) (lf 118757323341960) (lf 118757323341960)) (lf 139100905971869) (lf 16846135515) (lf 17114783959)) (node (node (lf 53328528777233) (lf 138551351017536) (lf 53328528777233) (lf 53328528777233)) (lf 8412670172895966150788) (lf 123710025195735) (lf 70926889590849))) (node (node (node (lf 40133315338247) (lf 3424597) (lf 40133315338247) (lf 40133315338247)) (lf 3288719375) (lf 14027448519) (lf 1646761)) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (lf 4228177943) (lf 103367511405016791359471638) (lf 2007251)) (node (node (lf 120409073885339) (lf 15033172003) (lf 120409073885339) (lf 120409073885339)) (lf 140200686117051) (lf 53332555767837) (lf 17114816731)) (node (node (lf 99517413531813) (lf 16643981379) (lf 99517413531813) (lf 99517413531813)) (lf 118211393151111) (lf 9371954918371161194702) (lf 3522823)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326245) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 15772319828) (lf 1384489) (lf 1384489)) (lf 14027399365) (lf 123709958062288)) (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783081) (lf 123709085573265) (lf 16980484269)) (node (node (lf 14295474325) (lf 136349106503696) (lf 14295474325) (lf 14295474325)) (lf 12550824091) (lf 53332287332425) (lf 7852564565)) (node (node (lf 103914386186381) (lf 136350717116456) (lf 103914386186381) (lf 103914386186381)) (lf 565315) (lf 139103053717709) (lf 1139544861982818492))) (node (node (node (lf 78582687194285503361908741) (lf 3506487) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1433773) (lf 138553498501216) (lf 1433773) (lf 1433773)) (lf 1679437) (lf 15369543845)) (node (node (lf 96217938927759) (lf 3539303) (lf 96217938927759) (lf 96217938927759)) (lf 483379) (lf 14698586323) (lf 140203773255855)) (node (node (lf 14429642899) (lf 136349911810076) (lf 14429642899) (lf 14429642899)) (lf 139101174472891) (lf 14564368585) (lf 8121147479)) (node (node (lf 122606218043535) (lf 139650057355316) (lf 122606218043535) (lf 122606218043535)) (lf 97926681079912863791333380) (lf 53332690001951) (lf 1148555360443678910))) (node (node (node (lf 79187223900077411688054791) (lf 3457353) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11879686309) (lf 16913358972) (lf 11879686309) (lf 11879686309)) (lf 15906611405) (lf 1892553)) (node (node (lf 936845489248256140) (lf 3424633) (lf 936845489248256140) (lf 936845489248256140)) (lf 846776247694688404) (lf 134705007206597) (lf 974947)) (node (node (lf 14496727176) (lf 15771877406) (lf 14496727176) (lf 14496727176)) (lf 1564735) (lf 14698569883) (lf 13872528070710259515480)) (node (node (lf 303139) (lf 14227767363) (lf 303139) (lf 303139)) (lf 56630687899719) (lf 140202833862871) (lf 3187075))) (node (node (node (lf 9731907719) (lf 3359063) (lf 9731907719) (lf 9731907719)) (lf 7449468943) (lf 14966972615) (lf 893035)) (node (node (lf 29139004465171) (lf 3441023) (lf 29139004465171) (lf 29139004465171)) (lf 991285) (lf 135804653084887) (lf 2023603)) (node (node (lf 981871590655615122) (lf 1925155) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551866527) (lf 68725718556749) (lf 70926889607277)) (node (node (lf 99517413499013) (lf 17046683715) (lf 99517413499013) (lf 99517413499013)) (lf 8486430125394151096454) (lf 1843297) (lf 3326223)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 123159664394326) (lf 3288670245) (lf 3288670245)) (lf 7969930299079227113608) (lf 15504023779)) (node (node (lf 112711552868493) (lf 3342691) (lf 112711552868493) (lf 112711552868493)) (lf 12953460911) (lf 14027432081) (lf 9298226494919463764140)) (node (node (lf 99516339626117) (lf 92369446043676) (lf 99516339626117) (lf 99516339626117)) (lf 68723839311931) (lf 123709622509781) (lf 16712114405)) (node (node (lf 990895282651873428) (lf 12080144436) (lf 990895282651873428) (lf 990895282651873428)) (lf 1614019) (lf 9298167940976811344076) (lf 70927023726655))) (node (node (node (lf 13221568645) (lf 3178813) (lf 13221568645) (lf 13221568645)) (node (lf 1925295) (lf 15772450916) (lf 1925295) (lf 1925295)) (lf 7315497029) (lf 61029808365639)) (node (node (lf 113811198828687) (lf 3244399) (lf 113811198828687) (lf 113811198828687)) (lf 102266662445202) (lf 14698569875) (lf 1958097)) (node (node (lf 118208171532435) (lf 92369580261406) (lf 118208171532435) (lf 118208171532435)) (lf 106115557138605) (lf 16711885001) (lf 1040503)) (node (node (lf 999903581552459926) (lf 116561118134336) (lf 999903581552459926) (lf 999903581552459926)) (lf 125908377215173) (lf 69825364451415) (lf 9408965512754617893054))) (node (node (node (lf 13355786375) (lf 3244363) (lf 13355786375) (lf 13355786375)) (node (lf 12684992677) (lf 139654620758136) (lf 12684992677) (lf 12684992677)) (lf 5436465223) (lf 2040037)) (node (node (lf 1543675923) (lf 3539321) (lf 1543675923) (lf 1543675923)) (lf 1098981675319459988) (lf 9003002018649834406036) (lf 1007667)) (node (node (lf 50029859676187) (lf 11274616867) (lf 50029859676187) (lf 50029859676187)) (lf 69823350956079) (lf 53332555817045) (lf 8523849851)) (node (node (lf 1351717) (lf 15033172035) (lf 1351717) (lf 1351717)) (lf 56630687883271) (lf 140202833862815) (lf 3293443))) (node (node (node (lf 9731907717) (lf 3490135) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 14966972559) (lf 1941739)) (node (node (lf 46731190509573) (lf 85771570872336) (lf 46731190509573) (lf 46731190509573)) (lf 8120705077) (lf 8191327264458147414166) (lf 1859795)) (node (node (lf 1286173) (lf 98967321215016) (lf 1286173) (lf 1286173)) (lf 1581121) (lf 123709890978005) (lf 114852675792889672658419804)) (node (node (lf 1026919682631073957) (lf 123158724870216) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 48933166948361) (lf 53332689952801) (lf 3326229)))) (node (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 11342766217) (lf 15772336214) (lf 11342766217) (lf 11342766217)) (lf 1794253) (lf 13134604257418382426180)) (node (node (lf 918828892453707908) (lf 3457381) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766673) (lf 8265082710607389065360) (lf 13503516619794991923246)) (node (node (lf 7822230220957683957892) (lf 13087506460) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723839311917) (lf 123709622509769) (lf 16980549845)) (node (node (lf 34636831121435) (lf 117659824472116) (lf 34636831121435) (lf 34636831121435)) (lf 1613893) (lf 9298154428528259072156) (lf 115457138711704186634747966))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 3288703013) (lf 15435915366) (lf 3288703013) (lf 3288703013)) (lf 100344827939109294114897932) (lf 13208400238163494748198)) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (lf 4094074917) (lf 51132995510293) (lf 1941681)) (node (node (lf 14563860629) (lf 13087522846) (lf 14563860629) (lf 14563860629)) (lf 139101174472877) (lf 8255168603) (lf 17114800375)) (node (node (lf 35736342749213) (lf 126456722931776) (lf 35736342749213) (lf 35736342749213)) (lf 125908377182341) (lf 52232641437727) (lf 70927023808609))) (node (node (node (lf 11208417415) (lf 3178833) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 6375989319) (lf 16711983273)) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (lf 516119) (lf 1761367) (lf 111830139851395718072385586)) (node (node (lf 102815008792731) (lf 1597475) (lf 102815008792731) (lf 102815008792731)) (lf 4228243487) (lf 51133398294557) (lf 8523833403)) (node (node (lf 29140078338053) (lf 15435874371) (lf 29140078338053) (lf 29140078338053)) (lf 118211393167559) (lf 140202699579599) (lf 3416479))) (node (node (node (lf 11342585993) (lf 3440987) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 53331750412361) (lf 1941613)) (node (node (lf 10537312403) (lf 105562780467216) (lf 10537312403) (lf 10537312403)) (lf 4228358203) (lf 9076798001593970114710) (lf 2007157)) (node (node (lf 51129237069845) (lf 109962437656616) (lf 51129237069845) (lf 51129237069845)) (lf 106115691421873) (lf 121510733455517) (lf 114852675792886373586534460)) (node (node (lf 6912548903) (lf 15772221512) (lf 6912548903) (lf 6912548903)) (lf 12101460469257547055112) (lf 106390194929471084095471648) (lf 3522845))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 127004935774343) (lf 123159530176596) (lf 127004935774343) (lf 127004935774343)) (lf 14027399367) (lf 1013431976714764496)) (node (node (lf 42333143965709) (lf 3408225) (lf 42333143965709) (lf 42333143965709)) (lf 26941055115281) (lf 123709085573321) (lf 16980484325)) (node (node (lf 117110136283283) (lf 117657408552976) (lf 117110136283283) (lf 117110136283283)) (lf 12819325107) (lf 53332287348809) (lf 8389566565)) (node (node (lf 85837127663780156267462668) (lf 126455112319016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12953567408) (lf 139103322218701) (lf 1139548161054572732))) (node (node (node (lf 4630618117) (lf 3359031) (lf 4630618117) (lf 4630618117)) (node (lf 792726454291169416) (lf 126458870415456) (lf 792726454291169416) (lf 792726454291169416)) (lf 1794243) (lf 15369789605)) (node (node (lf 9961593105863934074886) (lf 3424615) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12953460881) (lf 6107619411) (lf 17114718383)) (node (node (lf 5838725143) (lf 125354795368476) (lf 5838725143) (lf 5838725143)) (lf 95507501207548606221221916) (lf 16711885015) (lf 2023543)) (node (node (lf 105014032031895) (lf 15772057652) (lf 105014032031895) (lf 105014032031895)) (lf 55530236715013) (lf 53332690034719) (lf 140204310257855))) (node (node (node (lf 4764803079) (lf 3375433) (lf 4764803079) (lf 4764803079)) (node (lf 7315234853) (lf 16643981419) (lf 7315234853) (lf 7315234853)) (lf 14832738501) (lf 16711999717)) (node (node (lf 792713258540826760) (lf 3252619) (lf 792713258540826760) (lf 792713258540826760)) (lf 103915996881045) (lf 102762974726246480931749908) (lf 958563)) (node (node (lf 14496743572) (lf 125354929586206) (lf 14496743572) (lf 14496743572)) (lf 139100905906333) (lf 14832853147) (lf 16577781975)) (node (node (lf 53330676293661) (lf 139650862661696) (lf 53330676293661) (lf 53330676293661)) (lf 1630279) (lf 140202833862875) (lf 70926889394241))) (node (node (node (lf 40133315338245) (lf 3473749) (lf 40133315338245) (lf 40133315338245)) (lf 7449485359) (lf 14966989007) (lf 16711753897)) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (lf 11437512784544167936022) (lf 103367511432038939215052822) (lf 2007219)) (node (node (lf 102815008776339) (lf 15301640227) (lf 102815008776339) (lf 102815008776339)) (lf 106115691307167) (lf 68725987057741) (lf 17114816699)) (node (node (lf 95119098552453) (lf 16644595832) (lf 95119098552453) (lf 95119098552453)) (lf 127008023044231) (lf 8265145767599913156766) (lf 3211529)))) (node (node (node (node (lf 1106053) (lf 3408169) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 136353669906516) (lf 2751782949) (lf 2751782949)) (lf 114912455598217) (lf 123709823844560)) (node (node (lf 112709673787525) (lf 3539297) (lf 112709673787525) (lf 112709673787525)) (lf 97318524493969) (lf 14027448465) (lf 15906480301)) (node (node (lf 12147925125) (lf 138548129792016) (lf 12147925125) (lf 12147925125)) (lf 16845856923) (lf 66526963769429) (lf 7852564533)) (node (node (lf 121508719730843) (lf 138549740404776) (lf 121508719730843) (lf 121508719730843)) (lf 581699) (lf 121510330736797) (lf 2089087))) (node (node (node (lf 9463472261) (lf 3522871) (lf 9463472261) (lf 9463472261)) (node (lf 1532077) (lf 139653010145376) (lf 1532077) (lf 1532077)) (lf 5436448837) (lf 130307497435301)) (node (node (lf 113810124972175) (lf 3178861) (lf 113810124972175) (lf 113810124972175)) (lf 417811) (lf 14295916691) (lf 9372022478413690945710)) (node (node (lf 10671546503) (lf 138548935098396) (lf 10671546503) (lf 10671546503)) (lf 103916399665309) (lf 16711885013) (lf 991351)) (node (node (lf 122608365592727) (lf 12885450816) (lf 122608365592727) (lf 122608365592727)) (lf 97926681115943859833552900) (lf 69825498701903) (lf 1148555360443547838))) (node (node (node (lf 9597689991) (lf 3490121) (lf 9597689991) (lf 9597689991)) (node (lf 12685025453) (lf 17046683755) (lf 12685025453) (lf 12685025453)) (lf 14832738445) (lf 1892521)) (node (node (lf 936845489248256136) (lf 3449251) (lf 936845489248256136) (lf 936845489248256136)) (lf 1098981675319574692) (lf 121510330671253) (lf 974931)) (node (node (lf 1269787) (lf 136350046027806) (lf 1269787) (lf 1269787)) (lf 4362592303) (lf 16846119067) (lf 16712130777)) (node (node (lf 319523) (lf 14228676692) (lf 319523) (lf 319523)) (lf 47833655336967) (lf 123710025162911) (lf 3195139))) (node (node (node (lf 110510650499207) (lf 3408215) (lf 110510650499207) (lf 110510650499207)) (lf 11879702695) (lf 16040714439) (lf 909419)) (node (node (lf 46731190509587) (lf 3473791) (lf 46731190509587) (lf 46731190509587)) (lf 532521) (lf 122610110881943) (lf 2056419)) (node (node (lf 981886983952629915) (lf 16643981347) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551768223) (lf 51132995575837) (lf 68727732019293)) (node (node (lf 125906229502117) (lf 17047249022) (lf 125906229502117) (lf 125906229502117)) (lf 1646665) (lf 53332690051153) (lf 3440913)))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 125358687682646) (lf 2751766537) (lf 2751766537)) (lf 12175328519692063703106) (lf 1053968771944571074)) (node (node (lf 95118293049477) (lf 3375461) (lf 95118293049477) (lf 95118293049477)) (lf 11879702673) (lf 15101206729) (lf 1957999)) (node (node (lf 117108525670533) (lf 98966515908636) (lf 117108525670533) (lf 117108525670533)) (lf 68723570860085) (lf 119311441764553) (lf 16712114389)) (node (node (lf 990895282651873420) (lf 13087703092) (lf 990895282651873420) (lf 990895282651873420)) (lf 1630403) (lf 8265136760400524181660) (lf 70927023595583))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 1925307) (lf 136354743648356) (lf 1925307) (lf 1925307)) (lf 5167947789) (lf 61029808365607)) (node (node (lf 783713206245908614) (lf 3309935) (lf 783713206245908614) (lf 783713206245908614)) (lf 1482805) (lf 8043744303020015894674) (lf 1958065)) (node (node (lf 118208171532423) (lf 98966650126366) (lf 118208171532423) (lf 118208171532423)) (lf 106115557138589) (lf 9150593986187843240136) (lf 7986798679)) (node (node (lf 999903581552459918) (lf 117660629778496) (lf 999903581552459918) (lf 999903581552459918)) (lf 117111478853765) (lf 52232909938719) (lf 70927023841401))) (node (node (node (lf 10134610055) (lf 3293515) (lf 10134610055) (lf 10134610055)) (node (lf 11611185293) (lf 139654889193596) (lf 11611185293) (lf 11611185293)) (lf 6376005711) (lf 1876169)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (lf 516147) (lf 9002984002601856041108) (lf 811091)) (node (node (lf 10404369013426366930962) (lf 12080021539) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 69823350956063) (lf 68725987057755) (lf 8389615707)) (node (node (lf 55528357437477) (lf 15033983072) (lf 55528357437477) (lf 55528357437477)) (lf 98530627489893313900199942) (lf 140202699612375) (lf 3326211))) (node (node (node (lf 92918464454789) (lf 3539287) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 16040714383) (lf 1958123)) (node (node (lf 46732801187861) (lf 86871082516496) (lf 46732801187861) (lf 46732801187861)) (lf 8120606761) (lf 9076798002144061571222) (lf 1859763)) (node (node (lf 18143888236565) (lf 105564391079976) (lf 18143888236565) (lf 18143888236565)) (lf 35738356260897) (lf 139103322218715) (lf 114852675792889672658419772)) (node (node (lf 1026915284316102788) (lf 125357748158536) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12101460473106039095364) (lf 106390194929471084095537232) (lf 3326235)))) (node (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 136353804124246) (lf 97318121808009) (lf 97318121808009)) (lf 1925325) (lf 13134604257418382426148)) (node (node (lf 1171471) (lf 3506533) (lf 1171471) (lf 1171471)) (lf 12953460909) (lf 1728595) (lf 13503584176538449985582)) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (lf 68723839311901) (lf 136904298930391) (lf 16980549813)) (node (node (lf 52228882915351) (lf 123157382692916) (lf 52228882915351) (lf 52228882915351)) (lf 46734412161093) (lf 9298167940976408625308) (lf 115457138711704186634616894))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 4094042157) (lf 15772467302) (lf 4094042157) (lf 4094042157)) (lf 14027432133) (lf 13208400242012120989734)) (node (node (lf 82209907429036952849072136) (lf 3391859) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094074901) (lf 102762974726248130400632900) (lf 1712305)) (node (node (lf 14563860617) (lf 109961766567966) (lf 14563860617) (lf 14563860617)) (lf 139101174472861) (lf 104576584825608357357961242) (lf 16712130791)) (node (node (lf 53328528793629) (lf 12885778496) (lf 53328528793629) (lf 53328528793629)) (lf 7822338331541218279556) (lf 69825364418591) (lf 70927023808577))) (node (node (node (lf 13355901063) (lf 3342673) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 7449731143) (lf 15369576617)) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (lf 319511) (lf 103367511432038939215151174) (lf 2023669)) (node (node (lf 120407194837147) (lf 13422362659) (lf 120407194837147) (lf 120407194837147)) (lf 8523341871) (lf 68725718605853) (lf 17114833147)) (node (node (lf 55528894341157) (lf 15436636262) (lf 55528894341157) (lf 55528894341157)) (lf 127008023060679) (lf 122609976598687) (lf 3449251))) (node (node (node (lf 13490069641) (lf 3490139) (lf 13490069641) (lf 13490069641)) (lf 16040583343) (lf 53331750395977) (lf 68726792429645)) (node (node (lf 12147925139) (lf 9664225296) (lf 12147925139) (lf 12147925139)) (lf 94905178124558541550665754) (lf 1777753) (lf 8389599349)) (node (node (lf 33537319477269) (lf 116559507521576) (lf 33537319477269) (lf 33537319477269)) (lf 106115624304816) (lf 139103053766813) (lf 139104664527069)) (node (node (lf 6912598055) (lf 136352864600136) (lf 6912598055) (lf 6912598055)) (lf 12101460473106039095304) (lf 106390194929471083827036192) (lf 3408159))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (node (lf 95668787273862) (lf 125358553464916) (lf 95668787273862) (lf 95668787273862)) (lf 114912455614601) (lf 123709958095064)) (node (node (lf 24740957888517) (lf 3440993) (lf 24740957888517) (lf 24740957888517)) (lf 35737416605713) (lf 14027448521) (lf 15906676941)) (node (node (lf 10537312389) (lf 123154966773776) (lf 10537312389) (lf 10537312389)) (lf 12819325083) (lf 66526963769431) (lf 8389566549)) (node (node (lf 85837127663781805736230924) (lf 11275165736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12953551024) (lf 123709890863261) (lf 1139548160517701820))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 385059) (lf 15772418144) (lf 385059) (lf 385059)) (lf 1925339) (lf 15906676933)) (node (node (lf 87420906365063) (lf 3457383) (lf 87420906365063) (lf 87420906365063)) (lf 1466419) (lf 5839151123) (lf 16040714415)) (node (node (lf 5838659591) (lf 126454307012636) (lf 5838659591) (lf 5838659591)) (lf 106115557187765) (lf 136904298930389) (lf 8523817079)) (node (node (lf 122606218076311) (lf 136351522422836) (lf 122606218076311) (lf 122606218076311)) (lf 55531042086981) (lf 53332690001999) (lf 140203773386943))) (node (node (node (lf 2617434119) (lf 3408201) (lf 2617434119) (lf 2617434119)) (node (lf 7315365933) (lf 16644923512) (lf 7315365933) (lf 7315365933)) (lf 15906480325) (lf 15504023721)) (node (node (lf 936828446616682632) (lf 3375481) (lf 936828446616682632) (lf 936828446616682632)) (lf 134702859460773) (lf 102762974726248130400518164) (lf 958547)) (node (node (lf 118757323341960) (lf 126454441230366) (lf 118757323341960) (lf 118757323341960)) (lf 9298023808194401632412) (lf 14967070931) (lf 1144050661371723990)) (node (node (lf 53330676293649) (lf 13422362691) (lf 53330676293649) (lf 53330676293649)) (lf 47834058006599) (lf 123710025195679) (lf 70926620958785))) (node (node (node (lf 40134926016521) (lf 3490133) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 16040730831) (lf 1117019166727536808)) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 532533) (lf 103367511432038389123694614) (lf 2056439)) (node (node (lf 120407194820755) (lf 15435874339) (lf 120407194820755) (lf 120407194820755)) (lf 140200686117039) (lf 53332555702301) (lf 9372081034554964132026)) (node (node (lf 99517145063557) (lf 16912449603) (lf 99517145063557) (lf 99517145063557)) (lf 8486466157489772093634) (lf 9371954918371161129118) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 138552693194836) (lf 22542605918217) (lf 22542605918217)) (lf 13490495625) (lf 6913040483)) (node (node (lf 95118293082253) (lf 3228003) (lf 95118293082253) (lf 95118293082253)) (lf 11879702697) (lf 123709085556937) (lf 139104127590605)) (node (node (lf 14295408773) (lf 139647641436176) (lf 14295408773) (lf 14295408773)) (lf 9224227824150620029082) (lf 66526426865737) (lf 7852433461)) (node (node (lf 846763051944411276) (lf 139649252048936) (lf 846763051944411276) (lf 846763051944411276)) (lf 680003) (lf 139103053717661) (lf 70927023825007))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (node (lf 1925293) (lf 126459138850916) (lf 1925293) (lf 1925293)) (lf 6241787981) (lf 9003074083391570215076)) (node (node (lf 96217938911367) (lf 3342701) (lf 96217938911367) (lf 96217938911367)) (lf 12550840499) (lf 14698602707) (lf 1958125)) (node (node (lf 14429708439) (lf 139648446742556) (lf 14429708439) (lf 14429708439)) (lf 139100906021045) (lf 15101272265) (lf 8523800679)) (node (node (lf 855771350710796430) (lf 13087801408) (lf 855771350710796430) (lf 855771350710796430)) (lf 117111747322053) (lf 53332689936415) (lf 1148555359906676926))) (node (node (node (lf 10134560903) (lf 3162443) (lf 10134560903) (lf 10134560903)) (node (lf 11879686285) (lf 17047576702) (lf 11879686285) (lf 11879686285)) (lf 15906480269) (lf 16711999689)) (node (node (lf 936845489248239752) (lf 3473785) (lf 936845489248239752) (lf 936845489248239752)) (lf 1098981675319574676) (lf 9003002018649834406084) (lf 1007715)) (node (node (lf 17044376608787) (lf 138549069316126) (lf 17044376608787) (lf 17044376608787)) (lf 4362592287) (lf 9224371956933029675162) (lf 136905708437720)) (node (node (lf 417827) (lf 14362001475) (lf 417827) (lf 417827)) (lf 56629748359175) (lf 140202833862863) (lf 3227907))) (node (node (node (lf 11342520455) (lf 3424599) (lf 11342520455) (lf 11342520455)) (lf 12819243183) (lf 13893165199) (lf 876643)) (node (node (lf 46732801122323) (lf 3506559) (lf 46732801122323) (lf 46732801122323)) (lf 991297) (lf 122609976533143) (lf 2056403)) (node (node (lf 981886983818403986) (lf 16912449571) (lf 981886983818403986) (lf 981886983818403986)) (lf 864796144299262110) (lf 68725718556701) (lf 70926889492573)) (node (node (lf 125906229436549) (lf 116561655005256) (lf 125906229436549) (lf 125906229436549)) (lf 44535120453701) (lf 70925010329693) (lf 3178773)))) (node (node (node (node (lf 1597587) (lf 3326251) (lf 1597587) (lf 1597587)) (node (lf 3288670217) (lf 126458199326806) (lf 3288670217) (lf 3288670217)) (lf 1695949) (lf 1876069)) (node (node (lf 112710479093893) (lf 3391845) (lf 112710479093893) (lf 112710479093893)) (lf 106114751766697) (lf 14027399313) (lf 69826438291535)) (node (node (lf 117110136348821) (lf 105563585773596) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860061) (lf 136903762043093) (lf 16712114357)) (node (node (lf 990895282651824268) (lf 109963242962996) (lf 990895282651824268) (lf 990895282651824268)) (lf 1728707) (lf 9298167940976811344028) (lf 69826438225983))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 128655344124076) (lf 138553766936676) (lf 128655344124076) (lf 128655344124076)) (lf 7315628109) (lf 13208400242012121219142)) (node (node (lf 927837190414786694) (lf 3342703) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661834773) (lf 1744981) (lf 16040730801)) (node (node (lf 963857191810515078) (lf 105563719991326) (lf 963857191810515078) (lf 963857191810515078)) (lf 139101174472885) (lf 1794139) (lf 974951)) (node (node (lf 999903581552427150) (lf 123158187999296) (lf 999903581552427150) (lf 999903581552427150)) (lf 125908377247941) (lf 69825364451359) (lf 70927023841377))) (node (node (node (lf 11208351879) (lf 3342667) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 7449747535) (lf 1876137)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 417815) (lf 9003002017000365523092) (lf 811059)) (node (node (lf 10404369013426501148690) (lf 12885426211) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8523341883) (lf 53332555816989) (lf 8389615675)) (node (node (lf 55528894308389) (lf 15301640259) (lf 55528894308389) (lf 55528894308389)) (lf 98531217785703672605851654) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 11342520453) (lf 3359067) (lf 11342520453) (lf 11342520453)) (lf 11745419407) (lf 8781650092566125265038) (lf 1925347)) (node (node (lf 46732801122309) (lf 92368640737296) (lf 46732801122309) (lf 46732801122309)) (lf 8120705065) (lf 9076770979996205891734) (lf 1728691)) (node (node (lf 33537319477275) (lf 11274838056) (lf 33537319477275) (lf 33537319477275)) (lf 4362575905) (lf 123709890977949) (lf 114852675792889672658288700)) (node (node (lf 1026919682631049348) (lf 126457259802696) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 99135164195684672269221896) (lf 106389051217826615441096736) (lf 3375389)))) (node (node (node (node (lf 2483101701) (lf 3473717) (lf 2483101701) (lf 2483101701)) (node (lf 11879653541) (lf 138552827412566) (lf 11879653541) (lf 11879653541)) (lf 1695939) (lf 13134568224772871192612)) (node (node (lf 17043571204103) (lf 3539301) (lf 17043571204103) (lf 17043571204103)) (lf 106114751733905) (lf 5839167571) (lf 17114718439)) (node (node (lf 2080563219) (lf 116558702215196) (lf 2080563219) (lf 2080563219)) (lf 68723570810925) (lf 15101272279) (lf 16443547861)) (node (node (lf 52231030431771) (lf 125356405981236) (lf 52231030431771) (lf 52231030431771)) (lf 55530505183301) (lf 1826911) (lf 115457138711704186097745982))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 7315267629) (lf 136354877866086) (lf 7315267629) (lf 7315267629)) (lf 14832771277) (lf 16040911047)) (node (node (lf 114908697059469) (lf 3424627) (lf 114908697059469) (lf 114908697059469)) (lf 93091568025196665124454420) (lf 102762089264516544363790356) (lf 130857723101360)) (node (node (lf 14563844233) (lf 116558836432926) (lf 14563844233) (lf 14563844233)) (lf 103915996946589) (lf 14967087323) (lf 16712130775)) (node (node (lf 53328528793617) (lf 15772155968) (lf 53328528793617) (lf 53328528793617)) (lf 8412634141899923931268) (lf 69825364353055) (lf 70927023611969))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 7449862223) (lf 2040009)) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (lf 4228276247) (lf 103366625961301253300994070) (lf 2056437)) (node (node (lf 102814874558611) (lf 14227767331) (lf 102814874558611) (lf 102814874558611)) (lf 8523341855) (lf 53332555767885) (lf 16980599003)) (node (node (lf 55528894275589) (lf 1925187) (lf 55528894275589) (lf 55528894275589)) (lf 118210990497927) (lf 140202699579551) (lf 3547567))) (node (node (node (lf 13490266249) (lf 3211615) (lf 13490266249) (lf 13490266249)) (lf 16040452239) (lf 44535388905489) (lf 68726792429613)) (node (node (lf 14295408787) (lf 13087408144) (lf 14295408787) (lf 14295408787)) (lf 12819341499) (lf 53332287348821) (lf 8121131109)) (node (node (lf 51129505521685) (lf 117659019165736) (lf 51129505521685) (lf 51129505521685)) (lf 106115624304816) (lf 123709890928845) (lf 139104127525053)) (node (node (lf 6912532487) (lf 138551887888456) (lf 6912532487) (lf 6912532487)) (lf 12101460473106039078920) (lf 106390194929469984315408416) (lf 3440927))))) (node (node (node (node (node (lf 286727) (lf 3309861) (lf 286727) (lf 286727)) (node (lf 126455515504774) (lf 126458065109076) (lf 126455515504774) (lf 126455515504774)) (lf 13490512009) (lf 123709958095056)) (node (node (lf 9887797121270329483268) (lf 3490145) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11215841098488869093392) (lf 15101206735) (lf 16980484301)) (node (node (lf 12147990677) (lf 15771762704) (lf 12147990677) (lf 12147990677)) (lf 16845889723) (lf 66526426882121) (lf 8389566517)) (node (node (lf 103914386186389) (lf 15771959336) (lf 103914386186389) (lf 103914386186389)) (lf 1597507) (lf 139103322218653) (lf 9335178535360133824700))) (node (node (node (lf 4630683653) (lf 3473719) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380318609442) (lf 136354475212896) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1053962173398220994) (lf 15906676901)) (node (node (lf 113809185431687) (lf 3506535) (lf 113809185431687) (lf 113809185431687)) (lf 434227) (lf 14430150867) (lf 140203773452463)) (node (node (lf 10671546515) (lf 15771861020) (lf 10671546515) (lf 10671546515)) (lf 106115557187741) (lf 15101272277) (lf 8121147495)) (node (node (lf 122606218076303) (lf 138550545711156) (lf 122606218076303) (lf 122606218076303)) (lf 55531042021381) (lf 69825498701911) (lf 1148555360443678942))) (node (node (node (lf 4764917767) (lf 3424585) (lf 4764917767) (lf 4764917767)) (node (lf 7315234829) (lf 16912449643) (lf 7315234829) (lf 7315234829)) (lf 13758931085) (lf 2040039)) (node (node (lf 7674638247921714299016) (lf 3408249) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 134702859460757) (lf 134705007239381) (lf 1007735)) (node (node (lf 14496743560) (lf 10604077086) (lf 14496743560) (lf 14496743560)) (lf 9298010295745849426076) (lf 14967070875) (lf 2039929)) (node (node (lf 10625612834976808796176) (lf 13423370312) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 56630151028807) (lf 123710025162959) (lf 3162371))) (node (node (node (lf 9740061023700435124228) (lf 3539285) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449600047) (lf 14027448463) (lf 1925227)) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (lf 434217) (lf 119311441748119) (lf 2023635)) (node (node (lf 837756402579759250) (lf 876579) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200686117023) (lf 68725987057693) (lf 2072701)) (node (node (lf 125906229469349) (lf 16913031292) (lf 125906229469349) (lf 125906229469349)) (lf 7896134315035445444742) (lf 9371950412022486253726) (lf 3326221)))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 139652204838996) (lf 3288670247) (lf 3288670247)) (lf 14564270217) (lf 106993846205060452603936802)) (node (node (lf 112710479126669) (lf 3309923) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783057) (lf 15101206733) (lf 139104127590573)) (node (node (lf 14295670933) (lf 86871887822876) (lf 14295670933) (lf 14295670933)) (lf 1548349) (lf 66526963769417) (lf 16980582645)) (node (node (lf 990878240020267148) (lf 105565196386356) (lf 990878240020267148) (lf 990878240020267148)) (lf 811075) (lf 139103053652125) (lf 70927023726687))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 1532079) (lf 15301697636) (lf 1532079) (lf 1532079)) (lf 7315529805) (lf 1892455)) (node (node (lf 113810124955783) (lf 3211631) (lf 113810124955783) (lf 113810124955783)) (lf 12148170899) (lf 14430134419) (lf 16040960177)) (node (node (lf 14429642887) (lf 10603487262) (lf 14429642887) (lf 14429642887)) (lf 139100906021021) (lf 16711950553) (lf 8523800663)) (node (node (lf 999886538786652302) (lf 109964048269376) (lf 999886538786652302) (lf 999886538786652302)) (lf 112713432342661) (lf 69825498701855) (lf 1148553160883421374))) (node (node (node (lf 11208302727) (lf 3195211) (lf 11208302727) (lf 11208302727)) (node (lf 15906250925) (lf 138555109113976) (lf 15906250925) (lf 15906250925)) (lf 1695823) (lf 16711999657)) (node (node (lf 1204243) (lf 3506553) (lf 1204243) (lf 1204243)) (lf 1098977826827436180) (lf 8117540287063797563540) (lf 1007699)) (node (node (lf 32437673631771) (lf 139648580960286) (lf 32437673631771) (lf 32437673631771)) (lf 8523358271) (lf 1810525) (lf 2056315)) (node (node (lf 811043) (lf 14362894422) (lf 811043) (lf 811043)) (lf 56630687948871) (lf 123710025097375) (lf 3252619))) (node (node (node (lf 13490004103) (lf 3473751) (lf 13490004103) (lf 13490004103)) (lf 11879702671) (lf 16040845519) (lf 1007723)) (node (node (lf 29139004465157) (lf 3539327) (lf 29139004465157) (lf 29139004465157)) (lf 991273) (lf 9076798002144061571270) (lf 2056371)) (node (node (lf 981886983952621714) (lf 17046683683) (lf 981886983952621714) (lf 981886983952621714)) (lf 1144019321196232862) (lf 68725718491165) (lf 70926889492541)) (node (node (lf 810742502202318980) (lf 117661166649416) (lf 810742502202318980) (lf 810742502202318980)) (lf 48933166964805) (lf 70925010329681) (lf 3227925)))) (node (node (node (node (lf 106662426886276) (lf 3309873) (lf 106662426886276) (lf 106662426886276)) (node (lf 10920688686960707141640) (lf 14362173526) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1679555) (lf 59930162520101)) (node (node (lf 918828891648401540) (lf 3424613) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686313) (lf 15101206673) (lf 69826438291503)) (node (node (lf 117110136283269) (lf 10469531676) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311925) (lf 14564384981) (lf 16980549861)) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (lf 1859779) (lf 9298167940976811278492) (lf 115457138711704186634747998))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 139653278580836) (lf 1417261) (lf 1417261)) (lf 7315496973) (lf 13208400242012121219110)) (node (node (lf 927837191354310790) (lf 3482023) (lf 927837191354310790) (lf 927837191354310790)) (lf 29140480991253) (lf 48933972369429) (lf 1941713)) (node (node (lf 10134659209) (lf 10603749406) (lf 10134659209) (lf 10134659209)) (lf 106115557073053) (lf 6376104027) (lf 974935)) (node (node (lf 18144022470673) (lf 125357211287616) (lf 18144022470673) (lf 18144022470673)) (lf 117111747289221) (lf 69825364418639) (lf 70927023841345))) (node (node (node (lf 13355835527) (lf 3391821) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 5436465167) (lf 16711983305)) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (lf 516135) (lf 9003002018649834291348) (lf 679987)) (node (node (lf 87421711769747) (lf 548899) (lf 87421711769747) (lf 87421711769747)) (lf 69823216705567) (lf 68725718605909) (lf 8523833435)) (node (node (lf 55528088969221) (lf 15302418532) (lf 55528088969221) (lf 55528088969221)) (lf 98531217821735768159698950) (lf 140202699612319) (lf 3375365))) (node (node (node (lf 13490004101) (lf 3391835) (lf 13490004101) (lf 13490004101)) (lf 16040452263) (lf 1712209) (lf 2056427)) (node (node (lf 10182836931262867980292) (lf 98965710602256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1531963) (lf 9076798002144061472918) (lf 9224480056518695862450)) (node (node (lf 33537051025429) (lf 13087604776) (lf 33537051025429) (lf 33537051025429)) (lf 96718788228421268288176160) (lf 139103053766869) (lf 114852565098911132447113276)) (node (node (lf 1368103) (lf 13422649416) (lf 1368103) (lf 1368103)) (lf 12101424440460528091144) (lf 106390194929471084095537184) (lf 3440925)))) (node (node (node (node (lf 4630585349) (lf 3506485) (lf 4630585349) (lf 4630585349)) (node (lf 11342749833) (lf 139652339056726) (lf 11342749833) (lf 11342749833)) (lf 1794255) (lf 13134604253569890156580)) (node (node (lf 25840603766799) (lf 3359079) (lf 25840603766799) (lf 25840603766799)) (lf 12953460905) (lf 6107603027) (lf 16040911055)) (node (node (lf 5838659603) (lf 117658213859356) (lf 5838659603) (lf 5838659603)) (lf 68723570810909) (lf 136903762043081) (lf 16443547829)) (node (node (lf 86441664369572614550798358) (lf 126455917625396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 55531042054213) (lf 53332690034775) (lf 115457138711701987074490430))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4094009381) (lf 138553901154406) (lf 4094009381) (lf 4094009381)) (lf 15906513101) (lf 9076870067985174806694)) (node (node (lf 97316511015049) (lf 3473779) (lf 97316511015049) (lf 97316511015049)) (lf 103915996995749) (lf 102762974726248130400632852) (lf 974965)) (node (node (lf 10067542152) (lf 117658348077086) (lf 10067542152) (lf 10067542152)) (lf 139100905971885) (lf 14832853203) (lf 17114783975)) (node (node (lf 53330676293663) (lf 136352327729216) (lf 53330676293663) (lf 53330676293663)) (lf 8412670170696942895236) (lf 105785658228184424664121374) (lf 70926889590881))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 7449731087) (lf 2039977)) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (lf 3422871575) (lf 103367511432038939215151126) (lf 2007267)) (node (node (lf 120407060603027) (lf 14362001443) (lf 120407060603027) (lf 120407060603027)) (lf 106115691405471) (lf 68725987057749) (lf 16980598971)) (node (node (lf 88253503491431971867082756) (lf 1925315) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 127008023109831) (lf 140202699514015) (lf 3383707))) (node (node (node (lf 7379454313395251101828) (lf 3318163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8781505959783715618958) (lf 53331750363153) (lf 13429720636300764741676)) (node (node (lf 99516339626131) (lf 109960827043856) (lf 99516339626131) (lf 99516339626131)) (lf 12685107355) (lf 48934106603593) (lf 8121131093)) (node (node (lf 85837127663781805736280084) (lf 123156577386536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953567420) (lf 139103322218709) (lf 1139548161054703836)) (node (node (lf 96218610196615) (lf 139651399532616) (lf 96218610196615) (lf 96218610196615)) (lf 119310502125765) (lf 123710025179345) (lf 3522847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2956287850b13d9 0x295e1e4850309b5 0x29664d985051369 0x296e1e785a509b5) (w 0x297650085051405 0x297428585011421 0x1a4038801694bb 0xb2437182d094bf)) (q (w 0x298608881e50593 0xd74531c7510f35 0x127426f4a658e62 0x944129818c94cf) (w 0xd841b2823494d3 0x1b2c367879a94d7 0x1bc03b801694db 0x29c646d889494df))) (q (q (w 0x137627186cb09b9 0x1e12271c447012d 0xb323c2c7890dba 0x176427747898666) (w 0x23944344a738e82 0x137453bc84314eb 0x299253cc3c907f2 0x236253dc5af0f6a)) (q (w 0x29fe4418a7d91b6 0x2d2540c5f70ee2 0x29c0634a8384fa 0x1e9a542c4270132) (w 0xef2543c6e70dda 0x13443418a898076 0x1c643ae877f099a 0x17142134a8b8952)))) (q (q (q (w 0x1b842674a8d8b9e 0x1bb426844cf89ae 0x1dfa26bc7190efe 0x12fa547c7190eb6) (w 0x13ca548c49d09fe 0x2a560968a938e82 0x2a5e07d810b002d 0x235c54cc8e511c5)) (q (w 0x16ec3ba879b1537 0x5a54ec7510e5e 0x138254fc1270256 0x1cdc27f8aa18246) (w 0x1b9c27b4aa3893a 0x171c1ec84f189e2 0x2a9636d82cc89ef 0x2a9e08b83b309a5))) (q (q (w 0x2aa64d386831339 0x2aae38a871b149d 0x2ab63a686e50efd 0x2abe1af83630469) (w 0x27b2558c60d0c69 0x282a559c52b0a62 0x2ad655989fb0a52 0x2ade298852f13e1)) (q (w 0x2adc513852d13f5 0x26542948996956f 0x238c47288c49573 0x2af63ad87829577) (w 0x217255fc10f09a1 0x12f4560c86911ca 0x1e045294ac389b6 0x2b163a686e50e72))))) (q (q (q (q (w 0x27fa561c49d1585 0x1d3439c8ac78cba 0x29ac351827e9593 0x23544274acb846a) (w 0x2ab63878aac959b 0x25fa567c4930c05 0x2af2568c97b0a4e 0x2b5619a8ad38e36)) (q (w 0x238c56bc8e51101 0x130256cc5fb11c7 0x140426d8adb9582 0x1b6256ec49d0dfe) (w 0x8d256fc7df1172 0x14a45014ae186d6 0x149c4f64ae393e2 0x206a571cae30a5a))) (q (q (w 0x1774549481b9196 0x24cc4cb89a9094e 0x14845084ae59332 0x14b44f74ae793e2) (w 0x21ba573cae70a3a 0x2bae4528ae9916e 0x217a576c6d30c3d 0x2bc64418aef91b6)) (q (w 0x26c2579c8810be9 0x21a257ac9af0a52 0x2bde26d8ad795ae 0x1d32443c889110d) (w 0x232c4304af98e1e 0x2bee2e584f290c3 0x26d257ec6cf0f2d 0x1e0257fc9af0a5a)))) (q (q (q (w 0x1c8455f4b018eb6 0x79c51882349607 0xd3c3cd4b0583c2 0x2b763948adc960f) (w 0x2472584c1e10469 0x8d2585c913021e 0x14c44d24b0d852a 0x29ac5074b0f932a)) (q (w 0xa7c1c24b119412 0x2c56249860a9627 0x2c5e48d852d1241 0x25c258cc6790f0d) (w 0x265258dc97b021e 0x269a58ec9ed021e 0x282a58fc7150e1e 0x1e12590c9a5021e))) (q (q (w 0x1bbc3c04b238d06 0x1c3c38c8a0a964b 0x2ca619a8784964f 0x283a595c719132d) (w 0x2caa596c9a9021e 0x21fc4294b2b8e36 0x2cbe11384131026 0x2cc633986a30469)) (q (w 0x1d32599c3290672 0x27ec4f78b358e7a 0x1c6c38789a4966f 0x27ec38a89949673) (w 0x40c15782cc9677 0x2cfe5358382967b 0x5a5a0c29f06f9 0x7841644b4387ba)))))) (q (q (q (q (q (w 0x2d1e19a8782968b 0x12f625e86c50989 0x20525a4c3670705 0x50240ac2270faa) (w 0x1b8427a4b4b8212 0x2d3e25384d0969b 0xdf25a8c8830bf9 0x2d4e19a81e114d6)) (q (w 0x1e0a5aac6d50c3d 0x29425abc3410e36 0x1d7c11a4b598e5e 0x2a562ee8a9496b7) (w 0x2d762fc88e314c9 0x2c2c0838109132d 0x2d7e12482349617 0x1e125b0c9e3002d))) (q (q (w 0x2d962c78b638d0e 0x2d9e29085311435 0x2d9c4fd852313dd 0x2da645b886296cf) (w 0x187c2608b6b9132 0x2dbe57885fc96db 0xeb42c58101099d 0xaf436b84c296e3)) (q (w 0x13165b784c496e7 0x2d0a432c88910c9 0x232c4644b438726 0x2dd657788c696df) (w 0xd7c5bbc24f0469 0x172c2784b7986c6 0x2df6472889e96f7 0x1d5c3cd4b7f9126)))) (q (q (q (w 0x2e0e3ae854c9703 0x89a5c2c5830c05 0x1ce43a64b879026 0x2e2e2a7860a9713) (w 0x2d5a5c6c5d10c11 0x57c2a64b8f8b0e 0x2dd43a4415f8962 0x2e4e14f83829723)) (q (w 0x137a5cac6dd0f55 0x4a400b4b9794da 0x41c0a44b99825e 0x24e649c80169737) (w 0x2e76096812f0252 0x24f25cfc5670309 0x13725d0c9cb153e 0xcec1c24ba38a0a))) (q (q (w 0x2e9e46588dc974b 0x1bda5d4c5670ee9 0x153c3ba4bab8a82 0x26542848996975b) (w 0x2ec63638774975f 0x2ece4bc850912f5 0x5225dac0e70289 0x2b344574bb7820a)) (q (w 0x2ee634c8acd8826 0x23a45ddc8cb10d9 0x2efe4658846977b 0x2f0e1fd8bc1910a) (w 0x1d6c3d34bc58bf6 0x20964658824978f 0x20445e4c8c30f99 0xcfc11a4bcb8012))))) (q (q (q (q (w 0x2036465880c979b 0x21425e6c32d1799 0x2f2620980091792 0x2f3e3ec88d90ee9) (w 0x17f453fca7f0ee9 0x2c2658482ce97a3 0x1cbc5e9c5a709b5 0x217c46d884497ab)) (q (w 0xb325ecc3f317af 0xd0c11a4bdb861e 0x75430f432f865e 0x2f76471879a8687) (w 0x2f7e1a985af0bf6 0x3923e9c7d50fa5 0x234c42647d5855e 0x18625f0c4130fca))) (q (q (w 0x217c44a84bb0da6 0x221c2f94be38fb2 0x29ec2d78be591da 0x2fa6444887097cf) (w 0x1d3c3cd4beb9052 0xdcc5314bed8692 0x235c47485f70eea 0x21b43ef87db1102)) (q (w 0x127439784db10d2 0xdce2af87050ea2 0x12fa3edc75d0ded 0x1f7e386856101e6) (w 0x17da5f7c7510ee9 0xe7c4d74af795ee 0x1cdc26d4bf1936e 0x29fc2fb4bf3893a)))) (q (q (q (w 0x2fde56b85f697eb 0x212a5fcc7630469 0xcdc5574bfb9112 0xdfa5fec3850706) (w 0xa5411a8aaf064e 0xe7c25d4bff97fa 0x300e43088dc9803 0x1f3c602c7cd0011)) (q (w 0x12f45eb83f48f9f 0x12fc5608bd2980f 0x301a5e9c49d0e5e 0xe7c4ce4c0788ee) (w 0x10c43b84c09932a 0xefe01e83be9817 0xfd2415c7dd1055 0x5a1fac5fd1782))) (q (q (w 0x5640c94c0d855e 0x1f763ee88208327 0x20861d383a113e5 0x17f25e5cbcb044d) (w 0x11fc1fa4c0f9782 0x3046408822687eb 0x104a609cc03097d 0xc9411a4c1590a2)) (q (w 0x187c0e882c8982f 0xcf419582349833 0x1bbc1808b088657 0x1b3c3ba433d8cee) (w 0x1f6442f88d90976 0x23663698c188fb3 0x1d842eb815b0a99 0x30662b084c49613))))))) (q (q (q (q (q (q (w 0x202a60dca711089 0x944166480b94e2 0x307e45b8848983b 0x1302158c0e10561) (w 0x157425d4c2197ae 0x1f243e380089847 0x24ac2b084be8f8f 0x30962b085f68f93)) (q (w 0x2fe21b9c5a706e5 0x2fdc5ea4bf98cee 0x1d6c3d44bf78b4e 0x30a624e8bd4984f) (w 0x642615c031002d 0x24c0ca4c2d82ae 0x137456b85fa8127 0x30c608d81b4985f))) (q (q (w 0x30ce4be85a71319 0x1ec261ac15701c9 0x15845e94c3786d2 0x1c40624c398e1a) (w 0x30e60798c389877 0x32a61ec11b027d 0x16342684c3f80f2 0x310e0ad81909883)) (q (w 0x311618583090ded 0x30ea623c47b0be5 0x1d8c61b4c3b8112 0x30de13a80b48ec7) (w 0x1382624c07d0291 0x2fae39b82e317d6 0x30fa60bc331182d 0x300c25d4c3f8542)))) (q (q (q (w 0x134a625c39f0ef2 0x23944494c4d894e 0x16ec1a9879a989f 0xd740918bea98a3) (w 0x315612481f298a7 0xb3416583850222 0x9241c24c578666 0x3166166803903e6)) (q (w 0x229c30f820b0c71 0x1c2442588891136 0x30244ce83f90c1a 0x1b343d0420b932a) (w 0xa3c60b4c5b8c6a 0x2a4262ec38306fe 0x1b9c2664c5f8ada 0x3186292857f0e9a))) (q (q (w 0x1ba43c086270595 0x318e38a874d0dca 0x1e041bf868f14d5 0x29aa632c75b066a) (w 0x319e1bf83850532 0xb2a59ac51b1669 0x93c3c086ef0492 0x31640f58aae98d3)) (q (w 0xe0a635c2cb06fe 0x305c1b18c6d8522 0x6ca638cc6b18df 0x2a406540b18162) (w 0x31d62b684be98e7 0x31de0a78151165d 0x23a263cc4930821 0x14943a64c7b9196))))) (q (q (q (q (w 0x2f5c1fe4c7d8e26 0x31fe38a8b3497af 0x2662640cba7112d 0x17042774c83966a) (w 0xe1412482c8990b 0x32262dd8a50990f 0x322e5338ac1097d 0x323619a8a49182d)) (q (w 0x323e19383370469 0x5ba648c29b0469 0x9340c681950aea 0xa6c1c24c93870a) (w 0x325e38484c0992b 0x194464cc9b717e2 0x15b460987749937 0x327657584e09827))) (q (q (w 0x7cc1654c9f8c76 0x29aa650c22b055a 0x328e1bf83850536 0x138262ccc590595) (w 0x2282574c84915d2 0x1a5c5974ca591b6 0x1b4c31c4ca78d2a 0x32ae01e81f29953)) (q (w 0xfe2574cae907f1 0x2fc45744a7794ee 0x5b2574c3eb093a 0x2b042704cad8a86) (w 0x1ccc1e484ff1522 0x13fc5744caf893a 0x1c54173898e95d3 0x7ca658c52f0e9a)))) (q (q (q (w 0xbc1288cb38ca2 0x41c0a482cf059a 0xb3a65ac52f0412 0x32de0858149005e) (w 0x2a7a65cc5bb14c9 0x1b5c2724cbb996e 0x32f6413886f05c6 0x183431c88a5116e)) (q (w 0x19444d789b70792 0x1b441714cbf8cba 0x22dc47488270f42 0x1b4645188a51196) (w 0xd7465fc5bb197d 0x26b408d8cbb126a 0x48c65f4cc18a5e 0x217464d4cbf86ba))) (q (q (w 0x6bc1828cac9937 0x136c2ce8605036a 0xf2464d88e510d2 0x26c44d7849d09fe) (w 0x3ec087806f0096 0x51c0a180e7152e 0x32d46608cbf126a 0x26cc0fc82e7131e)) (q (w 0x1c8c39c873d1386 0x26b465886db0dd2 0x31b2656c52f1372 0x229c31c4cb1955e) (w 0x21c643886d51112 0x3cc18f856d16e5 0xdfc1488c1696e7 0x21c45f54cb58706)))))) (q (q (q (q (q (w 0x3252438c73309c2 0x330e5578beb8662 0x3316557833118d5 0xd7409185bb1979) (w 0x6b42e2816c997b 0xe0c07d826f036a 0x160c246860a998f 0x1b463688636891b)) (q (w 0x14d40bf814f194d 0x123c47f8427036e 0x19f435e8497090e 0x1fd43bb86790cf6) (w 0x27dc4ad89c711ae 0x14ea664c7030ea2 0x300c3bb4ccb82a2 0x19ec667c4c3199b))) (q (q (w 0x225a668c703074a 0x320430d48979196 0x334e33e81d30eee 0xaa46658cd1194e) (w 0x2394411887505c6 0x12742b686d11992 0xe0c0738b1d04f6 0x16ec0f98291059e)) (q (w 0xcc460b835d0246 0x1834381891b061e 0x27cc62b8c591276 0x27f43288c710ea2) (w 0x1c8c104895b13ee 0x1b6c3748cb703f2 0x1c0c6694cc98a5e 0x8c0db808699a7)))) (q (q (q (w 0x21740c1817f0986 0x234c47287e50fea 0x544665880f10ea 0x3322011cca7044e) (w 0x19744fc47e58cba 0xcd46318c589993 0x14bc10487e519ab 0x1f9666486e90db6)) (q (w 0x1f9466bc65d1329 0x33661c583c90fcb 0x6dc35e84971205 0x1fd43bb817f0cf2) (w 0xbec41688e511ae 0x329a416c2a9029e 0x1ddc261867b093e 0x1c0c3a888d710ba))) (q (q (w 0x186c405821699b7 0x329c02f81d70cf6 0x47424f81470012 0x7e417186d90236) (w 0x1c0c3a8835d0c1a 0x329c2da8022823b 0x22e408e86d719a2 0x1c0c66d88e51046)) (q (w 0x89c40888c30f9a 0x18343a8856d19a6 0x19ec24f84128047 0x235c42e87770986) (w 0x8c31b889f11ca 0x89c409887f10a6 0x15b41cf8cd3105a 0x39c087827b1402))))) (q (q (q (q (w 0x1d4438182cf0706 0x28740f9825b0522 0x305c48f860d06ba 0xf3418783350662) (w 0x315c509893f078e 0x19446388b3718b2 0x1c8c3a382090cba 0x257c50c81f90716)) (q (w 0x1ba465b873d142e 0xb3a08ec52f0db6 0x4744cc46d78c52 0x186208ec73d19b2) (w 0xf2456447cd96d6 0x14bc173811d143e 0x47639e87390db6 0x1e02405c33518b1))) (q (q (w 0x23943fa48118cf2 0x544665817f10ea 0x123c54448758946 0x1b6c30584cd09a2) (w 0x31ec45148b98dce 0x31ee65e89329513 0x264c4d18a8d1265 0x26a466a8a5299a3)) (q (w 0x1ba436d8cd499b3 0xe1414d8aae99ab 0x31b411a4cdd86fe 0x337419c8329155e) (w 0x229445b8cbd1266 0x19444ce860d0c72 0x1b6c66a89a31906 0x22dc4524cdf8e46)))) (q (q (q (w 0x183465e863919c3 0x19446388a35129a 0x337c50e89a71492 0x1ba436d852f19b2) (w 0x336639e87390e46 0x314c3f284ff1409 0x1b54369838f0c1a 0x32f445b88a50c72)) (q (w 0x104a36ac1f90e46 0x1e8433d849f0b7a 0x23a442987770986 0x232c43f88d710ba) (w 0x227c451881311ca 0x334c31c82270046 0xe7c3068041105a 0x284c54b87050ada))) (q (q (w 0x273c500891f166e 0x1b544af89cd142e 0x1cf439187470ea2 0xc3c62b865d03f2) (w 0x7cc167810f01ce 0x19441048c590662 0x1ba436d852f196e 0xe0c13d834904b6)) (q (w 0x15b465740238522 0x2cb409187031027 0x287c5648a37125a 0x286460b4c5381ce) (w 0x43c62986d50046 0x315c19881f3059e 0x1ce4104865118b2 0x1b6c3748cb70e7a)))))))) (q (q (q (q (q (q (q (w 0x331c60b40238a5e 0x33140a18333064a 0x217a635ccbb18d6 0x2a4431c8ca5994a) (w 0x250c382856d0c1a 0x24fc49d890f127a 0x18142ce8ac2998f 0x16642b684ff073e)) (q (w 0x27e450489271462 0x31c420d84251432 0xb3c073810f198e 0x316462b833103e6) (w 0x824011865d0ca2 0x1d9c0fc873d0e46 0x14bc36d86e9196e 0x302427f84c08047))) (q (q (w 0x1822561c3eb093a 0x109c5468c59890e 0x22e645c857d0ae2 0x13fc36c82d509c1) (w 0x24cc45c8997093a 0x22dc43788bf197a 0x18343818639114a 0x1f941f58651133a)) (q (w 0x264464189a90ea2 0x336401189931346 0x1ce408e81f905ce 0x14bc10486db0e46) (w 0x172c3044023995a 0xfdc27f84771332 0x224c30f82130416 0x18e444f88e51086)))) (q (q (q (w 0x267430683eb1812 0x26642e584ee823b 0x472546c3c30792 0x1be43708a8d03f2) (w 0x4763a687150e22 0x336c65384b71995 0xa4414d823505ee 0x1dbc48986930d7a)) (q (w 0xd7453285850f42 0x153c4d484270ea2 0x16742e485c10b8e 0x11dc4cc86090c16) (w 0x19ec10583f709fe 0x186410981d30cf2 0x224c43c88e90c3e 0x228c47288cb1086))) (q (q (w 0x254c4d18993113e 0xfac60489a11322 0x18e20e9c99d0c1a 0x18340e984b783f2) (w 0xc8466941d3933a 0x21dc46d87fa8edf 0x127c0a88ccb033e 0xbdc0db876f194e)) (q (w 0xa6c151823511ee 0x112435e89130522 0x182c349854f0b0a 0xd74214848f0da2) (w 0x7e44d484270ea2 0x17242e085c70236 0x266427784f50b3a 0x24cc0e983c30792))))) (q (q (q (q (w 0x26843068735023a 0x264c4d189531322 0x1be43708b1f133a 0x14bc3a687150e22) (w 0x121c2e38608823b 0x17042ba860483a7 0x1fee35983828da3 0xb9c08e489f8f52)) (q (w 0x1af423786aa823b 0xb9c4cb46ab8c12 0x1d3438a8713023a 0x2996656852f0046) (w 0x2cea546c65d13d9 0x1d343a3865d05ce 0x1dc5db4b1f8a5e 0x334e17389a898e3))) (q (q (w 0x2c7a66cc2e71339 0xef2011c02314ca 0x134c2be8629081a 0x43c55f8149059e) (w 0x1ba4173899f196e 0x276c389874d0dce 0xb9c4cf4a658a5e 0x14bc3a68715163f)) (q (w 0x299c56084ba99b7 0x24942dd81230ada 0x267c6358c57128a 0x285424e84ff05ce) (w 0x1c8c39c873d1482 0xe7c66d86db0dd2 0x197432889f5145a 0x14bc4ed8a3b0412)))) (q (q (q (w 0x29965328a070e0a 0x1c3c3a68cd5163d 0x8c2978a65147e 0x2532011c209195a) (w 0x2c7e50e8a530b76 0x315e3108c810eed 0x50a44cc8b71131 0xb22635c147005a)) (q (w 0x3ec52f4cad820e 0x8a52fc1470286 0x9ac1c140238c8e 0xcc460b8aaf19ab) (w 0xe1414c8aae99b7 0x2a413f4cdf86fe 0x305c66d8aaf051e 0xb32671ccdf0662))) (q (q (w 0x39c672c7830dde 0x339e25d84c10a9e 0x74437788110c41 0x323a408c2d1059a) (w 0x2e9c4644ce98522 0x1ecc464c7490eea 0x13825d3c6fb0ea2 0x29d44624ceb9952)) (q (w 0xf243a484dd19db 0x15b45d34cef8a0e 0x1d22678c7250a02 0x33b426f4abb9576) (w 0x33ce280849d0e92 0x299a67ac1590619 0x2aec5314bbd977a 0xb2267bc7250f66)))))) (q (q (q (q (q (w 0x12fa67cc02d005e 0x33ee3a48b7596ea 0x134a67ec2ef1489 0x30ae37a82af1856) (w 0x305c1568c950469 0x1641024c95948a 0x1a0c3c04cff84e6 0x340e1838ca11a03)) (q (w 0x286a682c2ef1415 0x341424e8d0785de 0x21a2684c5270a3a 0xe7c270861f189e) (w 0x28ca627c60d0792 0x12ec1cf8d0b8c82 0x299c43488e510ba 0x1cbc2dd856d0e0a))) (q (q (w 0x29444a58929149e 0xbbc27d8ab71416 0x2d7a686ca6b155e 0xab41c28b5f84da) (w 0x344616682d11a1f 0x48c2dd8bbd1971 0x31d44944d138e6e 0x345638280e7020e)) (q (w 0x2d7c68bc3071a01 0xcd440583850596 0x239442e8d15149e 0x48c2dd8a6710d2) (w 0x282c27d8cc51296 0x202e52887370a4e 0xb041c2826d1921 0x202e104880b055a)))) (q (q (q (w 0xe141248c950595 0x202c53583650662 0xe1412482d09017 0xccc68642d18662) (w 0x252c0918d11066a 0xbbc40582d1155e 0x202e67e85270bd2 0x34244058cfd1969)) (q (w 0x48c661894a9017 0x7e465a834910e2 0xbbc55b8a3d0792 0x13ec2f48cfd1016) (w 0x202e28e8d071a12 0x33ca648cced0e91 0x43c2694c958e52 0x31a468182349987))) (q (q (w 0x34441c2810b04da 0xbbc527833506fe 0xdc40118cfd0412 0x33ce1778a4e99db) (w 0x30361668cf91819 0xccc0838b9b009a 0x1af422283c09a07 0x299a1e0c49318f2)) (q (w 0x13fc5488c799582 0x9ec1e08d0793f6 0x278c2dd82910706 0x1bac3d443c18e0a) (w 0x31b2684c73f0c7e 0xf045288c6d94d6 0x16621e0c331182e 0x182c208853d0886))))) (q (q (q (q (w 0x341c208c4930c12 0x15b438287670b76 0xf046514d079252 0x341c52889290ada) (w 0x1a7431f43c18e6e 0x32bc51e873f0c22 0x29441e0841113f6 0x1c1407387671a0e)) (q (w 0x286c39b89290ada 0x16c54f894b1732 0x2c844f18a9700b2 0x46c085810f0566) (w 0xf065cd8149028e 0x336c55787fb0c7d 0x7a455744118662 0x4d4637837f0592))) (q (q (w 0x1e9a308c00d0016 0x16ec51e8a510d4e 0x2a8c53383c90b3a 0x12ec42f88db10d6) (w 0xccc60b89290ada 0xb223fdc49d0e6e 0x1fec1c28c6f98aa 0xe7c4f18a9f1296)) (q (w 0x4e4308811b1466 0x147450d84fb0412 0x17a455b85271416 0x184634e87a68273) (w 0x28f42ce85bb14a2 0x1cdc0918caf14ce 0x2a7c66e894a953f 0x217c2b688db10d6)))) (q (q (q (w 0x41c1638d151252 0x127409c813f01ce 0x1b6c36e86f90e3e 0x202c55b8a0b1436) (w 0xf0427d85270a3a 0xdc40118cfd0bd2 0x230c0758c048273 0x104c63b885102fe)) (q (w 0x19f433d80a1013a 0x1fac3fb87770176 0x14d442388cb11ba 0x11dc247859907ee) (w 0xf0c27686090c0a 0x12d40db87030ece 0xb3a05dc39f0ada 0x18fa1e0c6df0de6))) (q (q (w 0x1d4433280bb0e86 0x33fc535827b14a2 0x278452182910706 0x96c4948a3312d6) (w 0x129c66140bb93f6 0x2ec50546f38e42 0x17c096894b0de6 0x305c1988333061e)) (q (w 0x2ec65881348177 0xc403b89090782 0x3400c802f00e2 0xcc402681370412) (w 0x112434840bb982e 0x1fa3f5c6bd0c16 0x9ec3f584970926 0x1ea2423c2910706))))))) (q (q (q (q (q (q (w 0x29ac428c38304e2 0x305c05d884690bf 0x1343b382090662 0xe1467c8c6e8177) (w 0x4dc10480bb153f 0x182c29e85988177 0x30ac34286b70c12 0xc465b83c10c5a)) (q (w 0x262602c71f005e 0x125c06486bd089a 0x9e413d865300fe 0x22226c2910706) (w 0x20463b47d38fa6 0x30ae0db817f030a 0xb4460b8c050899 0x2ec38f8d03181a))) (q (q (w 0x33f41048137009a 0xdc401189e30ece 0x170427840bb8272 0x2a4427f8bd685a3) (w 0x123c21382d11436 0x30364f18477090e 0xa441c1827b0d79 0x179c36d8b4c98df)) (q (w 0xa6c11a8a6b1942 0x305c1bf838519ba 0x166420a844918de 0x3034304860b0a7a) (w 0x8245a6ca33073e 0x24a42b687050ece 0x1a146374c0d93f6 0x171c2134685891e)))) (q (q (q (w 0x31e266dc4f105a2 0x2a4427f85bb0246 0x1a1466d8c799436 0x2abc528894b0e62) (w 0x305c14883831596 0x1a164f183250662 0x27c63b83211855 0x1ff40d0819f0142)) (q (w 0x332a565c1b70fee 0x30ac1908ca7093e 0x23a43d086950d2e 0x1d442b687f710f2) (w 0x1fdc40682168fef 0x10a43208a3d03f2 0x290c2788cdb0b3a 0x1cc44b589e113c6))) (q (q (w 0xb2c39881d118f2 0x29ac17b82ad14a2 0x9b414d894b046a 0xdfc1c28cdd0692) (w 0x1c7c2b687050d0a 0x14402589fb181a 0x24244948a6f009e 0x3ec0878b21152e)) (q (w 0x31ac52f80e7020e 0x33f415980bb0286 0x17c1b8802313c6 0x48c3fd40bb8272) (w 0x28cc1cf84111296 0x85e1e48a3d0786 0x15b44248b690975 0xccc10b892907f2))))) (q (q (q (q (w 0x2a7c519839f093a 0x1b7436f86f90e3e 0x4f45058a1b0db6 0x149c28e880b156e) (w 0x4e402f80bb09f6 0x8c67e82090bd2 0x1941fe40bb86e2 0x2ee17780ba8273)) (q (w 0x2ec67682ef1555 0x226c5aa82e28177 0xfdc42588891052 0x27ec31f839f0786) (w 0x1dc398866508ee 0x9ec4238a510fd6 0x28cc5058c1714d6 0x1c5438f8721148a))) (q (q (w 0xcd436d86df0df2 0x46c1a483850662 0x85e026838319fe 0xf0c472884307ed) (w 0xe7c171863f1046 0x28cc33284771416 0x1bcc4fd86e9054a 0x301439887eb0782)) (q (w 0xbc0188077196e 0x29144f18a5104f6 0x4a459a836f16c2 0x33fc08d8349025a) (w 0x211a1fbc149009a 0x2abc09a800d089a 0xcc41998335182e 0x1ba465d4411809a)))) (q (q (q (w 0x277c522836f0e9a 0xe0c1fb84110462 0xcc41928333066a 0x29121fbc149070a) (w 0x85c1fb8a6b1712 0x5241c283310706 0xfde1e48870842f 0x27fc24e841189fe)) (q (w 0x85a226ca0f143e 0x83c10882150412 0x341a10bc0bb0502 0x29444a58a1b0e62) (w 0x29ac5578b9900b6 0x29144f18a0b16c2 0x228431b46df8236 0x19ec44a8ca711b6))) (q (q (w 0xa0c4168c570c3e 0x240c2b6839f0c1a 0x273450b89ef1426 0xa0449f891f12be) (w 0x1f92141c7050ea2 0x127420887e5938a 0xd241c2830f0506 0x197439182810706)) (q (w 0xf2436a44118ca2 0x28045d08a8d0fef 0x109c29a84108ff7 0x4c2478487092e) (w 0x2abc13d81350fd6 0xcd41c182b3182e 0xa041c283310666 0xdba405c6510236)))))) (q (q (q (q (q (w 0x203611889df1976 0x1944226880b0ff5 0xe0c1a482b30cba 0x299439c811b0502) (w 0x1d3439c880d0e76 0xb0416386df166a 0x42c07d810f026e 0x83c108821701ce)) (q (w 0xe1419883250666 0x85e05d82810706 0x12c4fd86851699 0x15b43828051009e) (w 0x24a45058b6114de 0xccc19a8a4513c6 0x3ec0738c6b028e 0x331a226c143021e))) (q (q (w 0xa0c3f281230792 0xd241c2830f0822 0x194432e82810706 0x1fdc49e42838e46) (w 0x19441418a01151a 0xa0c629894e8507 0x123c24384270a6a 0x211c3f5801300d2)) (q (w 0x82460b8aaf04f6 0xccc19a83830566 0x2cd408780e70662 0xb1c3a687390ca2) (w 0x301a141c281070a 0x15b427f83c9073e 0x28246648a310d7a 0x19cc33889271432)))) (q (q (q (w 0x191c3288a650506 0x854104844d166a 0x51c199820f0422 0xb1c08780e718d6) (w 0xa041c282170286 0x43c36a42118176 0x1f940f983c9059e 0xacc104865d0ca2)) (q (w 0x253465b8a3f0dd2 0x2874374873b14a6 0x2cd43a68a6b155e 0x8445278aab1492) (w 0xe141c183350662 0x28f2108c0bb0502 0x252c0918d0d07ee 0xccc1988349155e))) (q (q (w 0x13ec1c28383066a 0x282c24e8a45156e 0xa0e05280ca842f 0x149c28e82171435) (w 0xa042f482110a5e 0x2ee17780bb041e 0x2a72108c72f18a1 0x1dd210bc7b706a6)) (q (w 0x5e40cf42818ada 0x1ff426084bb0823 0x21b447288cb10ba 0x13fc1cf84df10d2) (w 0x26fa226c709093a 0x1b5605d868585d6 0x31d236fc60d0c6d 0x1bfc24e85011722))))) (q (q (q (q (w 0x1fae60e82ce8fcb 0x330236ac2ef0da9 0x26cc4e189b9041e 0x4d23fbc7150046) (w 0x1fda3fdc00d0016 0x1ba459a80bb05d6 0x1d3439d87390e46 0x326a3fbc6d50e2a)) (q (w 0x13fc24e863916fa 0x26bc4d8860d0792 0x197445c80e7136e 0x32fc49a81430ca2) (w 0x26cc4e189b9041e 0x2ec4d689bd0046 0x1cec39c8723166a 0x1fdc36a87150e9a))) (q (q (w 0x1fde61083f88dab 0x1f9236ac2eb0da9 0xbbc4df47e58e52 0xf244dc47fd85d6) (w 0x203641c88369017 0x18e2411c8ef06ee 0x20b639983c90c1a 0x20de3a887b70ee9)) (q (w 0x2ec36a852f0ff9 0x1b565fc87a88177 0xb3c26983b103e5 0x13c02a80c28763) (w 0x21265578382908f 0x228a425c4ff14cd 0x127463a48699196 0x3252436c6fb0a02)))) (q (q (q (w 0x167430248958dfe 0xce419482349147 0x278e37d8cf691cb 0x285e38680f318e9) (w 0x8be114822f068d 0x297e4728271184d 0x134a532c49d1915 0x2a5e0a48a6f8062)) (q (w 0x2a7e37386db021a 0x82a5a6c3c909b5 0x265427f87330792 0x1d444118c508417) (w 0x1ffa411c72f06a6 0xbbc4d247ff9072 0x31ec4d44b5585ce 0x22dc3a687391172))) (q (q (w 0x20b44cb88a50e26 0x265466c820b0792 0x191c32e8651133e 0x1cdc5aa89a31326) (w 0x83c10a852f0176 0x2ec5aa82eb0046 0x267c08e89948047 0x2ec4c786470cba)) (q (w 0x320c39e8713132e 0x2d5417580231332 0x153c45140238176 0x4763a887988177) (w 0x2d62011c2e70045 0x1d44628420b8e52 0x1eac3518bf8841f 0x276c21342158f5e))))))))) (q (q (q (q (q (q (q (q (w 0x19dc37587610c7e 0x32ac16748a38f4e 0x135c37a86890d06 0x149c2bf8abf099e) (w 0x2b8410a48a5821e 0x1cfc34e8763116f 0x22e6091894c8ec7 0x2fe411a83690f55)) (q (w 0x1bbc338878093b7 0xcd41bf82cd1a22 0x1eb437287ae957f 0x31a45ad87828f5b) (w 0x27f41cf8a348f5f 0x2d66157813495c3 0x2da601a825303e5 0x138a239c4731505))) (q (q (w 0x15461b44e3806e 0x1d9633b87649507 0xfa21f2c39307c9 0xe5c30943e98726) (w 0xf9e1c983e6872f 0xeea259c3950965 0xe441de43bb8722 0x13de28c84f6877b)) (q (w 0xefa309c6710d21 0xc2415843bf8722 0x1a4628b86f28563 0x1a02379c1070f11) (w 0x19a433f46818cd2 0x1e263748aa48cff 0xea21d5c3890755 0xe2c1e943a98712)))) (q (q (q (w 0xf5e1c583d687a7 0x77a1eac38b07a9 0x19ac34d41df8392 0x1a6633586988d37) (w 0x30a2307c66d0c1d 0x1c846614aa589fa 0x295e3998a569733 0x2c1a52dc73314b5)) (q (w 0x1c2c1a14b078e62 0x83e397820e9743 0x2e9a602c33f18d1 0x1cc465e4ba78e4a) (w 0x2f4e27e8bd2980f 0x2f9a1b9c4fd06e5 0x1b7419e4be78f6a 0x2dce3838b72867b))) (q (q (w 0x2f7a545c4231515 0x1ccc64f4bdf8f7a 0x30763998cee981b 0x315a610c72d18b5) (w 0x16cc43a4c298e06 0x30ae3358ca690eb 0x319261bc22b1925 0x4c5424c518e2e)) (q (w 0x314e38d8ce6950b 0x313a408c71b1021 0x1f440044c4f8e66 0x263e580088fa3) (w 0x122014c7d70051 0x203c11340498fc2 0xbee41782fa844f 0x104a3e5c84d0825))))) (q (q (q (q (w 0x214c20947d7909e 0x104e42a84128fc3 0x14ea21cc8570871 0x21ec29d480f90ee) (w 0x14ee43c853a905f 0x183a426c88d0c1d 0x223c307484f9122 0x214e45d86d88c1f)) (q (w 0x1b6242ac8bd0db1 0x22fc36c48579182 0xbee46d82fa8db3 0x203a21cc8db0871) (w 0x236c429480f91b6 0x2156465885490a7 0x1fe2417c889105d 0x20e402447f99072))) (q (q (w 0x89e46982268093 0x20123e5c8d30f95 0x2354004480591aa 0x1f5e46a87d68013) (w 0x20f23f7c8c30fdd 0x230c42048399186 0x2106461884c907b 0x1f823e8c87f0fa1)) (q (w 0x20cc3f447e190fe 0x202641988088fd3 0x1fc23f9c8330fe5 0x20cc3f347f19066) (w 0x20ce4ef80168fcf 0x5a20ec41d002d 0xe4400b4395872a 0x21364ac80168723)))) (q (q (q (w 0x5a1c3c387002d 0x105c00b43938726 0x108e2118016882f 0x5a43bc977002d) (w 0x271c00b487993ae 0x21fe4e5801690f7 0x5a444c9ad002d 0x27ac00b488d93ce)) (q (w 0x22464e78016911f 0x5a45dc9d3002d 0x23f400b48bd9326 0x5e48c8016917f) (w 0x109a00ac015084d 0x4c213400f801e 0x109e0e7884e8027 0x2102307c1cf0c1d))) (q (q (w 0x1c4c6304841839e 0x83e3db820e909f 0xdca460c71b1809 0x13f461c43738f7a) (w 0x232e20c8a8a9187 0x297a469c1bf17bd 0xcdc61b48d586f2 0x23f60058a8491b7)) (q (w 0x7ca48cc1d50c41 0x256616787eb005e 0x3c009801516c1 0x17340094977948a) (w 0xabc16749938b86 0x43443b49ad83ce 0x141c4f649c781fa 0x1bf450249cb8a02)))))) (q (q (q (q (q (w 0xf244cf49cf8dfe 0x9ec1b649d3932a 0xdb63ad8bc70f56 0x137425283cb0f9d) (w 0x11f421c49d789be 0x19ec2b7839d0106 0x10e60f282ce8107 0x11f63e087bb14a5)) (q (w 0x277e394850114cd 0x244a4f3c5011a25 0x28d218bc3170636 0x180a4f5c6fb0dfa) (w 0x2a162e68a5f890e 0x2c0c545c4ab0721 0x1c044ce4bdf899e 0xd941c14c058dfa))) (q (q (w 0x135246ac8e511aa 0x9e40614c378732 0xe41654c3984da 0x316e65082ad18af) (w 0xdfc460826d046a 0x652630cabf070a 0x2f22632c2c916d2 0xff25e4c4a1093e)) (q (w 0x39c46c4c0f981e 0x236638484bd0976 0x2d6a634caef14e2 0x93e3c28783049e) (w 0x1cf438985150e99 0x31d63ad87aa96b7 0x318619a871b18c1 0xb3401c825503e5)))) (q (q (q (w 0x1e143c186ef0596 0xab462d82cc98f3 0xa64147823498b7 0x320e1a4837a98f7) (w 0x2e02645c35d1279 0x7e436f4b818b42 0x168e2d185f69927 0x1e9a64ac2ad19e9)) (q (w 0x39264dc6930b3a 0x55c15784af0262 0x238c2fb413181fe 0x327e2a885a11702) (w 0x17da650c5510975 0x1d0463a4ca78b42 0x168e2a885a29977 0x329a65ec5d312ed))) (q (q (w 0x16bc3cf4ca78aaa 0xf645394cbf86ba 0x11242bb89769983 0x330e3ad8b010f06) (w 0x2222663c11709a1 0x332e0078013002a 0x223a66dc0890199 0x339e526800f0026)) (q (w 0xe02035c06b0505 0xd5c3cd4ced86ce 0x73c30d896286af 0x1ffc0cf4cef8392) (w 0x20c41914cf791de 0x20c601b83bc8647 0x13c267fc66f0ee1 0x1d543ba4d038bb6))))) (q (q (q (q (w 0x2a9a683c3150eab 0x98c3cc4aa78e42 0xe2425d4d0d84be 0x22ac3404d11871a) (w 0x8f42178d158f96 0x19a468a4d198cd2 0x12043e588589a2b 0x1d0c1ed84ee90b3)) (q (w 0x129c28984f29a37 0x33fe3348cfe9a3b 0x8ee33e823b0ef1 0x347e33d83a517c5) (w 0x18e2188c3110ea9 0x97436f4d21808e 0x2264466425d84c6 0x348e22e8634919b))) (q (q (w 0x349619a83331255 0x1862690c0451a41 0x19ac3cb4d278c1a 0x9840d04d298cde) (w 0x10d430c425f84be 0x10d656a89e884c3 0x1dfa690c60d1a41 0x11e41fd4d2b8cf2)) (q (w 0x34be01e83909a5b 0x21e2698c68903e5 0x34ce00780150026 0x233a69ac7270dbd) (w 0x45426a4d3797f6 0x26f46654d39894e 0x10ac2178be29997 0x1f143df89c09a77)))) (q (q (q (w 0x34fe45886989a7b 0x19b6334866d0c31 0x350626984430b2d 0xcfc6a1c6891601) (w 0x316c11a433f8e36 0x351e00a83929a8b 0xd9c10a829b0701 0x22d645a86988703)) (q (w 0x22426a4c34115a5 0x286400a800f0026 0x17ec5e083fc9a97 0x40c3f583b09a9b) (w 0xec65538721055e 0x35125e1cbc30bf9 0x1b1c3ce4d45979a 0x1cd4649479d8f3e))) (q (q (w 0x324e53582148f3f 0xa6c1488a6b0da9 0x353e45986988dab 0x346e28984a71a35) (w 0x28a6a8c35b170d 0x13c26a9c1a10fd2 0xc0462d4d558786 0x134c22183bc8603)) (q (w 0x340818d5789a2 0x356e3af87809ab3 0x32ec5e3827b13b5 0x16bc5294d5d867e) (w 0x1a243c04d5f929a 0x358e11a8bcd1ac3 0x1ed46b2c75117e9 0x4c6974d678b5e))))))) (q (q (q (q (q (q (w 0x35ae00783bc9ad3 0x35b626884d30886 0x8526b7c82b1151 0x16843f04d7186d6) (w 0x1b0c30e45a18b56 0x328624f8ca09ae7 0x339e526801519cd 0x13426bac7310f31)) (q (w 0x24da6bbc4a70a2a 0x305a6bcc9e90bba 0x337c6718c5d04f6 0x338e2b385f699bf) (w 0x35ee14d82910469 0x19cc33b87a71499 0x35fe19f8a6a9afb 0xdf26c0c6ef059d))) (q (q (w 0x1a9c3d64d839af6 0x36161988c1714d6 0x361e634830f0fb1 0x23fa6c4ca710c31) (w 0x23fe4fc893b19be 0x282449e8cdf1201 0x362e15183849203 0x351e1ec83dd1a8d)) (q (w 0x2a9a1c9c1030725 0x176c2774d8d894e 0x19d41cb4d8f87b2 0x364608184d2872f) (w 0x17dc578caf1097d 0x315e62b82cc9b27 0x1e5a6cac4af0729 0x1e5a6cbc5f711c6)))) (q (q (q (w 0x1a8c3d44d998ea2 0x1a1c2c48a8e9b37 0xa4c05480c89b3b 0x1a8c1b587a89b3f) (w 0x360e62d8d829b43 0x1e0462b8d310595 0x17ea698c6e50dd2 0x368e23c83f308b2)) (q (w 0x1862691c3c71a45 0x3696381839d0cf6 0xef26d3cd111391 0x114431a4da9888a) (w 0xf0c1f94dab88aa 0x36be457869a9b5b 0xe2c1c483f31389 0x361e3818d869b63))) (q (q (w 0x13ba2d6c5ad0bf5 0x90c0ef4db38ba6 0x36de37f8a649b6b 0x232636586cf1191) (w 0x22143638b6f0e91 0xfa26dcc5f717ea 0x18f631e8dbb88d6 0x16c23484ed07cd)) (q (w 0x36f606d816e89db 0x1cf46dfc5230e99 0x370e65b88769b83 0x26026e2c1270256) (w 0x12ec1cf8dc78ca2 0x1274533886b15de 0x166c20c85949b93 0x166e23b8c6e8b2b))))) (q (q (q (q (w 0x233a6e5c5a91261 0x22ac33f4dcd910e 0xac04c4dcf844e 0x30926e8c0c90196) (w 0x41c1664c258a16 0x375624186089ba7 0x6c40d782790169 0x375e1728972816b)) (q (w 0x1c3c4c5436386c6 0x376e17289709bb3 0x37762388053016d 0x4626efc71309a5) (w 0x37860a481470ff6 0x33ee280849d19f5 0x31846f1c2e912e1 0x379632e8989130e))) (q (q (w 0x51c07d806f10ed 0x345c11a4de78286 0xcd41c2826d1182 0x378c68bc717130e) (w 0x262417689731bca 0x42c0a44de58cba 0x379e6f38de980ee 0x16ec4c68beb14d5)) (q (w 0x4bc4be850114ca 0x3ec48888770ada 0x261c0738b1b020e 0x379c395811b0df6) (w 0x37ae29689711bd2 0x321e5358331190d 0x26344f3c7b313cd 0xec44be897b190e)))) (q (q (q (w 0x1bc43b80df0252 0xbb44b98deb0292 0xba44b88de91bce 0x14b44c38de51316) (w 0x3796498865d1312 0x25c255fc71b157d 0xbb41748973196a 0x379432e8989130e)) (q (w 0x49c0958876996b 0xba44b88de91bce 0x14b432e8989196a 0x3796341877e996b) (w 0x379e5688b1b0285 0x37926f5c57f099d 0x4403f4ded8e2e 0x31ac0a181470232))) (q (q (w 0x345e68b837e9bdf 0x261c19a8df198c2 0x2df44168dc69be7 0x2a44657885d05b6) (w 0x2cd439d897d1306 0x2624297870f15f2 0x25c4174870d01e6 0x153c2c389111be6)) (q (w 0x182a6f9ccb512f2 0x14bc5568df58d6e 0xe1413687ae9bef 0x25c438d833506fe) (w 0x37cc6fb898905d2 0x1adc55647af930e 0x22944b882e91312 0x2b4438c857f0c16)))))) (q (q (q (q (q (w 0x1ebe2f487af12f6 0x1ade30586b70efd 0x2ab627082db1059 0x12ec42e8a7516fa) (w 0x19444c0839f0e12 0x13fc1e486b70a9e 0x25f44c1897b093a 0x1cec45286e50e46)) (q (w 0x2ce42978af9166a 0xbb4172898912e2 0x32d44bc87af12e6 0x1ebe32389828d6f) (w 0x21943a488df1761 0x262259ccaef118e 0xbb44b94bb185da 0x1c844ac81489be7))) (q (q (w 0x37de4b8897b1636 0x144278859d160d 0x2a444be812f028e 0x235c46e8a9910c2) (w 0x21dc18d856d106e 0x3ec08587051222 0x25c40738b1b020e 0x2a464c687510f6e)) (q (w 0x1b145ef854f1539 0x2eec55184e512f6 0x32e44c188e90792 0x25644be85bb0c86) (w 0x49c06e81291262 0x13408d871510ee 0x1ba43a64bdf8e62 0x25c438a8cb71bf3)))) (q (q (q (w 0x3745ed4dfb8a5e 0xd3c6fd887717be 0x2a440a18149009a 0x1c545c4898d0f6e) (w 0x2624172852f12e2 0x262c65a897905da 0x2ec3bb4a918d6e 0x1b2436682b914ce)) (q (w 0x226446f86190c42 0x2174431886514ea 0x1c0c24e84ff0982 0x1b4c66740bb873e) (w 0x21942614bdb8d9a 0x1ddc30c86cf1136 0x1d225efc70317b6 0x4bc4be4ccf8a1a))) (q (q (w 0x244443b8aef10da 0x1d245cd810b118e 0x1c14174872b12e2 0x25e428686b71316) (w 0x51c06a80e7196a 0x33746588c169bf7 0x344c4b8893117d6 0x1b52658c98705d2)) (q (w 0x26226fec73f0d3a 0x1acc36a4dff85d2 0x38064c38a9112e6 0x25c470087391bfd) (w 0x35ec1b0837f182e 0x2a444b989870522 0x13bc31e87a686c3 0x4646f0800b0b92))))) (q (q (q (q (w 0x51c36e86e101aa 0x2e2439c8c7d0292 0x25c417489890a5e 0xe141b28c17191e) (w 0x261c1b08b490706 0x18f65488973196a 0x4b4488881312f9 0xbf44c3836f191e)) (q (w 0x1db468948138236 0x25f427f80bb195e 0x24c40828877025e 0x25e44098363045e) (w 0x263435b898b196a 0x25cc1c283830c7a 0x35408d80e71522 0x2ee4b88149028e))) (q (q (w 0x260c37c87151302 0x191c3a6865112f6 0x25f21b1c52f18fa 0x17a428e8ad113ce) (w 0x5246fd8b1a9027 0x2fac42489311026 0x261c3d982e912e2 0x2a444b986b71316)) (q (w 0xdba409c63d131a 0x271c084812b045e 0x24426f0c2fd021e 0x32bc05d856d0666) (w 0x25f43818de112f6 0x39c08d89831302 0x51c32386510e7a 0x262429783630292)))) (q (q (q (w 0x25e41c183851026 0x25cc35b898b196a 0x2f2a05dc63d1522 0x12840ed81fb03fa) (w 0x209442a8b7305c6 0x2b2c1b1c8611036 0xd7415389110852 0x25c400c8105001e)) (q (w 0x171c38a88771262 0x25f459a812f025a 0x16742a7853d195e 0x182c396860d073e) (w 0x1aec4c189810c12 0x25d44a886470ca2 0xa8c47a8751130a 0x25cc4c38d7b05ee))) (q (q (w 0x1c1408d80d501ce 0x26243d98dfa9027 0x262c65a89791026 0x18f44c68a910d6e) (w 0x204e0a381490176 0xaf46d281db1855 0x21a440d88970c6a 0x1dda40dc60d0e0e)) (q (w 0x206c46e8acb0cf6 0x182c1e4854f10ea 0x194435d89831302 0xd742dd89890c8e) (w 0x6dc1748731054e 0x2444498897d063e 0x424383812b025e 0x204c4bd8b1b138e)))))))) (q (q (q (q (q (q (q (w 0x5240a380e70236 0x25e44c2897512a2 0x18f44c68751196a 0xa8c47a86b71316) (w 0x261c05d8d7b05ee 0x32c205dca9112e6 0x26244be86bb8f66 0x13ec297851d15a2)) (q (w 0x17a431e898d0176 0x2a444b986b71316 0x14bc35d89888177 0x1adc4c58a9112e6) (w 0x18f665a897909fe 0x1f9448881071bc5 0x39c35b898b0f66 0x1dda35dc63d0286))) (q (q (w 0xff430b84771716 0x2b7c60f88df057a 0x217443188650fba 0x1c141cf84c110ce) (w 0x1cbc3a8830f1b8e 0xa9c66e849d09fe 0x204e4bc805f130e 0x1714412c2ff02d9)) (q (w 0x33140da81ad06fe 0x1d3403f86e90096 0x1c540838cdf01f6 0x1aec4c4881312e2) (w 0x261c0a18c6b01ce 0x25cc35b898b196a 0x1aee31e80bb1522 0x204e38a8df91b89)))) (q (q (q (w 0x21ac429860d1b8d 0xa9c3d783c909c2 0x1d44382881312e2 0x13fc39786b71316) (w 0x18f424e8cb512f2 0x2eb2409c6bb0236 0x33e453e8605061e 0x22544b888c70b3a)) (q (w 0x26243d982e90e92 0x262c3a887051026 0x25e427f872f0d6e 0x21dc08d863d196a) (w 0x2ec35d804d024e 0xf241cf83f88c7b 0x21bc4c18981183e 0x48c53386470ca2))) (q (q (w 0x24c42dd89e71312 0x25e439784ff0c7a 0x17c35b898b196a 0x1441f4463d8176) (w 0x1aee27984f50b8e 0x35ec56582f706c5 0x244463786ab01e6 0x182c2a785850892)) (q (w 0x25444c38429091e 0x1e2c382898512ea 0x260c30682a70ea2 0x3214007436386ba) (w 0xd8c49846ab87d2 0x23d40e9812d0d56 0x4a443b801900e2 0x261c35d811b009a))))) (q (q (q (q (w 0x25e44c0839f0a3a 0x14740968afa86c7 0x32d432383628d57 0x1cf405d86b71316) (w 0x1c544b887110dc2 0x25f45488973166a 0x191c1f443638c7a 0x1824279805b08c2)) (q (w 0x1b8439e851d09de 0x1cb44c146bb966a 0x1aec2ce864706c6 0xd8e31e897d196a) (w 0x2e9c2b68ce91221 0x261c1bf8383061e 0x204e28689e30692 0x31ac06c804b0729))) (q (q (w 0x4b435581b50286 0xd2428e835d1262 0x18ec0968d5481b3 0x260c1ae82d71262) (w 0x2ec3ca80d90e86 0x1f2a06cc59d0a3a 0x19fc49888ab0b6a 0x9141cd839f19ba)) (q (w 0x2e9c3b883fd061e 0x1814304854f08ee 0x1d444c28975130e 0x233c5fd88c714fa) (w 0x143439287b30e92 0x1e6422e859d0e0a 0x2df454c881301b2 0x1c942868749118a)))) (q (q (q (w 0x14741b189890f66 0x32d44bc863d12fa 0x2ec02f8a9112e6 0x1adc4c587510e0a) (w 0x4c007807e81b3 0x378a1b1c497091e 0xe0c1c28365182e 0x18f61b0863b930e)) (q (w 0x1c445c4467f9312 0x2a444b9867f0a5e 0x25ca355c0d9131a 0x263431eca910c7a) (w 0x29dc551479581b2 0x260c5a483c91262 0x1e544c4864706c2 0x13fc3558981073e))) (q (q (w 0x2ec02f8cb512f2 0x3644c68a9112e6 0x172435d867e86c3 0x3644c6836112fa) (w 0x3665488973196a 0x2e62027c04f0c7d 0x49c37a88770062 0x2a6465c89311b8a)) (q (w 0x1c840268749118a 0x2ec17489711bce 0x17a406c8ad112f6 0x1adc4c587b30df6) (w 0x141c31e898d0e4a 0x262465a897912fa 0x4a4018887686c3 0x25c46f38691009a)))))) (q (q (q (q (q (w 0x2ec4c4836105d2 0xd862f480d912f6 0x2c6c6fb86d71731 0xef231ec97b12e2) (w 0x13442be867f8ca2 0x10ec33f46ab8e26 0x1b9c35584cb0c16 0x67a265cc7d153e)) (q (w 0x23743ff881b029e 0x206a355c31f11c2 0x1af45658d7b05ee 0x1aac3bb86790cf6) (w 0xd7409181b710ea 0x167423785cf1262 0x194424389810c12 0x2444034831f11ea))) (q (q (w 0x160407389c70026 0x134c2a785710afa 0x1c1c15384cb099a 0x260c3a883c90c7a) (w 0x1ce439d897d131a 0x1c4c37386e90e46 0x2b441b08c7d16b6 0x25cc05d80d912f6)) (q (w 0x25e435b898b1522 0x25444c385e9196a 0x6ba05dc98512ea 0x5fc2fc814b0b3a) (w 0x25e447a81c108fe 0x51c037804b00d2 0x221c53d89310256 0x235c46f87f91532)))) (q (q (q (w 0x1d443da877511c2 0x366383831f0ace 0x137436982db0c71 0xd8653a8b7d09b6) (w 0x1a41fd847f11e9 0x11ec61544cb80be 0x17d40a781510482 0x9060dd817f030a)) (q (w 0x104c63b81d90fa5 0x117c2b28555029a 0x30841348241033e 0x1ffc67088ed0342) (w 0x21bc5f4835d0376 0x4ac26e893110e6 0xaf426581470236 0x1fd440c88431102))) (q (q (w 0x254428183c906c2 0x2ec4bf898512ea 0x76639882a70082 0x1e02120c70b1b8d) (w 0xc3c1c284cb8d72 0x19744bc824103b2 0x30cc372873b1306 0x262c5ad874d12fa)) (q (w 0x26245c4898d01b2 0x25fc17282e912e6 0x24444e380e70176 0x1c4c6ff40d98212) (w 0x2a7c3a640d981b2 0x110c33f41d98e26 0x12ac6ef84d1081a 0x262438981d910ee))))) (q (q (q (q (w 0x5240a1804d05d2 0x295c3d740d981b2 0x17dc56b84de83b3 0x103632e89788483) (w 0x36e231ec3c915ed 0x19fe3808567063e 0x23941be86af1601 0x239a355cc270d46)) (q (w 0x298c3a886af979e 0x1d2235dc567063e 0x1b3c5fa46d79b9a 0x2bbc3868a17063e) (w 0x1dde2af85f71106 0x5223cacdcb12f9 0x3e443b47f580e2 0x206e03488769027))) (q (q (w 0x21d63e18dd90e99 0x1ce45c483671729 0x227a455c59d1866 0x1ce45c483670dba) (w 0x137c16c879a913f 0x271e39b8a751532 0x21743ba82bb097d 0x1ed43a889c711ae)) (q (w 0x13f424e870d0abe 0xdfc5bc87808577 0x1032548cbfd0676 0x2a4448888c30792) (w 0x2be4372873b1306 0x263415d898b0e1e 0x25cc4c388ab113e 0x25fc174898905ca)))) (q (q (q (w 0x25f406c897b0176 0x2e9437284ca913f 0x132e3878af90676 0x262c2af8dc90819) (w 0x2bbc3ef89110996 0x48c2d484df10d6 0x13f439b889f1262 0x2ec4bf897d093a)) (q (w 0x25cc06c897b0e1a 0x132e174898905ca 0x328c19b885f191d 0x204a42fc6dd130e) (w 0x31ac0a184f500a2 0x17ca409c12d028e 0x2ecc44fc8f508fe 0xe1432e82a312f2))) (q (q (w 0x29f44438775061e 0x16bc53d88e711da 0x1ed43a888131262 0x262c2af885f131a) (w 0x1d34370897b15f2 0x7ec17148138e7a 0x368c0cd819d165e 0x20ac39a82a70eee)) (q (w 0x2bbc4418863183e 0x1fe40bf8151029e 0x6ec2af84bd10ce 0x13ba0cdc31f01e6) (w 0x6762ce85ef1b5a 0x11fc23c8be1010d 0x5440cd819d0bea 0x5fc6d281dd03b6))))))) (q (q (q (q (q (w 0x226444182bd173e 0x2bbc3ee87f9183e 0x183425e886710c6 0x25e45d98983073e) (w 0x25d44a8865d0c8e 0x1cf4153870d130a 0xc7c4bd80f30abe 0x1c444c086e10376)) (q (w 0x6b405f83828337 0x50c08c80d71bde 0x1aec1a4814718d6 0x101c2ce87310f6a) (w 0x51c27a84f3131a 0x66c498812d152a 0x1d3437088131222 0x262c4bd870d0566))) (q (q (w 0xe5205fc73d15f2 0x2fc265419b80de 0xb9417489731312 0x2fe05d897f01b2) (w 0x1bcc534871f03e5 0xb2443b82af01b6 0xccc0a1804d19f2 0x2ec206cc1071736)) (q (w 0x25c406c89730e2a 0x13cc4be419d817e 0x2622265c59d0b52 0x256437482ed0e9a) (w 0x3644b98107028a 0x1c460ce80bf12e2 0xd0416686e915f1 0x1dde4b881071316)))) (q (q (q (w 0xe7c23f8d8716a1 0x204e2af865d12f2 0x256403882af10ed 0x217e0838149009a) (w 0x3644b981c51025 0x22ac32e8bb29157 0x1dde4b8897b0eee 0x1ef443a87391319)) (q (w 0x3644b9877710eb 0x217c47a8bb112e2 0x25fc4c0819d0e22 0x25c406c89730176) (w 0x13f4120419d817e 0x1ce44be8c33093a 0x19444c447118e7a 0x25c406c897305da))) (q (q (w 0xfa20cec19d017e 0x21da3bbc4f308d2 0x524093812b00e2 0x4ac0a3485f8286) (w 0x3702534c0691157 0x2fc4b88a9f8e2a 0x12ec1cf840c9597 0x16a42fb888315de)) (q (w 0x2b2c4be849d09fa 0x260438481c30ac2 0x25fc0ce89110ca2 0x21da565c97b0176) (w 0x29a442f810b01f6 0x23d4565893115a3 0x371a565c0bf12e2 0x1cf457c4afb8e12))))) (q (q (w 0x2bee57d897a96a3 0x2ecc4c088131315 0x25ec32e865115f2 0x2dce0e1873d1027) (w 0x17dc23f85a71591 0x12fc57788830bfa 0x2dcc4be849d09fa 0x70c4bd856101ce)) (q (w 0x46c0a24b738e2a 0x1ba4391871112b2 0x1c544bd88130ca2 0x2dcc0e1897b0ac2) (w 0x67448880bb12fe 0x2bec56580bf12e2 0x7119762 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14499438098204019703812),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(17,1843241),(20,124521868339641412000743429),(36,130868802688602808906743815),(39,74357719596934552016199815),(53,7674750854955969683591),(65,126035128835749417312296977),(73,8117414164280441471109),(88,8191286718315256602778),(90,67102983763327300746215558),(93,15100870696),(95,118758530523176),(108,7969862734087686692904),(142,115457138711705835902189630),(152,968373436358566035),(156,99135164195684672134782993),(175,9224371956933029240979),(201,8117414171977157157004),(205,950370032092782724),(206,972894079020146728),(233,123709555400911),(236,6937200629366898919917783926513704),(239,10773132750418941878276),(261,139654620700759),(263,14093884498192089227295),(264,115457138711704184554004511),(266,1148553159809417388),(267,314474553190408551085539557407),(275,14352044302795457003554),(279,1135011022027219100),(285,940873120095325168572599509037),(288,21270041497080665636292930020198055958),(295,76473561155696537263022254),(302,13208400238163695902767),(303,86441664311034065799340054),(304,107598678045244541840760900),(320,940873120095352198416231268381),(321,7674638255618496987271),(344,12081062043),(349,38388006895683750425436213),(356,103366241058964),(360,8302021240249378193558),(381,126035017979635242799349786),(384,9261364528668149719208),(392,114852675792886372512571451),(395,810733703222796349),(401,117268165960611931365933084),(405,1053946228801650845),(407,1139539361270186141),(414,9261116804849248575636),(415,140204712566957),(417,107598678045244540162842665),(427,945824880326280696910781571103),(432,124825944770734302314553414),(433,579423948506633073266473107593),(438,77078356160941473930887326),(441,38388006895679902000398401),(448,9408947485158948700319),(451,80273342496835),(456,108311694327940),(457,7859209291241918349444),(458,116008275722372),(459,15436906723),(468,11953940561512800755716),(469,11953940565911115702276),(472,65289853518031810517598355),(477,954875284611965060),(478,1026932878649892996),(479,1026937276696404133),(480,124806717800596),(489,12027664488512367419398),(490,12027736546106405347334),(491,12027736550504854511622),(498,1035945575865450695),(499,963883583378350214),(500,1035941177416278150),(506,21269615554097774468573452392196087816),(507,255042247670922662602304962582),(518,136900472537128),(520,5801001907481576239178095651897365),(521,15053020595190753755202),(523,112709740839044),(526,113809252466820),(529,120406322233476),(531,1837524729771876418),(538,9335043399330074443843),(540,9002826357370692731013),(550,160630060596891669320068071977207424327702),(569,131401304367238),(574,1144052852475240513),(582,1139534415280054473),(601,981902380739747986),(603,13208400238163494748201),(606,12544200349672429617172),(610,21270000932260853722454807573319385108),(613,4990007616070086519939855114633247),(615,990910679573102740),(619,9335115471769868869780),(622,12617996333166656798742),(625,108313439240333),(630,122608969900183),(632,999917878962077846),(635,1013428127551529110),(669,126941712488478997090025498),(714,1135030266232471708),(717,129755325522001),(720,122408425186410819356295234),(721,871548476862213607912533917727),(726,871548476862200092715202641951),(775,1819510331262394434),(776,1148555360443621598),(777,1135037413527748780),(797,9408708769088252354600),(798,174244180065786698759267905817051402936352),(822,1603345246199783492),(831,2596457950850820294413552175022109),(832,1639378441399271468),(834,136352327729193),(840,118211795779765),(844,1648378493358686254),(845,1648386740299874350),(853,77078356160953571377422526),(855,115759370157600644539318332),(859,139103321784360),(861,21270224108098995141709980496512327709),(872,1013430327178879133),(874,9408947493957793226929),(875,13023977843319620141144),(876,128150638416193211930918962),(879,13208400242012121243686),(889,1098984424098644125),(904,7969948295331096043560),(938,114852675792886372512530491),(945,9408893446913168605343),(946,1144052860663316666),(951,309521885785527021147976441885),(955,4990042280206309504225034221305990),(962,139104060407996),(964,135802303979668),(970,7895963155153015267368),(974,14093889002892771967038),(975,1612349146651205673),(982,140203706269886),(983,136900472782888),(995,14351864145614343290884),(996,56497301374353818056886856690868830228),(997,14352044320389790793794),(998,12581201935207095877700),(999,14647012050793696116740),(1000,14942159955973048942596),(1001,15089733908562725355524),(1002,7748447747163028619411),(1003,14499618272979467206722),(1004,8458081755156015546098190222131260),(1005,76473634987712128990462130),(1006,3547445),(1007,102762273731957281459183645),(1008,14942340130748496445506),(1010,38690238458669950350630932),(1011,3350797),(1012,3350799),(1013,1098977826827509908),(1015,3252501),(1016,3350805),(1017,3350811),(1018,118757189099653),(1019,2352977417163207257746481992597512),(1020,3547421),(1021,117658348609669),(1022,16644571177),(1023,3547423),(1026,3219749),(1028,3350821),(1029,8486367012868504215616),(1030,3547457),(1031,126035018123768025208995866),(1032,881489779466072385642467991620),(1034,15089914065743839068194),(1037,6198763614035793444904),(1040,1026930671908069381),(1041,2596462903819534190048024063115295),(1042,981888633085845650),(1045,3547447),(1046,13208332683068834390054),(1047,129661795582611912733114394),(1048,1026932878649893005),(1049,129202415255684),(1051,114852638899398225093468220),(1052,3252549),(1054,3252551),(1056,1787985133870800962),(1059,792725353370058887),(1060,1053948427489345695),(1061,103367511432038389325045782),(1062,80273342496803),(1063,1139547610023633092),(1064,9408965512751597732015),(1065,126035018231867610875183154),(1066,127243944051482240049889330),(1067,129359564235807841105625138),(1068,262470492148165809933201719312),(1071,7969750132001032249384),(1072,3449173),(1074,3514709),(1076,3449191),(1078,102763306898245296610058260),(1080,255042247670922660953037520918),(1082,75263602021126171060084776),(1083,756685010740740136),(1084,1026900988382969956),(1085,900800198816596040),(1087,954843394345042004),(1091,3514721),(1092,864771401797632064),(1094,1134987379439861884),(1095,1143994578694602878),(1096,963850593599782998),(1098,4722911470107442716694),(1099,3449189),(1100,3481957),(1103,58489439615915132407907660343156482088),(1105,5172623587369781914494649096257638),(1106,9335151503315465314472),(1109,118757927223431),(1114,1837529677708247086),(1115,77078097852481246065950879),(1116,1134993975838171159),(1117,1008886589873487968),(1118,810728206269186100),(1119,657604719426961424),(1120,139100369068205),(1121,38386973832974677473402909),(1124,316950433453554841513812975676),(1125,9335043413626075128008),(1126,3088741),(1129,314473646569853334957396074527),(1130,9408979023553231331517),(1132,7221379674952900427668552736743492),(1133,68009198575744950455140498),(1137,3137889),(1138,1139539361538744494),(1150,38884340957047103400135936313234882695),(1151,7379566923722537549840),(1152,7822288781492372094992),(1164,107598678076771386821877801),(1180,711649014467035166),(1196,73752887527039391577047177),(1211,1117012568181407864),(1225,9408893443614701092999),(1238,9003042531802073956499),(1251,1022577162761974260759985315922),(1253,954873080286224471),(1255,125358553636981),(1257,8486403092793753395252),(1259,540425225560827177691266369660657860788228),(1261,77078097852481245260644511),(1263,12618117933655130808342),(1265,4686036011202409857086),(1267,4686036011201940070431),(1269,138553766912117),(1291,102763306749625409194074141),(1322,954873080286290009),(1323,103366958043230825345597513),(1324,8265105220903373578304),(1325,103366958043227526810714191),(1326,1008923978503233625),(1327,1013431976714764495),(1328,846776247090651269),(1329,115457138711705835902058558),(1330,2393611563733162676467502080507924),(1331,103367511432038939215175702),(1332,118757927297159),(1333,1148546560793501868),(1334,14093889002891698135102),(1335,73752444949314401467441285),(1336,3416421),(1337,9408812373322977894598),(1338,3383639),(1339,12654862791468833603592),(1340,255044061096568090692025499656),(1341,1720444885033295903),(1342,3416445),(1343,106692426510490925729022012),(1344,21270183535851542844599138460688384032),(1345,113260906021007),(1346,1148541614803321039),(1347,140203706269907),(1348,3137895),(1349,959382732328190084),(1350,136903425425480),(1351,1148557009039884501),(1352,76473782561669114968137885),(1353,9408839395470833500310),(1354,1148536666665402527),(1355,9002984002601855647877),(1356,3383679),(1357,3137917),(1358,2596462903820604222816333502840863),(1359,16711868597),(1360,103367511405016791359471647),(1361,12617964806319058239519),(1362,12618144956902162473030),(1363,7969952822025367494789),(1364,1067452076055625780),(1365,134702322122872),(1366,59489889687644417021573844975724601414),(1367,1053948428495978655),(1368,13208400242012121243718),(1369,136903760969800),(1370,119305065365576),(1371,119305065463880),(1372,977380080823631924),(1373,14130782487742193238104),(1374,1148557009576755388),(1375,139101174407316),(1376,2810197),(1377,6896583820305423996690734640431124),(1378,75264635345086908319383676),(1379,139654687866952),(1380,1121530462130389064),(1382,13540387581146570522690),(1383,1013431976714764489),(1384,7969808683744728588328),(1385,1148557007965880501),(1386,1148557007965921461),(1387,2892119),(1388,115759370031484459931009056),(1389,103669669072943054303297556),(1390,36573474423088291454156820),(1391,124826092412252981700476978),(1392,9298185943824139460677),(1393,119303454752840),(1394,534844504167757660019835174942),(1395,119303454769224),(1396,37886892394694150042681555941603852296),(1397,2941271),(1398,13134604253568883523620),(1399,3416405),(1400,106691983639995675218427924),(1401,124522938512046053061689376),(1402,977386677893398592),(1403,21270041497080665636292930020198367264),(1404,139104933036248),(1406,115457138711701987074490451),(1407,977386678698704960),(1408,1148557009576886460),(1409,990910679573217461),(1410,6863004042621361627236),(1411,14093889002893577273409),(1412,9408830389920510238877),(1413,81919253839900),(1414,8633945523490613739689),(1415,977380083239551028),(1416,7822288786995836600404),(1417,12953551017),(1418,123709823844553),(1419,977366887489404956),(1420,9335178535359059820653),(1421,756686656652083240),(1422,900801844728102964),(1423,9372081014208897974367),(1424,1116974629257904180),(1425,139103590645948),(1426,1139544861982556339),(1427,139104663568468),(1428,1139540462862344373),(1429,139104663273524),(1430,1143996227424780340),(1431,2150158270771006118241827568320546),(1432,140203773083820),(1433,1148557009240989885),(1434,136905574064343),(1435,9002983995448989761608),(1436,844313797031088033374942199868),(1437,1103491867922202676),(1438,1098995419684708499),(1439,1148546560793378988),(1440,106115624304809),(1441,968384434159108228),(1442,846776247359185044),(1443,9335178535359059861685),(1444,140200685994143),(1445,972894628037705864),(1446,846786653983331405525146026057),(1447,9003002018649968648340),(1448,139104932790487),(1449,631425893227580086235621040293),(1450,16644472873),(1451,1139548159443640477),(1452,7896021713497137275014),(1453,16711868629),(1454,2596462903819903255551481781420063),(1455,1053947328648847525),(1456,1116972980930379896),(1457,139102986543292),(1458,139101979771037),(1459,119305065381960),(1460,125355601207437),(1461,2924885),(1462,2353009607533459006359851300585492),(1463,3449209),(1464,7969952819276588228755),(1466,113945538557683450266664980),(1467,1067481767030956206),(1469,8302007728899599098006),(1470,3383655),(1471,2941285),(1472,115457138711701986202050622),(1473,9335052421375286984858),(1474,9335065933273479381197),(1475,14905446625006743552034),(1476,140204444647640),(1478,1148541614534819999),(1479,1139548159779184797),(1480,12581255985550590902360),(1481,12953567401),(1483,63477573699765219608126880083576602646),(1484,972894631594852533),(1485,118759403790472),(1486,118207634505758),(1488,13134536697924198768681),(1489,103367622126017478889357334),(1490,139101174366365),(1491,4686036011202275639356),(1492,940873120095352198417036574749),(1493,74357940935342691024781490),(1495,7822320306140880773172),(1496,136350716665896),(1498,118757323243541),(1499,118757793005701),(1500,274854729019115366590001463342),(1501,3449175),(1502,115759001083088888255914006),(1503,3449161),(1504,2892105),(1505,2596388617443576016460129555972104),(1506,2596388618048038926267444143325192),(1507,1148557009711120606),(1508,2150145892881844370974053398265860),(1510,1139539361270243502),(1512,21270183535851542438748247541600976928),(1513,314471832406338143370275766292),(1514,103367843486943064869191750),(1515,12581075819022487420936),(1516,12581075819022487437380),(1517,2535588435190223010516664742019092),(1518,106692426519498125117997118),(1519,7707625167042179892444456842395668),(1520,9924825742699498405954),(1521,1032477055597727607579004805188),(1522,115759370031484460199510096),(1523,38388006895682650980876319),(1524,3514711),(1525,12953493677),(1526,115461676898979994475085918),(1527,114852675801898521180471356),(1528,8412616123095850721344),(1529,12617996333166656921670),(1530,21270183535851542438757256940415844384),(1531,2596462895357238023783994054197280),(1532,140204578291884),(1533,3514697),(1534,1053948427489239197),(1535,8633945516893006979229),(1536,841834289289484093616735010889),(1537,3121493),(1538,125356406153333),(1539,15643410979491829563423),(1540,8412616116498780954676),(1541,940873120095352198416701169733),(1542,272377941729657552404193001494),(1543,2596388617443576016460129421754376),(1544,14610298719827390726178),(1545,21270183535851542106675325717560139796),(1546,14610298737421724516418),(1547,1053948428361834670),(1548,21270000932259644685932203904264806420),(1549,2924873),(1550,316949224343209240451831373846),(1551,3481929),(1552,945894393560854486646461612094),(1553,841834289141892124979080306756),(1554,871548477747684348346891501597),(1555,1148557009711120574),(1556,309521886043794948980335935524),(1557,2576140873485644109582156943425570),(1558,8117414156583860076691),(1559,2596388618048038957796489825615894),(1560,999903581552361495),(1561,9371909852130196578344),(1562,63475173286816934754680979),(1563,9003002017000365129797),(1564,860283745827127432),(1565,936835043887792261),(1566,9933226007),(1567,114360551874702),(1568,76473561074627897155887252),(1569,8117553784115361456276),(1570,9076897086833086128283),(1571,871548476862227120910640980041),(1572,118760746066068),(1573,174245343403981572204612874850092739797052),(1574,9002984003701568995476),(1575,19275895277160943792953526191078539286),(1576,9408979016955826020533),(1577,6896645719727638112269359454502980),(1578,1026918033095172228),(1579,1098981675319574661),(1580,123709958062287),(1581,9003038032051945513128),(1582,1053948428428943505),(1583,841837009925958029095454613524),(1584,9335106468967116873896),(1585,9335174023512826806453),(1586,68916889132202542184505492),(1587,1148546560793477265),(1588,1032498818955705305665744052292),(1589,14496743557),(1590,1148546560793370796),(1592,118760745967749),(1593,7674638264415529607304),(1594,1148557009710989502),(1595,17613853160286055090968586459025743899),(1596,76473561128674939498832040),(1597,1053948428160475281),(1598,136905708282069),(1599,136904298913973),(1600,3121509),(1601,106115489988671),(1603,9408893426020367376532),(1604,9372062948129113825311),(1605,954849990944653375),(1606,869298644079460476),(1607,1053948428361777309),(1608,12655042961845429108824),(1609,9408947491757964665004),(1610,75564874335441879479607453),(1611,102762421305909871135719444),(1612,6896583826352857004366684597256212),(1613,1148555360442638431),(1614,108505446138378965351972886),(1615,2596462901704283057712883156107296),(1616,102762974748767778006278212),(1617,140203437596860),(1618,2941269),(1619,871548477969045275582340005917),(1620,13208400238162488115238),(1621,1026929028479910053),(1622,103366241058973),(1623,287233222348656069942127542292),(1625,1121490876490883204),(1627,1098997068482363525),(1628,14093889002893778542623),(1629,1148557008100319422),(1630,77078171589914098054824056),(1631,115457138711701987074514975),(1632,9408812373322977894601),(1633,631425893744318621474683846776),(1635,73752592536779443454517381),(1636,16712032328),(1637,981897982156210240),(1638,103065538357668497993728060),(1639,113643749955258445950787657),(1640,8302039248048467902494),(1641,139650057355305),(1642,106115624198311),(1643,136901277843508),(1644,125356405981225),(1645,7674638254518985359493),(1646,128655814000799),(1647,1053948427824783505),(1648,3481959),(1649,871548477895258300936769241117),(1650,9335151500565008523412),(1651,1144034165945630846),(1653,7261949424761281316156492445171734),(1654,1148524020469465247),(1655,1603406819454976035),(1656,38388007003766293057208349),(1657,138555109113897),(1658,75564874335441879278280861),(1659,115758115495227372037423126),(1660,103366240837765),(1661,316949224417054762442313867284),(1662,16644923433),(1663,14020102025498824892508),(1664,1139548161054646460),(1665,7969961827575153287318),(1666,136353669611561),(1667,114852675792886372512522269),(1668,9408911461310067622054),(1669,136354944974948),(1670,115457138711704186634248239),(1671,70729281750959153676181669),(1672,12544308438262711230531),(1673,38690312263661193588809759),(1674,37480722203628425615786028),(1675,76473007568709148598403112),(1676,37480722203630075017445425),(1677,1040453574143418569),(1678,9076798001594171465878),(1679,1032479775975969645674000719949),(1680,13208400238163695689735),(1681,108203214751035350655295561),(1682,869298644079050780),(1683,13134604257418516668484),(1684,14093889002893308944478),(1685,1139548161054572653),(1686,99135496273110094796341256),(1687,108312969494662),(1688,76473671881201373840580776),(1689,8634103167071704154212),(1690,13208413752811003355174),(1691,3088713),(1692,73752592532275842887622813),(1693,1032477055339432655951200133197),(1694,1135012667871666273),(1695,1783486482179801134),(1696,41875631329832079799190747713813840020),(1697,1148557009576493229),(1698,626471412987502058207205228712),(1699,70730204196258027646017668),(1700,1148557007965823133),(1701,981902380337037398),(1702,2596388618048038926267444009107464),(1703,1819515279198765102),(1704,122106193731488467881656354),(1705,556749474090244277097970156648469169831942),(1707,604183655912936430039030988932),(1708,604183655912936430039031259283),(1709,1139544861982556347),(1710,631425893670486614131978182815),(1711,9372080983420290474079),(1712,1139548161054310573),(1713,76473782561669114498556078),(1714,21270224108098389977810386484313161760),(1715,2576175539736011340464119670374431),(1716,70730204155725630730969234),(1717,70730573144651400432124101),(1718,40546200519853740955700543665076764820),(1719,2941239),(1720,9408947485157740609695),(1721,13134608761018009550884),(1722,14093889002893577404478),(1723,9187577547977144311956),(1724,1004420922859872286),(1725,128655813984433),(1726,135255702618238),(1727,9408979016953410085045),(1728,1130537659036631188),(1729,604185469744297626763353563304),(1730,77077655117112678624501941),(1731,8458212977707206243046224053313604),(1732,15385107034410947723332),(1733,12953550993),(1734,7969961830873889677445),(1735,74356907868128919269482655),(1736,73752444949314404689027219),(1737,21270000932261458332952081026183856148),(1738,118211661054084),(1739,21270224100671354684636769964616515616),(1740,115457138711705835902189662),(1741,1148555360443285679),(1742,140204712829133),(1743,936844940431990924),(1744,1148555360443162783),(1746,13134644785966536564809),(1747,12544740797021346791491),(1748,1067478469435760772),(1749,13208400238163494838351),(1751,1765480330611507246),(1752,1477290634846535747),(1753,77078097784923955066978502),(1754,10773389459995748507652),(1755,2454463744304274829260443430862868),(1756,21270183533375662360186496390617595936),(1757,1076486768202145926),(1758,981886983952621719),(1759,136905708437719),(1760,16712106199),(1761,604180027844047851911512113192),(1763,136900472766504),(1766,3088737),(1767,269902968788123807803653849122),(1768,62871669684270893469147278),(1769,1098981675319574685),(1770,1013431976446255305),(1771,105564390989864),(1773,98967321321512),(1774,1004398385019674767),(1775,9187451443338951557268),(1777,98967321780264),(1778,1139548161054646492),(1780,118760746164357),(1781,9335065929974743072916),(1782,139105000005852),(1784,76473192036149885693919272),(1785,105564391546920),(1786,130307229188312),(1790,1148546563343655089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c443e288751311 0x34c2388c0bb12fe 0x1ed44c583350ca2 0x1c543a68b89131a) (w 0x2c043418d829027 0x262c38d83351afe 0x1ee43df8875931a 0x261c40989891597)) (q (w 0x2fac535837e9027 0x1b5e36b8c2495f7 0x18ea5b9c98715f5 0x261c5b98c170522) (w 0x2b4447a4b7992e2 0x2b460dd81c11262 0x277a5c5c12f028d 0x2de44b949df8246))) (q (q (w 0x1d225bcc0bf0e22 0x3ec0a14b958e56 0x2e7c6358876973f 0x49c0948794975b) (w 0xcd45f7898a8f2b 0x142c36b4bb3861e 0x2b443928bcb8dfe 0x1440a34bcf9026)) (q (w 0x16746198bef89e2 0x2eb64c68bad179e 0x25f4619849d0481 0x24c42d786d6979f) (w 0x2eb408d8bcf025a 0x1bfc5bc898d0e4a 0x204c4bd85610a16 0x2444568871112e6)))) (q (q (q (w 0x25fc05f8971033a 0x127431e46d78176 0x25f4619898312f2 0x3704323865d0e46) (w 0x2b4440985610e9a 0x25f231ec7151712 0x25ec31e84fd1b82 0x1b5c4c489730e2a)) (q (w 0x25fc0ce89110e22 0x67605f89710176 0x18f601e862903e5 0x1ba45cc82cf0fd6) (w 0x1c8408786d78dce 0x1c4605f8971033a 0x1d344c483351be5 0x25c40ce87210e22))) (q (q (w 0x18ac6554723817e 0x1bd43c08b9904aa 0x1c8c16682c90dde 0x25c40ce8721021e) (w 0x18f45cc4255817e 0x7ac0ce80bf12e2 0x52231ec0bf12e2 0x902391c143009a)) (q (w 0x18d2409cbf50d9e 0x2b461e48a571936 0x1e9c277812f1b75 0x2a54498859d0996) (w 0x25cc06c89108997 0x36e45bcc1bf0376 0x2a5449884cb175b 0x1b34568897d094e))))) (q (q (q (q (w 0x29d45be87750e9e 0x1d2446388c514fa 0x1efc4c187271192 0x262428783eb0df6) (w 0x36e2265c7210e9a 0x37ca5e7c6fb0f7e 0x26244c3859d1b0a 0x67439087110e9a)) (q (w 0x3422637c0bf12e2 0x1a9c0a1826b09da 0x305c6c283671692 0x43c4c382ed12e6) (w 0x1c84388874d1312 0x9ae05f8971033a 0x31bc1358bad1261 0x262c37d87bf0996))) (q (q (w 0x262428783eb04aa 0x67439087110e9a 0x2ec4bf80bf12e2 0x2de45fa426b861e) (w 0x50a265c7510b5e 0x17cc6198b79825a 0x24c442f88f508fe 0x1dd446f88870996)) (q (w 0xc3c135898d0ea2 0x262c37d87bf021e 0x1d344c4850f04aa 0x25c40ce87210e22) (w 0x9ae05d897f017e 0xf4221863d0779 0xb3416486f51732 0x25c40ce8721021e)))) (q (q (q (w 0xb3437a8b03017e 0x25c40ce8721021e 0x3646f944cb817e 0x2ec4bf85671222) (w 0x1d344c482551316 0x25c40ce87210e22 0x9ac26540d9817e 0x52206cc0d907d6)) (q (w 0xec443b825580de 0x25c40ce810f154e 0x9ae06c8979017e 0x1bd425582551b85) (w 0x1c8406c897904d6 0x2fc4b8819d021e 0x305c1488b48817f 0x24c41768973130e))) (q (q (w 0x25fc619897d0b52 0x14c44c485210176 0x25cc1b3837f017e 0x30cc2d4893105da) (w 0x14844be80bb12fe 0x36605f85311312 0x67605f85311761 0x6744b98acb1129)) (q (w 0x261c09f811b01b2 0x14a44bd80bb12fe 0x14844be85311312 0x25ca06cc077017e) (w 0x1f143dc87bf10ea 0xd04672419d930e 0x262c488871b04ab 0x25ec2a7855f0ac2)))))) (q (q (q (q (q (w 0x2ec4bf80bf0a52 0x132e2d4889484d7 0x4fc08d812b1262 0x337c47a463d80de) (w 0x9040dd81c11262 0x674394849d130e 0x1f1c41d83a88e23 0x12fc3bc80f10862)) (q (w 0x220c5778a7d0fb2 0x1ec47a81c10bee 0x1c4408d8125027e 0x1bfc1f5897512a2) (w 0x262c187819d093a 0x11cc3d643a9866a 0x24c409f81b500f6 0x30cc2d4879514d6))) (q (q (w 0x1fac48883a90b3a 0x185438f82cd0de6 0x21dc15780cf130e 0x14844be819d0c7a) (w 0x14a44bd85311312 0x1ec21d4c97f09f6 0x6d436d86dd08e6 0x4fc1b3807b12b2)) (q (w 0x30cc2d487951262 0x10c6157897d0b3a 0x4fc388c11b1129 0x21dc1d48431081e) (w 0x674135863d01b2 0x25ec298898912fa 0x25fc05f85210a52 0x1fac0f940d98176)))) (q (q (q (w 0x37ca1d4c2cf04d7 0x2fc298898901b2 0x24442b08cfa81b3 0x67406c80e7020e) (w 0x25ec37f80bb12fe 0x14844be87290a52 0x36605f85311312 0x378a0cec08d0199)) (q (w 0x2fc298898901b2 0x1d24360879a81b3 0x1d246e685f28863 0x2d2231ec7290b52) (w 0x16a464989310536 0x25f44c3859d1866 0x20ee39082cc8f2b 0x2e9a42fcca914ad))) (q (q (w 0xa6c31d4875861e 0x148c3a089891926 0x25c231dc0bf130e 0xba466e8291182e) (w 0x1ce449889891692 0x18ec4be87950b52 0x167405d897f130e 0x24c44c38cdc8c77)) (q (w 0x157c5d347958b5e 0x1e5418783351316 0x25ec4c482e912e2 0x263461985170a46) (w 0x13ec05d897f0c76 0x264064463b817e 0x5b420a8463001a 0x6d40d685470bc2))))) (q (q (q (q (w 0x17861478aaf0152 0x2eca3cacd7b0705 0x127438289c711ae 0x148c295897d12f6) (w 0x159c31d80bf09f6 0x25fc3da83331222 0xcd44c587510176 0x2b2c5d389889597)) (q (w 0x159c18780bf09f6 0xccc48883351316 0x1e52565c0bb12fe 0x2b2c4c68a6b130e) (w 0x1e564c38331064a 0x3cc565c12314c9 0xcdc5a489111262 0xa6e38687370536))) (q (q (w 0x244452b8ac10fbd 0x35ec6fe83271306 0x157c14d8a6b0706 0x262a14dc49d130e) (w 0x261c39c829b11aa 0x11fc0e085f48537 0x220c49885e111ea 0x2994577811b0246)) (q (w 0x24442b080f30fbe 0xce447283290676 0xa6c4c682bb1316 0x25ec39b849d0e1a) (w 0x2624291852b12fa 0x261c3ca897105d2 0x2fc27d80bb12fe 0xa6e31d80d912f2)))) (q (q (q (w 0x25f2193c1231095 0x1cac39b89890a46 0x1e561b3837e8bc3 0x2dca46ac6831301) (w 0x33744984b738536 0x217453a884b0246 0x261c384839f0976 0x337c44f4bad893a)) (q (w 0x344c4e389311102 0x25fc4c387b50ea2 0x3644bc84fb0176 0x12745b9898d0c76) (w 0x148c4be852b12f6 0x362c47a489f817e 0x345c4c549c788fe 0x25ec5d68981113e))) (q (q (w 0x13ec291852b12fa 0xa6c05f85e10c76 0x262a44fc0d912f2 0xdfc1a48a631be2) (w 0x1ee42f988811532 0x261c4e3889f1312 0x25e427d80bb12fe 0x2fc2f0863b01b2)) (q (w 0x227e5b9898d0536 0x135401e862b1b51 0xb3437786f50f0e 0xacc4bd8b1b0592) (w 0x1bcc488462b8e36 0x1e0c31586ef0ac2 0xdfa315c54f0e36 0x1c8416482cd1a1e))))))) (q (q (q (q (q (q (w 0x262c2af897b1636 0x261c159889f0c56 0xa6c06c80bb12fe 0xaec651898c8c57) (w 0x18ec05d897f130e 0x25ec291897d0536 0x25c417489890a56 0x35ea44fc0bf0c56)) (q (w 0xe7c46a49c7930e 0x137c4358aef0976 0xc1c49887810246 0x93c2a789c706be) (w 0x1c3c1bf838504da 0x1274386889f1316 0x148c295897d12f6 0x18ac4b882e91312))) (q (q (w 0x261c31d85e10536 0x3644bc80bf09f6 0x23a45dd81d88537 0x26343de872f0f36) (w 0x178624e874f0eb6 0x12ec42e8a7503b1 0x1a0c4c08709073e 0x1c3c3c087830a9e)) (q (w 0xd3c4c641d9893a 0x25ec0ec875b0bc2 0x25fc291852b12fa 0x25e405f84fb0176) (w 0x2ec414d897301b2 0x1e9a0ecc29b12e6 0x1ce458085e18d5a 0x148c3878c330eb6)))) (q (q (q (w 0x25fc0ec8bb10b3a 0xa6c4b980bf0176 0xa6c5d8897283b3 0x4fc03888f48c57) (w 0x206c09f463b838a 0x244447a81070c76 0x17ea31dc1c3038a 0x3002356c1bf0b52)) (q (w 0xdac3d5481b8e12 0x1d6c39c8931113f 0x13642ce8c330b52 0x23545e68dda91ab) (w 0x25cc05d897f130e 0x375a46ac1d90536 0x2b0440d49c78536 0x19444c1898114ae))) (q (q (w 0xd0448885610c8e 0x14cc46a89c712e2 0x13ec05d897f096a 0x76406c8979017e) (w 0x14ac5d841d989b2 0x2fc0ec88d592f6 0x23520ecc29b12e6 0x25cc05f81d9093a)) (q (w 0x148c5d841d98536 0x25cc05f81d912fa 0x29d426f41d98536 0x26341e4837291ab) (w 0x271e39d87391306 0x1d4c23c87f10825 0xe6c1d085f301ee 0x220406784bf0eea))))) (q (q (q (q (w 0x18ec5778a7d0fb2 0x21ac53a83750386 0x26144ba8a5715ee 0xa6c4b987c309f6) (w 0x25ec2af849d0e0a 0x262c05d897f0a56 0x25e41e4873303b2 0x18ac291897d01b2)) (q (w 0xcaa3f8c2b3017e 0x55c16681b106d6 0x244407d8b1b855e 0x18ee4c381c30c76) (w 0x21dc3d8802f1b01 0xdac0da80ad04fa 0x23d423f8bc296e7 0xcac67c887700d2))) (q (q (w 0x4fc02f8b1b16e6 0x2ab247ac987020e 0xe7c3ec886b1142 0x244418d86511302) (w 0x16a4498863b11ea 0x1f0c27d87f10b3a 0x271c2af849d0e0a 0xf241b9898d0e66)) (q (w 0x148c4be80d912f2 0xa6c4b980bb12fe 0x14ac4bd81d91316 0xdce3158715017e) (w 0x21ac577881b1b8d 0x13ec1b9811b09c2 0xf24399855f093a 0x148c4be80d912f2)))) (q (q (q (w 0x7644c580bb12fe 0x18ac05f852b12f6 0x7662ce87aa81b3 0x25cc4c180d91bb5) (w 0x1c409f40d98536 0x191c06c429b820a 0x1cbc53140d98c56 0x18ae25384f486e7)) (q (w 0x234c44086cf11a9 0x1aaa31dc72f0bf6 0x11dc35e47f19afe 0x23561e484dc91a7) (w 0x1d3247ac30f18ad 0x2f742fb49318e26 0x260e1218d149303 0x271e26e8aeb0c69))) (q (q (w 0x2992556c3990999 0x1ce463a4b1b8e5e 0x2db61cf8b6c96e7 0xdf25d6cc7b06f5) (w 0x2b544c54bb18522 0x2f762bf87849767 0x12f2600ca890f31 0x902619c509073e)) (q (w 0x154c2cf8c6f8946 0x328e2498608990b 0xc145af4ca98a32 0x1342655c38506fe) (w 0x1c4c658c4cd0076 0x1ffc1ae819e996b 0x331653d85af11de 0x239c42982a5196d)))))) (q (q (q (q (q (w 0xe1c49b870514f6 0x4b44f287310ea2 0x2be44e489e901b6 0x148c5818b8909e6) (w 0x8c4c889d10e2a 0x15241c7838d05ce 0x339639e85430a8e 0x13bc331864f07d1)) (q (w 0x151c2a4841f0a46 0x193e67289750e7a 0x33962af87051a21 0xb2416682af1a5d) (w 0xccc684c4d519d3 0x1c543a64d0f822a 0x34be06b83869a2f 0x197c4ec84b712e9))) (q (q (w 0x33841c7838b0c8e 0x1cdc6c1c86f1aab 0x27a444f89369b0b 0x36142708bd50246) (w 0x8d432e89c50a06 0x1dfc3c1825905fe 0xe344ee838b0e1e 0x1cdc2a185470a96)) (q (w 0x27244318ce4913f 0x36163a6852b1aaa 0x1cdc32e89c50a06 0x193c4e6889f13ca) (w 0xc6c079817e9b47 0xd9c48b89ab0386 0x27a449b87ab02b6 0x29d42708bd50246)))) (q (q (q (w 0x157c433885d0ff2 0x26444e484fd19ca 0x27946d187150e26 0x52c1c6838b113e) (w 0x273439b85470a96 0x32d4697489f8c9e 0x1524295871309a2 0x227c4e84da38a86)) (q (w 0xb944c84dad8a5e 0x36ee2a186049b73 0x36b444f89d10a8e 0x36b62978604913f) (w 0xe2c5528dc393a2 0x15840e185f69b8b 0x372627e85a70f7a 0x371453a88811b86))) (q (q (w 0x150c2a3815b122e 0x67c0df8dc29b8b 0x16ec27288730ffe 0xe2c6e289370246) (w 0x150c2a3814b071a 0x27226e1c34f0e6e 0x26426e1cdc31b46 0x34426e2c783066a)) (q (w 0x245a6e5c7050ada 0x2d1c19d89911186 0x2bbc67289e50f06 0x274427e8bd510d6) (w 0x26ac6d189c91b5a 0x1b6c39c89e91b86 0xe2c32789cd113e 0x150c2a3854b071a))))) (q (q (q (q (w 0x227e35187ac8c9f 0x230e3d6827d0369 0x2f525a3c10d1a5d 0x42c1c34da394ea) (w 0x37161748dc49b87 0x375e4f285430a96 0x1c6c6ecc2e91321 0x33926ebc9e51bae)) (q (w 0x37862858ddb9722 0x1bec39587211392 0x27a26f1cdd90f7e 0xb3c5d386e91926) (w 0xc3c1988567007a 0x34242948917077a 0x2d1c5818d0f09aa 0x376c4e44d0993ba))) (q (q (w 0x1bec39584191a12 0x150c6eb8de30f7e 0xba44c885490a8e 0x376e3958dda9a13) (w 0x37be3df8de78df6 0x48c2d481bb0481 0xe1c0b289371be3 0x245c1dc89cd0ace)) (q (w 0x2c0c68784d50a2e 0x34246f789c9168e 0x378c3df872b071a 0x26442a485431bae) (w 0x2c0c4e44d0985d2 0x264468484fb0a16 0x15262a1854905d2 0x35c684c0db0285)))) (q (q (q (w 0x375e27d86049a1f 0x193c6f1c2e913c1 0xe241c583f29bdf 0x27946e589169be7) (w 0x39c49b8abf02b6 0x2bbc53a84c11546 0x1bfc6f988451086 0x14b44e689c9138a)) (q (w 0x181423b851d0a4e 0xe241c6838b0c0e 0x2c0a551c5430a8e 0x2a8c4c84df78a4e) (w 0x15244e88dd71bde 0x193c4f085430a8e 0x44c1d984ce8a93 0x13cc36d84d09baf))) (q (q (w 0x275437e86189bdf 0xe3c1c486790d06 0xe341c58aa09bf3 0x37ee17689aa9543) (w 0x152632789e10a92 0x1842327c1e70591 0x145c54a46118e7e 0x34dc1fc4dfd894e)) (q (w 0x2a845608d109a6f 0x37fe37f872b0a02 0x380600a800f070d 0xc6c41b4e03890e) (w 0x340638b8d009c0b 0xbfc703c30506fd 0x32ac1644e0982da 0x27346ff89369957)))))))) (q (q (q (q (q (q (q (w 0x383638f89ac9c17 0x4fc707c05f07f1 0x384e1c4838b1c23 0x385617f833302d9) (w 0x25d2466c8cd0c3d 0xb240f28e1785de 0x38665a383871c2a 0x386e5fd88cf0e91)) (q (w 0x27444e287bf1c26 0x50c27d85270a52 0xb3419a89e50df6 0x1c8470c80db01c2) (w 0x2c0270ccb470e56 0x1efc4f489e51bf2 0x21ac1208a710f72 0x6ec55081230b52))) (q (q (w 0x145c26389d1139a 0x153c395838d0a4e 0x38763a184f4898f 0x1a4c34e863513b1) (w 0x16744f483670f5a 0x2f5455084db126e 0x149c28b89d1139a 0x1cac1c7838d0716)) (q (w 0x13ec4628b7d14ea 0x273461e84e09c3f 0x231453a872b0716 0x13ec4e484c101ce) (w 0xe344638aef0712 0x388e19d87849c43 0x15844f289171bf2 0x14744e88ce51bf3)))) (q (q (q (w 0xe2c1fc805f1c42 0x233c5fd8a710712 0x2bbc70f8da71392 0x1e0a710c4fb118e) (w 0xd9c63a833b0db6 0x245c49b859d0eb6 0x2a8426d89e513d2 0x27346728bd50ac2)) (q (w 0x2714296852113a2 0x387c4e48da71c42 0x2bbc395838d0716 0x13ec4628a75118e) (w 0x388614f8ba49c3f 0x512712c29f1691 0xe2c25b4e2780fa 0x31244e244b7871e))) (q (q (w 0x380e2478e029c53 0x1efc3dc843513c9 0x370e06b8dc2886b 0x27a414f8c870705) (w 0x277455f89e50f66 0x13ec2868e289c57 0x1c7c4d68e149c53 0x2ce46e54e2d8c9e)) (q (w 0xc3c19989170ada 0x23343a44dcb9c52 0xe246e582c903a2 0x2724714872b071e) (w 0x370c71689d51c32 0xabc0f28386919b 0xcd46e5c2cd0592 0x38ac46689e50e36))))) (q (q (q (q (w 0x36417489911b86 0x23366fd854905de 0x1c044e48e191321 0x15246fd88cd0dfe) (w 0x7b41578386919b 0x27326e1c2c9059a 0x177c3d64e19894e 0xce43c04e298d42)) (q (w 0x1a3e34787170eb6 0x38ae06b8113070d 0xbfc1728c571321 0x38b64d5870f02da) (w 0x36e4387834118ad 0x218a716ce2d1356 0x13f425d8e2f9aaa 0x38c61c4838d0e6e))) (q (q (w 0xd0e1c783890685 0x22641a1865113a9 0xe241c684bb10c6 0x19744e243438e1a) (w 0x2b7c39889e89c67 0xe3c1c6874f0eb6 0x38de3ad8da09c6b 0x23344f08e2d070d)) (q (w 0x1c247184e2d8a92 0x37046e189cd13aa 0x2d5c2a7858d1392 0x274408883410e1e) (w 0xc240b686ef171e 0x27842a48e2d0562 0x32aa6e1c387119a 0x44619d82b10222)))) (q (q (q (w 0x1b9457c84fb0685 0x5bc5ff8a9112ea 0xe141bf830504da 0x27742a7858d1392) (w 0x93a158c33b0e1e 0x5bc5fe837f04da 0x277415887830ebe 0x315c4c8833b0e1e)) (q (w 0x15244ee833b0222 0x27846e183870e1e 0x15246e18e09119a 0x93e1ec84f48223) (w 0xac6279846909e9 0x50a1a1c2cd1321 0x9b45bb44698a5e 0x2a464ee837f070a))) (q (q (w 0xe341c5873709c1 0x1cf428a84f296ef 0x2a467038a9097ff 0x36e26e1c70f0f02) (w 0x38406b870f059a 0x2f52070cdc31356 0xe2c57c84fb1b06 0x27426e1c731071a)) (q (w 0x27a43728dc308d2 0x1b9457c4dc38eb6 0x36c6e189cd0a46 0x14ac57c4dc381ae) (w 0x3866e180e09c0f 0x14c463d828900fd 0x2abc0a18383027e 0xcec19c88e502d6)))))) (q (q (q (q (q (w 0x4fa6e1c2ff13ba 0x206c4ea4e0980f2 0x35544ba88630cb2 0x27244e2856105d6) (w 0x14bc295853113a2 0x245c39b838d09f6 0x36c06b814302ae 0xd046dc4e2d9356)) (q (w 0x26ac17f8e2d02d6 0x148c06b81429b73 0x370c6dc89cd01b6 0x38406d80d7001a) (w 0x23344f085490222 0x134422184d281c3 0x110e6a084d08223 0x2fc6a0c0750291))) (q (q (w 0x24c26e1c2e71b73 0x140c1fa49318a56 0x1dc03889c511f6 0xfd61c4838b00be) (w 0x14ac22186e71261 0x23ea5a3c713168e 0x52403883f5038a 0x278429583871c56)) (q (w 0xfd625389cd119a 0xa9c3838d550db1 0x1bcc4f489910ea2 0x1c4c1c7838d1712) (w 0x273439b86f50a56 0xc40a446d9894e 0xfd42a784cf1c5b 0x279436c89ab0f86)))) (q (q (q (w 0x14ac1c38e2b01c2 0x14ac54b88cd13c2 0x38ac46689e10e26 0x12dc4ba43f5870e) (w 0x2d1c1fa89d08db3 0x152446689e101c2 0xfd42958d0887eb 0x27842a48b471c56)) (q (w 0x12da1fac0e1119a 0x1cd46aa4b478e6a 0xf7c67289d910c6 0x176454984f909f6) (w 0x315c6974d098e7a 0x26441878715059a 0x34be15282a70eea 0x21744328adf11be))) (q (q (w 0xe3c1c6850919ca 0x1d4439887050abe 0x342668489e90f6a 0x34244e2851f049d) (w 0x6f447d424f8e7a 0x11c42318cc51876 0x13bc49b816913d2 0x147c1ec8d8f1982)) (q (w 0x3844f285490296 0x46c46689e10e7a 0x24da238c0db070e 0x13bc4f481a514f6) (w 0x1c5462b451f94e6 0xa94153830f1322 0x1d443da8adf0eea 0x30ee1c7838d0e62))))) (q (q (q (q (w 0x3316466852313c1 0x5bc18583050f61 0x278439e8549152a 0x27a2684c0db119a) (w 0x13b42358d091876 0x2a6446f8cc50a3e 0x1424672885d10ca 0x36c1c38471138a)) (q (w 0x1c144e8855f049e 0x3844f283f51392 0x93e46689e10e7a 0xa9c3ba88f51321) (w 0x21744328adf11be 0x370c4c8447199ca 0x41417f82cd09db 0x139c096816902de))) (q (q (w 0xe5437a86e10a92 0x2a1a273c24f095e 0xd0a28fc5d90d42 0x214c26182a701ce) (w 0x29ec17f88e715de 0xe241c6893702de 0x1cc4382855f071e 0xf644e243438ea2)) (q (w 0x11c427d850909e2 0x1d443da83430bb6 0x139c28f89e90e62 0x1b8437a84af072a) (w 0x15241c7838d049e 0x272438289d10abe 0x273407089e507ea 0x1ed46978ade849f)))) (q (q (q (w 0xe3c1c687310ea2 0x219446f885d13ca 0x11c64ee88b68687 0x276439a865f0db1) (w 0x339442e8b7d0c8e 0x139e4e489e513a2 0x147e18583050f55 0x1cf43d486b306f9)) (q (w 0x130c07381428db3 0xe241c68d790686 0x65c4f287050abe 0x12da1a1c9cd025a) (w 0x2ed4261885d16fa 0x1dc4ec89750e6a 0x12bc1ca83db0cc6 0x4b41a184f309e2))) (q (q (w 0x1c142af8389071a 0xd0e4e6873d13ca 0x1dc0b481050289 0x101c0a248b7801a) (w 0xe1c06b80e309ea 0x67a45bc73d116e 0x26ac1a681bf03b2 0xbfc18583050db2)) (q (w 0x27a445b811b1b7a 0x21743ff8a9914f6 0x1cf44f2814b10ce 0x1c54166414b926e) (w 0x195c33181f103b3 0x1dc04a83af007e 0x8ac18482ff001e 0x36c6de838702d2))))))) (q (q (q (q (q (q (w 0x101c27a409593ba 0x51403b838701c6 0x52c26180e7012a 0x13ec28489c50686) (w 0x273439e824f09ce 0x27842a48389071a 0x1c144e8855f119a 0x3844f283f51392)) (q (w 0x218c39b8d54812b 0x2544f284fd19ca 0x27844e883f51392 0x380a04ac0e1119a) (w 0x14bc30480db93ba 0x38e2978d0e81c3 0xc2417f81d909d9 0x38c1c3816f020a))) (q (q (w 0x38c0b4414b8a5e 0x1edc58340e38296 0x31ac1c3414b8ea2 0x38c0d2846901ae) (w 0xe0a06bc0e10a5e 0x152406b40e18692 0x25604a88cd13c2 0x35e277805b09e5)) (q (w 0x157c2848e2f1a21 0x4bc5f740e38e0a 0xd8c30541a58a46 0x16140a3806d00de) (w 0x172c2e381690026 0x148c097801113ba 0x38c71941f18a8e 0x6944e481f113a2)))) (q (q (q (w 0x19441cb40e393ca 0x444084816d188a 0x151c1f183e10026 0x1c4c25380d709ea) (w 0x2774097852301c6 0x38e39e80950022 0x4cc0d2c3e109e1 0x161c2c181690026)) (q (w 0x148c5a841338022 0x51a071c0e303e3 0x191c4ec424f80da 0x182a071c0e30e6a) (w 0x14bc4e84309891e 0x11dc2ce86028617 0x12ec1f98bf30a9e 0x229c5778bfb17d2))) (q (q (w 0x197c4ba84b71142 0xe341c584ff0e12 0x19444ea87370712 0x2f7408a88248687) (w 0x232c6fa857f09ae 0xd0c4e4857f0022 0xd0e4e883eb0616 0x1b941de84450efd)) (q (w 0x15fc387874d109e 0x1a0c34383bc86c7 0xebe2bf84d71bd6 0x5b21b1c3eb06c5) (w 0xd8c59182ff030e 0x442bf88cb075e 0x27441f5830b0016 0x217471a878286c7))))) (q (q (q (q (w 0x39c08c84c1030e 0x1c341538389071a 0x4a0c3c9911392 0x182c2a38463091e) (w 0x16746d643af8c0a 0xf8627f838b17e6 0x2d1c4ba806d0291 0x61c1f0886f19c2)) (q (w 0x2744185800b0022 0xd0c4e484ff0e1e 0x173c6188cae830f 0x4c057830501e6) (w 0x160c0b4816d122e 0x61c2a785430b0e 0x26441b189c90e1a 0x276400889dd0686))) (q (q (w 0x93c4ba418793a2 0x2df45bb8b470236 0x1c146d3885d14ea 0xd0e18584b509fe) (w 0x2bc182812b0369 0x5a40b685cf06c7 0x27242be85810026 0x27742a785430686)) (q (w 0x27941d789d10022 0xc2c4e889dd030e 0x191c71989cd13b2 0x369a0c3c09501c6) (w 0x934238430b8a9e 0x29406280cb0a3e 0x24dc4f488fb0e72 0x11dc23f805f0b3a)))) (q (q (q (w 0xfe452b8aa117aa 0x229c5fd8be907e6 0xe241c6838b168e 0xa0a126c5030e6e) (w 0x11dc23f88fb0542 0x36144f2434380da 0x2df456886dd0eb6 0x1ce41a183f31086)) (q (w 0x2a845ea893713d2 0xe3c1c4838d0716 0x25d46c185030e6e 0x25432e89c5049a) (w 0x276407189cd0e6e 0x52a071c1870c8e 0x2b744e441878b4e 0x1d7c2a5816c849b))) (q (q (w 0x1c640848c408687 0x27821f0c4a70a2e 0x43c0a143f585da 0x2abc1bd44078a2e) (w 0x264438d87f088e3 0x12de4f289dd05d2 0x12da261c7411bce 0x12de3a084c30f7e)) (q (w 0x1442a38b4b02d1 0x37f428b84f51526 0x1d0425b89c9094e 0x376225bc12f0022) (w 0x37e2203c12f080e 0x29c46888ce50a9e 0x1bfc5ca88c715de 0x27a43dc84071392)))))) (q (q (q (q (q (w 0x1bc0a34407896e 0x13ec28789c5096f 0x2546fd812f080e 0x3762203c0e313c2) (w 0xbb44d584c3866a 0x27a46d1885c89cf 0xba44c88ad518a6 0x14141c4838d0716)) (q (w 0x139e2738dfb0dfe 0x13b617687951355 0x13b417f818b02d9 0x217453a8bd513d2) (w 0x150c6ff8da7126e 0xe341c584e70a9e 0x1bfc25a85050022 0x27943df8dda85ff))) (q (q (w 0x1bfc4e6850505fe 0x43c09f42ff93c2 0x25d44c8806d09cf 0x13b609582ef05d2) (w 0x14a462445499392 0xa7c06588fa8a97 0x37cc029847708fe 0x43c2a589c51c26)) (q (w 0xba406c899100da 0xbb460f89ab05de 0x152449b8aa110de 0x273428282ff1392) (w 0x27843958095080e 0xcd4327405381c6 0x1bec37e89e513aa 0xc2e577830a85ff)))) (q (q (q (w 0x26aa1fac0e307e9 0x15fc38c83f51b8a 0x14c4e880e313c2 0xd0e04a80110686) (w 0x181423b852d1b61 0xd8c00944078c0e 0x101c2a1858302da 0x29d460f8aa1126e)) (q (w 0x2b7442e88630b3a 0xe344ee838b0982 0x1404008872b0712 0xcd465543638dfe) (w 0xd8c07380f31322 0x27246fd891713ba 0x38c4f080950686 0x1e121a1c05313a2))) (q (q (w 0xfd44d5833b1522 0x14c4e883430b0e 0x151c2e581688687 0x5a42c383ae82d3) (w 0x5a628e801113ba 0x14744ee8133075d 0x273428e81691b76 0x14c4e880950686)) (q (w 0x39c087824c8267 0x9360368e1682d3 0x13ec2838b8b1399 0x2ddc4e64343849a) (w 0x38521b1c11b025e 0x27a41b3837f1546 0xb544c888570ea2 0x2a845bb893705d2))))) (q (q (q (q (w 0x130442e886514ea 0x441c78389071a 0x273437d83430e56 0xb5629389c90a3a) (w 0xdfc1c18289191d 0x15b448b88db14d6 0x24dc4f38dff13d2 0xb54073813f0256)) (q (w 0x147429389cd1392 0xbbc4ba801113ba 0x43c6ec42d5849a 0x2bbc26089c9075f) (w 0x5241b180e710d6 0x9341a182d5028e 0x93637d8389071a 0x14b403783af0291))) (q (q (w 0x376216ac24d138a 0x2714296806f1736 0x4ac7054343849a 0x245c2b68147025e) (w 0x14b416a89c90686 0x26ac12689c500de 0x274409989e507ea 0x38c4f0809500a6)) (q (w 0x231c1858e1e80a7 0x2564e486ff09f6 0x2644071c3351625 0x4ce17782e90d6e) (w 0x27a45f5829f167d 0xba405d87b31322 0x4cc4f2874905de 0x13ec39589dd012a)))) (q (q (q (w 0x37ec29389c90dfe 0x2ee00980da812b 0x24dc58189e71391 0x17142a289cd13d2) (w 0x121c05d85c10b86 0x27743058605091e 0xabc25780e48177 0x279206dc12901f6)) (q (w 0xbb44d581330176 0x4c70040bb812a 0x93632a8e168267 0x356a16ac2730705) (w 0x2e9c4f4430b8d06 0xc3c19a8a6b13ca 0xa7c5898beb0706 0xbb44d58e1713ba))) (q (q (w 0x4ca1a1c0bb0a9e 0x9b435e413393ba 0x52403a83bc875f 0x273408786910afa) (w 0x271428685071392 0x2ec1a18e170cc2 0x4bc0d243f5812a 0xe1c203c5c7034b)) (q (w 0x1a4406d81330772 0x27244e685710afa 0x27122a2c50d0a0e 0xd0c1fa85450ca6) (w 0x25604a80530176 0x2ee2e187610a99 0xd0e23184650f59 0x12c23380c10169))))))))) (q (q (q (q (q (q (q (q (w 0x376205ac1af0282 0x2d1c4ec4095812a 0x12b406b43f58c8e 0x25432f89e08a8b) (w 0x1e7204ac02312ea 0x1f44ac454995b2 0x1b663ad8d008d6f 0x27344f485a714ad)) (q (w 0x264438a8dc11712 0x229c5388be91742 0x27644ea83f51142 0x197c323865112ea) (w 0x27441c78389071a 0x1e5632e89c5012a 0x1fc638981091aed 0x206c5fd85eb1b61))) (q (q (w 0x218c43788a714ae 0x35541fa89d913aa 0x27441c686470ca2 0x13ec32e89c5012a) (w 0x273439b852b1392 0x25d21fac7950a46 0x3321fac3f50cbe 0x21aa3cac491011e)) (q (w 0x16744e684db1b12 0x1a8461387ad0e82 0x27540998a6b0dfa 0x16242bb86790d12) (w 0x1d6c55e8b011a02 0xe241c689dd0716 0xfd44f0872b071e 0x82433248258e32)))) (q (q (q (w 0x5146488362909f 0x13b40368937098e 0x43c19a82ff1b96 0xba44ba89ab1322) (w 0x278439582ef05da 0x163448b871907ea 0x5140978dca86c7 0x264403e810f066a)) (q (w 0xbb417480bf1356 0x1c641fa89e105de 0x143c28289c5139a 0x2544e8836309f6) (w 0x1f5205fc3f513c2 0x1d41c343638956 0x139c4c8438780da 0x46c1fa89e105d2))) (q (q (w 0x131c1b18386898f 0xbbc4ba80530236 0x27841748991021e 0x16a42fb436387ea) (w 0x2204276c1bb098f 0x49c48b8a75126e 0x1f54379850516ee 0x36c25582af139a)) (q (w 0x278404a89d100a6 0x22de390810f07ea 0x27442828c9116ed 0x278437d872b012a) (w 0x145c0a448cd87ea 0x2fc4f288cd139a 0xd8c45b8387021e 0xbb44d582e91322))))) (q (q (q (q (w 0x278417789750a9e 0xd0c35e40bf87ea 0x2394148836506c7 0xa4635089dd0efa) (w 0x27144e684a71981 0x209427d850f0a0a 0x15dc2c481330522 0x1efc4d589e913ca)) (q (w 0x274405f87c50f72 0x2fe1fa89e1012a 0xa7c1be8d7f1bb1 0x26ac4ee82ef12ea) (w 0x27943dc89e90f8a 0x278404a89d10f7e 0x26ac4f284c307ea 0x2544e887c50f7e))) (q (q (w 0x231c3a483f513c2 0x1bfc28584bb15de 0xe342a780bf1392 0x1cac04a89d10712) (w 0x64205fc3f513c2 0x9344f04133820e 0x2e4425d424d87ea 0x1bec3958de08523)) (q (w 0x278404a89d10f7e 0x387c6fd438787ea 0x2fc16786f51606 0x187c0e88721021e) (w 0xe241c788c714e2 0x1cac3a4824d13aa 0x2544e887bf0df6 0xe1c4e483f513c2)))) (q (q (q (w 0x3864581424d93ca 0x272412684fb0a0a 0x278404a89d1070e 0x37644f280bf07ea) (w 0x5a2126c3f513c2 0x27a42d383890716 0x93417689ab15aa 0xfd44f082e91322)) (q (w 0x5a604a89d1017e 0x23140b482ff1729 0x2b544f48bd514ea 0xba44ba89ab1322) (w 0xe341c582ef05da 0x2744282824d017e 0x5a61fa89e1012a 0x1f144d584351bb1))) (q (q (w 0x278404a89d102d2 0x378a0b4c0bf07ea 0x1d046cd42ff87ea 0x239419c8a6b0eb6) (w 0x1ee43c289ab13d2 0x2544e889dd0f8a 0x93405f83f513c2 0x2d3a1c3c169139a)) (q (w 0x4ca21ac10f0a2e 0x93405f80530682 0xe1a029c2ff1322 0xe243a486190cf2) (w 0x218c44c872b071e 0x15846d38aef118e 0x142c37e8053122e 0x93438d84351392)))))) (q (q (q (q (q (w 0x5a44e682ff1322 0x278404a89d1017e 0x2642029c9d507ea 0xbb417489ab1652) (w 0x1a0c05f83f513c2 0x13ca029c24d00a6 0x3ec4d64095895a 0x1bfc66740bf8e3e)) (q (w 0x1c5c3ad8de482d3 0x18642a78d2a849b 0xe1e15b885285ff 0xfd62bf87190999) (w 0x130e0878721059d 0xee018803b0289 0x51a412c73315a1 0x233629688b780fa))) (q (q (w 0x1e9a35bc6b70289 0x5443f48db8b92 0x23d65048013001e 0x365247dc3691929) (w 0x1d0c27884f307c6 0x24de1448b0c922f 0x20b41e4820d07f1 0xd541ad8b2e841b)) (q (w 0x157c3a88a8092eb 0x24524d6c7050f6a 0x1d446cb49c58682 0x3d43e949c98abe) (w 0x157c3ec40ed81da 0x12ac08187d481eb 0x2736182816c8207 0x9644e8c2fd0469)))) (q (q (q (w 0x17da4eac7830efe 0x88a4ecc7c50a0a 0x88a015c0350056 0x36ca4f2c039005a) (w 0x6ba4f4c741095a 0x3f426949cd939a 0x1d4418f8ba89503 0x2a8640a88b49523)) (q (w 0x52218ec31d0ee9 0x6f42fd4aa38a52 0x1ec2994ad188fe 0x313a56cc13f0286) (w 0x2bac26e4b07893a 0x2fd2586c3c9105a 0x18e2594c5670636 0x19744ad4b3f993a))) (q (q (w 0x2d2e2d785f6968f 0x72c39983c90c71 0x14bc5c44b4f839e 0x2e462958b9896ef) (w 0x126c1cc839f12ba 0x73453888530c3e 0x10e25cdc1cf0392 0x363221cc721022e)) (q (w 0xe7c30f4ba98a26 0x2f760e781c9176b 0x392265c7bf0995 0x42c4264bef8dc2) (w 0x14a45534c3181f6 0x2bf657e84de9877 0x1b462d83071a01 0x9b40978147046a))))) (q (q (q (q (w 0xe141bf8c311182 0x1c6c4b48335157e 0x31063438b00860f 0x2552622cdc112d5) (w 0x1c6c622830705da 0x2d1e5a78b46860f 0x256c4ae870917b9 0x194432e88a512c6)) (q (w 0x2284538871b0cbe 0x2be439d8965168e 0xb3a183c30712be 0xbbc4a848a58dea) (w 0x3116183896b168f 0x313e17680e312a9 0xc1e183896b188a 0x25ac1778c4f12a1))) (q (q (w 0xc1e183852f188b 0xe141bf88c1155d 0x3512627c33512d2 0x1ce43d48c5104e2) (w 0xdf44b788c10eb6 0x1c6c4b4834906ba 0x2554627892f066a 0x314632f895105d6)) (q (w 0x14c432b8d310e99 0x1cec49846578e36 0x2d3c425896512ba 0x33845f4865712b6) (w 0x314417188271052 0x313c49781230b52 0x1cdc1758955066a 0xc1c4b081cd0396)))) (q (q (q (w 0x3702183c65f12a2 0xc1e183895f0e36 0x195e34e873f184d 0x2ea409781291099) (w 0xc1e1838c44904f 0x25744ad810f1c4d 0x254427d850b0a1e 0x209c4ad482985de)) (q (w 0x143c414895f12ba 0x209e3a485050a16 0x20a639b8a9f12bd 0x36fa425c65f12a1) (w 0x1274429492f8e2a 0x31160e781cd0e0a 0x25bc627c7391261 0x2e6c5ee875112ba))) (q (q (w 0x2d3c38188a114e2 0x191c328896512c6 0x257c414830712da 0x20a632e895b153e) (w 0x2d3e3a885a70f2d 0x2e6e41482ed12d5 0x52409480751099 0x5a2426c51d0286)) (q (w 0x2f761cf8d87118e 0x152a628c47f0bf9 0x14044ae8c91821e 0xec264ac82912d6) (w 0x192c4a843b18956 0x3276414896b05de 0x20a44b58655168d 0x2fac6368c16968f))))))) (q (q (q (q (q (q (w 0x1efc4134afb95f6 0xc1c4b686fb0e56 0x256a413c82912d6 0x2bea636cc950a0e) (w 0x25565cd895512d2 0x1d241778c6d12a1 0x1cac4aa896f0f66 0x25b4414896b0df6)) (q (w 0x4bc6184969860e 0x1d2427d81470292 0x1cac4aa896f0f66 0x25b4414896b0df6) (w 0x25564b4895f060e 0x25540368c311099 0x209c4b0896912be 0x20a44b582ef12a2))) (q (q (w 0x1d4c24f8852904f 0xe7c1e9883f0fae 0x73426c869112ba 0x19ec4b38957000e) (w 0x29c430f839919de 0x25b437d81c9118e 0x18e431b845b060e 0x73c41388c516fa)) (q (w 0x25945a389630e56 0x72c414896b193a 0x1d4c566869a800f 0x259c4ab82250ea2) (w 0x231c5388cef0cf6 0x116c183896d0df6 0x23145be86390c6e 0x258c39581cf104e)))) (q (q (q (w 0x25ac64e8965168e 0x2e62112c1cb1052 0x311424d895d0a52 0xf244ad822510a6) (w 0x18e41cc800712be 0x23145388b7d0c3e 0x2d1c4b18827118e 0x1cac37d8c9d12ca)) (q (w 0xc1c4b6882912d6 0x73c0e481cd0396 0x726174896a800f 0x31220e5c52d1629) (w 0x1f429941cd8a5a 0x206a0e7c143027e 0x161c3c1422596d6 0x254c173884a860f))) (q (q (w 0x174430243d3800e 0x20a635188e4904f 0x182a145c28b18e5 0xf4c0e4484b88c6) (w 0x1822003c00712a6 0x43422141c9892e 0x2136187838487a7 0x2102307c38f0c1d)) (q (w 0xe3c2134841871e 0x6a60d48ddc871f 0x35da213c70f1601 0x129c5ff49518e26) (w 0x255639c8af892a7 0x34e221ac7210869 0xa8c67649578e42 0xc2e38b830a92b7))))) (q (q (q (q (w 0x4ca4aec721198d 0x15dc46541338666 0x257e3988cbe9197 0x356248cc70b1231) (w 0x1c0c11d49618e42 0x258e3838a908477 0x2c1a4b2c7b5169d 0x1c64661496789fe)) (q (w 0x1f6638287d892d3 0x347a4b5c70917c5 0x1c2469d496d8e0a 0x2a463948cfa92df) (w 0x2322566c6fb1671 0x1b6c69848c98d8a 0x2c563618bda960f 0x31e259cc7291b6d))) (q (q (w 0x1edc4114b478e36 0xaee2d382ba9047 0x19fa5a7c71b1ac5 0x1cd41b0467f8f7e) (w 0x1aee3da86ba86c3 0x18ea57ec72f15f9 0x14345ee463b8b4e 0x258625589609737)) (q (w 0x25924b1c7b512c5 0x1c244b349658e5e 0x25b62b4896c92cf 0x2a424b7c42d12dd) (w 0x140459c4a918dfe 0x1aee38386ba9673 0x18ea5edc7411ab9 0x1574209463b8f7a)))) (q (q (q (w 0x18345d04bdd8aa2 0x2f8e00a8d689743 0x1c642c6811504a9 0x9561c384c0822b) (w 0xf2431a8c9b09b5 0x228443586dd0db6 0x3044615884097ff 0x1e5c122826705f2)) (q (w 0x23b467f877106e6 0x2fa453e8853101e 0x47c0698a6710d6 0x1c1439880530556) (w 0x3042420c007093a 0x1e5c122826705f2 0x23b467f877106e6 0x13844358be914fa))) (q (q (w 0x1fbc3e383cb024a 0x1c39880530fda 0x91417c8d508fdf 0x23b467f877106e6) (w 0x1c4358be914fa 0x1dc41228c109863 0x2b7c47388d71a52 0xb7417c835b10a6)) (q (w 0x20ba622c0070e62 0xad420980f702ee 0x23b453e885319fe 0xe3c622879b11ce) (w 0x30c426d83c50792 0x4943e787d10fa6 0x1c3f7873100a6 0xbe41ad8dce82ef)))))) (q (q (q (q (q (w 0x33fc3b88373048a 0x21ac5f48a7d11da 0x1cc4420817714ce 0xe7c27f849d0e0a) (w 0x5de003839b0742 0xb743e9838f15bd 0xdcc1e583c9023e 0x29d454c84db09be)) (q (w 0xe3e003873100a6 0x21743ba8177097d 0xe7c1d0838f11ae 0x5de24e84ff0e0a) (w 0xbe41ad82451541 0x1dc43ba83c50792 0x136c1b987971a52 0x219453a8a9911be))) (q (q (w 0x1cc40bb84bb10ba 0x1c24e84ff0e0a 0xe3e5eb84ba82ef 0xd04591865f168d) (w 0x20be54f89b28fdf 0x26dc4b981f9105a 0x2fc42848c691142 0x19744dc89b7135e)) (q (w 0xd0432f86470ca2 0x2a861cb86f69083 0x16344da88411361 0x1fbe3f7854f0b0e) (w 0x187a420cca51059 0x307c44c8bd7841a 0x206c42e886316fa 0x1c2430684ff093a)))) (q (q (q (w 0x26d2417c82f1863 0x2fc441785610046 0x25cc3f789151362 0x26dc32389b90cbe) (w 0x1fbe32e89af0ca2 0x14ac08786d70e99 0x1c3c32f87ef0daf 0x256403683948fdf)) (q (w 0x28f2417c6f5005e 0x18d24acc7290e66 0x311630686358792 0x136c1f9849b186d) (w 0x233c5fd88c514ea 0x28843dc8a36986f 0x31b65188d329893 0x1b242868b7502d1))) (q (q (w 0x2632361c6d30d86 0x4a444746c985de 0x37342fe4b75825e 0x2c08c4c798e92) (w 0x21f42df4c958022 0xf2427045bf8fae 0x45c1c9487d8e66 0x13541ff84d08727)) (q (w 0x12b427c43ff8726 0x302c25d4c9b8e82 0x302e53e8aef0ad2 0x1c3e387ed01ed) (w 0x327608587f48f8f 0x130a5cfc129173d 0x9ae087872104d6 0x305c49b82d50445))))) (q (q (q (q (w 0xb241568075144a 0xb5621c810f03ca 0x3502652c5270291 0x159c6b34cbf821e) (w 0x27fc4f9893b0e06 0x31e2661c9fd1236 0x159c5d34cc588fe 0x29244938a45149a)) (q (w 0x331e1878367155e 0x305c49b82770445 0x331c5c94ccf8ce6 0xcd419984fb0ff6) (w 0x4fc0f282c90662 0x32fc28b852b05aa 0x135216ac10f00ea 0x105c21183910b2e))) (q (q (w 0x16414f8222882f 0xb3c37a82af082e 0x32fe19983350e42 0x1504663c3bd09a9) (w 0x19dc57d87650832 0x339619283350e42 0x1c0c3df85a91839 0x291450c89491476)) (q (w 0x2bec51889f91492 0x192c67286f70e8a 0x287a676c3350e42 0x253a677c5af0b52) (w 0x33ee677893f0b4e 0xe5a676c2bf19d9 0x145c0958ced0c96 0x14ac09d8cbf0236)))) (q (q (q (w 0x33b608782d50a52 0x24ec57d81bb1985 0xcd418789f91236 0x286457d4cc38666) (w 0x2492677ccef0b52 0xccc48f8c1d0c96 0x6ec2b38bce9a13 0x1efc1878cef1a12)) (q (w 0x2bec5d3894e979f 0x2f3c48789490ace 0x2a825e7c333061e 0x292457d864b0e8a) (w 0x27ac5e74745866a 0x2942550ccc3066a 0x6ec2b387031ace 0x2f3e4948a3315f6))) (q (q (w 0x1d14550894b148a 0x33b420b812719ca 0xc3c28b84fb0e42 0xafc08d8333066a) (w 0x14a4295813b197e 0x293a3a2c10f05aa 0xc3c4a58a45179e 0x294a5e7c333066a)) (q (w 0x2bec6778c1d0f72 0x29244a68a1d147e 0x192c5e789eb1542 0x12ac1ca812b1986) (w 0x14a427d82d50e8a 0x46c19a852b0a2e 0x33ec37d8c1c8e8b 0x291450c8a3b0f7e)))))))) (q (q (q (q (q (q (w 0x24dc64687a913f2 0x88c31f828906f2 0x105c095805900b6 0x1ba437786f5199e) (w 0x2fc0f382cf0782 0x1c8408d813b0e8a 0x145c29482d5021e 0xccc19283350a56)) (q (w 0x105c036813e8277 0x79c16786f50e8b 0xb540878721017e 0x2a8609d8333066a) (w 0xb3c37a82af0e89 0xcd416a810f0e42 0x20bc09f47458666 0xef42cb84d50956))) (q (q (w 0x43c390841b084a 0x2f3e19983350a52 0x331a02ec3e500b9 0x40c0b584190a86) (w 0x4ec27341038956 0x40e390810287cb 0x43c390882f082d 0x139c424810289cf)) (q (w 0x2f3c49b83e500da 0xccc09d8aa10e8a 0x43c1988335064a 0x286a081c52905aa) (w 0x2c4a09dc72b0e6e 0x2b5c26e41038206 0x2e5a273c5f507cb 0x1d1609185bb06ba)))) (q (q (q (w 0xb3415689370709 0x40c512810f0e42 0x16ec1ae89e2905f 0x2b5e0ff82229543) (w 0xe0c5358aa11455 0x289c28b8a1109f6 0xcd451483310a56 0x28944178325126e)) (q (w 0x21225e7c1031282 0x2f3c19289370662 0x40e0818a25105e 0x20be09581271175) (w 0x8d25e7c0bf12c1 0x1094036893715ae 0x1bd41578443082e 0xcc419a83250666))) (q (q (w 0x43c39082c9059e 0x52216ac10305aa 0x43c16a8417843e 0x70448742d58206) (w 0x6f447848f391e6 0x362478c8f30376 0x212c30248f385de 0x47c09287c69097)) (q (w 0x123c2c28606997f 0x331e28883f49987 0x2c2667c3190ee9 0x95c4e840b186d6) (w 0x6bc0c7819104f2 0x14427849d18362 0x10b42fb404d809a 0x1c63b442d8bf6))))) (q (q (q (q (w 0x30ae0038c2a98ef 0x2f22004c0070011 0x1c3e94bc9800e 0x1f3e00387ce8fa7) (w 0x2e1a3e8c0070fa1 0x1c40a4b87800e 0x30460038c10902b 0x275a113c007044d)) (q (w 0x1c59749d7800e 0x25d60038974965f 0x286a003c00701d9 0x2802076c52b0a2e) (w 0x197c06c4ce58a46 0x3e40828b6099db 0x344069819e99df 0x22c63e788b09a13))) (q (q (w 0x10b442c8285165d 0x3b467242858bf6 0x11fc485442d8e8e 0x146c57c485993fa) (w 0x2db63068b6c8a37 0x5400780131175 0x1f4c2094ce5944a 0x34402384511a1f)) (q (w 0x299c2f98027074a 0x221c25f84bb09b6 0x23a44768aef1776 0x169c384849d11ce) (w 0xf141f94d118e5e 0x70c6714d1f88f2 0x1e143ae859299c7 0x20a46134d298f02)))) (q (q (q (w 0x34ae28384da9053 0x312a697c51d0c15 0x1340a04c4b8e06 0xfa42784d31825e) (w 0xf146954d33922e 0x1f1a695c7250b6e 0x11e45e44d3981a2 0xe6c1d08c79097e)) (q (w 0x16942cf8c149a77 0x98e13186989a8b 0x272c4f7850d1401 0x339c3a08d7c9aa3) (w 0xe6c6874ce7801e 0x43429484ce9aab 0x1e1452443b38766 0x3566338854f0abe))) (q (q (w 0xa7c6adccfd130d 0x1bd45cc4d5d8c8e 0x43c39182cd19d2 0x8c5124d638e42) (w 0x20f41ea4d67930e 0x1f9449343d5982a 0x27e26b4c0e7020e 0x14ac2988a0912ce)) (q (w 0x16742d38d7c9aef 0x14b467287bf112a 0x108420d896713f2 0x35e66bb8a45084a) (w 0x35dc6c1c1e51ab5 0x106c21281ed18da 0x42c16481d10842 0x1b6c3748c569aef)))))) (q (q (q (w 0x13ac3d3836e98af 0x315c6bb8d4b025a 0x42c09f81490236 0x8c4339867719f2) (w 0x1094210841b0466 0x18b40f38d5a98af 0x1efc5cd8a310e3e 0x356439386750ce2)) (q (w 0x28ec52289f906f2 0x1c6c3c04d599aba 0x35626bbc6710cee 0x14845048ce50776) (w 0x106c29185170a3a 0x28ec62b84250842 0xde46bb8a491aba 0x1d2c01185328777))) (q (q (w 0x27e45b68b05130e 0x74427d82330462 0x1d2e50c8a09093a 0x291467287bf1521) (w 0x106c3a585310a5a 0x1c1450c84250842 0x43c504856d1412 0xb34165892701ce)) (q (w 0x359a3a5c6e90de6 0x28246b487bf053e 0x277c4a44d59821e 0x29d46b3c3670b3a) (w 0x1ecc42e8a4d1afa 0x6c2c7e510da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089819494550180372486),(4,1769950938648330244),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(17,1843241),(20,124521868339641412000743429),(21,792726454290980997),(29,118760477474949),(36,130868802688602808906743815),(38,999917878961578119),(39,74357719596934552016199815),(41,67),(46,4665484109443757495728421985124487),(53,7674750854955969683591),(65,126035128835749417312296977),(73,8117414164280441471109),(74,9076798003793396162710),(88,9408839390520346402970),(90,67103352923391505353326740),(93,9408852908469007302810),(95,125906229469331),(107,9076798002144061571207),(108,1376296),(109,118209647952019),(112,12953452607),(113,139101174407337),(118,119311306784854),(122,8458081755156015568616188358983740),(129,8265118743251960373417),(136,9002984002601856114836),(138,139102516584605),(142,115457138711705835902189630),(152,968373436358566035),(153,990898033041580186),(156,99135164195684672134782993),(157,16644751479),(165,1720444885033271361),(175,9224371956933029240979),(180,13872528070710259261513),(187,2596462903820825592755167729197129),(195,14093884498192760496193),(201,8117414171977157157004),(205,950370032092782724),(206,7674638263315883761800),(210,999917878962151559),(212,122607224676495),(228,123709958062225),(229,15101296841),(230,123708548391060),(231,74961665921338910543364244),(233,123709555400911),(236,1121499673456427156),(239,10773132750418941878276),(248,16980582615),(261,139654620700759),(262,59489605696771159777096836939048624165),(263,14093884498192089227295),(264,115457138711704184554004511),(266,1148553159809417388),(267,314474553190408551085539557407),(274,107900356057288093106585673),(275,1751958533056086060),(279,1135011022027219100),(285,114852675792878126175232045),(288,21270041497080665636292930020198055958),(294,140204712960220),(295,118758598426759),(298,4650168178185767948605416452004964240816775205),(302,13208400238163695902767),(303,86441664311034065799340054),(304,107598678045244541840760900),(305,1648378493358686257),(309,8412674663849934520452),(320,940873120095352198416231268381),(321,7674638255618496987271),(322,2157849512194005692042686141509236820315312206918329942048),(325,7674633757517367353480),(328,2596448046424512613927984957112388),(333,86321730297989),(344,9076770979996205965462),(349,4686035998007800537141),(356,103366241058964),(360,8302021240249378193558),(362,1008923427472842921),(381,126035017979635242799349786),(383,7221164292126739332839702784614468),(384,9261364528668149719208),(387,9335178535359395365021),(388,123709823844557),(389,139103590383803),(392,114852675792886372512571451),(395,810733703222796349),(398,940873120095352198416700973101),(401,117268165960611931365933084),(403,103367511432038389325045791),(405,1053946228801650845),(407,1139539361270186141),(414,9261116804849248575636),(415,140204712566957),(417,140201759989950),(427,945824880326280696910781571103),(432,15237474527328661594182),(433,9408911464059450671280),(438,77078356160941473930887326),(441,115457138711705834291388478),(448,9408947485158948700319),(451,8458066897759923964227587458506773),(455,2352987321590326626501989864341512),(456,108311694327940),(457,959376134184804486),(458,116008275722372),(459,15436906723),(468,73752887527039391577047172),(469,11953940565911115702276),(471,1071986467646464175),(472,7969952817076222886035),(473,120960574890117),(477,71032398757667489535402161),(478,1026932878649892996),(479,1026937276696404133),(480,124806717800596),(489,5111771402567281864138860839272581),(490,2150187984958800258232302042628102),(491,12027736550504854511622),(496,139102651064477),(498,13023824702788266934294),(499,963883583378350214),(500,1035941177416278150),(506,9335065929974743187652),(507,255042247670922662602304962582),(511,604181237950603220591672991878),(515,1013428677844263047),(518,136900472537128),(520,5801001907481576239178095651897365),(521,15053020595190753755202),(523,118758598549652),(526,113809252466820),(529,120406322233476),(531,1148557009912430780),(534,136903760986196),(536,7748811438194792953577862356205630),(538,120960709206197),(540,959366238378991749),(545,5111771402567281864138860839272596),(550,160630060596891669320068071977207424327702),(564,136904298381460),(568,8633945524590058242207),(569,131401304367238),(574,1144052852475240513),(582,1139534415280054473),(601,981902380739747986),(603,118760745910407),(606,12544200349672429617172),(609,117110136520868),(610,21270000932260853722454807573319385108),(611,871548476862218111512295505951),(613,37783396411919997736312854),(615,990910679573102740),(619,9335115471769868869780),(622,12617996333166656798742),(625,108313439240333),(627,1967626492090138552565161053650966),(630,871548476862218111512295497757),(632,999917878962077846),(635,1013428127551529110),(653,1139547611433017559),(655,1148553159809392795),(669,126941712488478997090025498),(674,9076798003793396162695),(676,2596462899286431431994423353262112),(677,117111478624404),(714,1135030266232471708),(717,129755325522001),(720,122408425186410819356295234),(721,871548476862213607912533917727),(726,871548476862200092715202641951),(735,2555846082366163931527589801771038),(752,1148555360443670750),(775,222108194734179),(776,140204511650014),(777,1135037413527748780),(789,9076770979996407218326),(794,108203214782563297027350601),(797,2576106206630961632929005114220566),(798,2596448045819348727845869540999199),(807,1031427680908943508),(811,140204712976574),(822,1603345246199783492),(831,309521583406480148304010412061),(832,1639378441399271468),(834,136352327729193),(839,1148557008569901229),(840,118211795779765),(844,1648378493358686254),(845,1648386740299874350),(853,77078356160953571377422526),(854,871548476862200096563560718367),(855,115759370157600644539318332),(859,604183655912882370899107561620),(861,314474553264218049226603929629),(865,38690090785640917651496980),(868,139649252049017),(872,1013430327178879133),(874,9408947493957793226929),(875,1121530461929513128),(876,140204712960188),(879,13208400242012121243686),(889,1098984424098644125),(904,5571493237539350437973),(913,14496727175),(930,945889557894546085716781883423),(933,41044863859699979169407070592796958823),(938,114852675792886372512530491),(945,9408893446913168605343),(946,1144052860663316666),(951,309521885785527021147976441885),(955,4990042280206309504225034221305990),(962,139104060407996),(964,135802303979668),(970,923334691171475592),(974,14093889002892771967038),(975,1612349146651205673),(982,140203706269886),(983,136900472782888),(995,19949194611137382822494212),(996,56497301374353818056886856690868830228),(997,14352044320389790793794),(998,12581201935207095877700),(999,1787965337157812228),(1000,1823994134176776196),(1001,1842008532686258180),(1002,7748447747163028619411),(1003,14499618272979467206722),(1004,1032480683002335215376782622780),(1005,76473634987712128990462130),(1006,3547445),(1007,102762273731957281459183645),(1008,14942340130748496445506),(1010,38690238458669950350630932),(1011,3350797),(1012,3350799),(1013,1098977826827509908),(1015,1139547607808778304),(1016,1121517267924459677),(1017,3350811),(1018,118757189099653),(1019,2352977417163207257746481992597512),(1020,3547421),(1021,117658348609669),(1022,16644571177),(1023,3547423),(1026,3219749),(1028,3350821),(1029,8486367012868504215616),(1030,3547457),(1031,126035018123768025208995866),(1032,881489779466072385642467991620),(1033,1427417853497886287820331148575534319357132822),(1034,1842030525603495980),(1037,102762421323925919114084425),(1040,1026930671908069381),(1041,314474552120375782775898505247),(1042,487341179100237178136676100823091751043145),(1043,1148541614803320991),(1044,77078356160948071067795645),(1045,3547447),(1046,13208332683068834390054),(1047,1008893737839919200),(1048,1026932878649893005),(1049,129202415255684),(1051,114852638899398225093468220),(1052,3252549),(1053,959370086871089300),(1054,3252551),(1056,12581143384562709635110),(1059,792725353370058887),(1060,1053948427489345695),(1061,123709823844559),(1062,12953452605),(1063,1117019166727536681),(1064,9408965512751597732015),(1065,126035018231867610875183154),(1066,127243944051482240049889330),(1067,129359564235807841105625138),(1068,9298059812248247607377),(1071,59489889687644416874026913983208407078),(1072,3449173),(1074,3514709),(1076,3449191),(1078,102763306898245296610058260),(1080,255042247670922660953037520918),(1082,6973441285742484226136),(1083,756685010740740136),(1084,1026900988382969956),(1085,900800198816596040),(1086,103366958002694580072947734),(1087,954843394345042004),(1091,3514721),(1092,864771401797632064),(1094,1134987379439861884),(1095,1143994578694602878),(1096,963850593599782998),(1098,4722911470107442716694),(1099,3449189),(1100,3481957),(1103,140202632265903),(1105,5172623587369781914494649096257638),(1106,1098994319703179412),(1109,118757927223431),(1112,1652857348336697348),(1114,1837529677708247086),(1115,118760746066070),(1116,1134993975838171159),(1117,1008886589873487968),(1118,810728206269186100),(1119,657604719426961424),(1120,139100369068205),(1121,9408839381174497566870),(1124,38690238458672699331469372),(1125,1139531116745236680),(1126,123708548391062),(1129,130857722839121),(1130,103366958029716727928528918),(1132,7221379674952900427668552736743492),(1133,9408965512754617917655),(1137,3137889),(1138,1139539361538744494),(1144,711654512695975969),(1145,1376377),(1146,981901280825409620),(1149,77078245219249011094184093),(1150,38884340957047103400135936313234882695),(1151,7379566923722537549840),(1152,7822288781492372094992),(1163,8523395679932774531204),(1164,13134568224770857803817),(1175,136905708200117),(1176,16712122581),(1179,1053948428160475305),(1180,711649014467035166),(1192,1121517267924459668),(1193,1121518367436087446),(1194,140204713124056),(1195,8117535783463230546077),(1196,136354877857879),(1197,1148524020469325969),(1198,8117540287063797440645),(1199,14093889002892771991583),(1200,8412688192242479177875),(1201,14020097521897922011165),(1202,14093884498193632993367),(1203,31133566489239492302766102),(1204,77078356169943726322843768),(1205,126034501646459158531842116),(1206,15385147562958430838861),(1207,15385039469420347007053),(1210,314468809833471633322033012780),(1211,1117012568181407864),(1216,21270224100671354205007912149505785888),(1217,37480722203628425615786021),(1225,9408893443614701092999),(1238,314474552895283167754157989920),(1250,9334917296341484306460),(1251,2393596711172995733988151103373334),(1252,21270224108098994920349051613742800928),(1253,954873080286224471),(1254,549711270947250233615007760526),(1255,125358553636981),(1256,579423041885830131666939723924),(1257,8486403092793753395252),(1258,76473782561669116780339374),(1259,65969876167093161339265914265216925700),(1260,871546361242042795309518037024),(1261,77078097852481245260644511),(1263,12618117933655130808351),(1265,4686036011202409857086),(1266,792726454291046533),(1267,4686036011201940070431),(1268,1148538315999994054),(1269,138553766912117),(1291,102763306749625409194074141),(1322,954873080286290009),(1323,103366958043230825345597513),(1324,8265105220903373578304),(1325,103366958043227526810714191),(1326,1008923978503233625),(1327,1013431976714764495),(1328,846776247090651269),(1329,115457138711705835902058558),(1330,2393611563733162676467502080507924),(1331,103367511432038939215175702),(1332,118757927297159),(1333,1148546560793501868),(1334,14093889002891698135102),(1335,73752444949314401467441285),(1336,3416421),(1337,9408812373322977894598),(1338,3383639),(1339,12654862791468833603592),(1340,255044061096568090692025499656),(1341,1720444885033295903),(1342,3416445),(1343,106692426510490925729022012),(1344,9002984002601856041107),(1345,113260906021007),(1346,1148541614803321039),(1347,140203706269907),(1348,3137895),(1349,959382732328190084),(1350,136903425425480),(1351,1148557009039884501),(1352,4722911469007931088916),(1353,9408839395470833500310),(1354,1148536666665402527),(1355,9002984002601855647877),(1356,3383679),(1357,3137917),(1358,2596462903820604222816333502840863),(1359,16711868597),(1360,4686036011202007195679),(1361,117111478452360),(1362,12618144956902162473030),(1363,7969952822025367494789),(1364,1067452076055625780),(1365,134702322122872),(1366,9003002018649834405957),(1367,1053948428495978655),(1368,13208400242012121243718),(1369,136903760969800),(1370,119305065365576),(1371,119305065463880),(1372,977380080823631924),(1373,14130782487742193238104),(1374,1148557009576755388),(1375,139101174407316),(1376,2810197),(1377,6896583820305423996690734640431124),(1378,75264635345086908319383676),(1379,139654687866952),(1380,1121530462130389064),(1381,2393611563733162676467502080581652),(1382,103065649051646486838444092),(1383,1013431976714764489),(1384,871548476862227118710610714641),(1385,1148557007965880501),(1386,1148557007965921461),(1387,6494042136800291520647),(1388,74961665921338909268279441),(1389,103669669072943054303297556),(1390,36573474423088291454156820),(1391,124826092412252981700476978),(1392,9298185943824139460677),(1393,119303454752840),(1394,534844504167757660019835174942),(1395,119303454769224),(1396,37886892394694150042681555941603852296),(1397,2941271),(1398,13134604253568883523620),(1399,3416405),(1400,106691983639995675218427924),(1401,124522938512046053061689376),(1402,977386677893398592),(1403,21270041497080665636292930020198367264),(1404,139104933036248),(1405,140203437596853),(1406,7748727258272121498166378772488214),(1407,977386678698704960),(1408,1148557009576886460),(1409,990910679573217461),(1410,6863004042621361627236),(1411,9335165015761937146024),(1412,9408830389920510238877),(1413,81919253839900),(1414,255046176938117856474140295190),(1415,977380083239551028),(1416,7822288786995836600404),(1417,12953551017),(1418,309517654471344368206515503124),(1419,977366887489404956),(1420,9335178535359059820653),(1421,2576153250166027710283027342082068),(1422,900801844728102964),(1423,9372081014208897974367),(1424,1116974629257904180),(1425,139103590645948),(1426,1139544861982556339),(1427,139104663568468),(1428,21270183535851542438757254739848855581),(1429,139104663273524),(1430,1143996227424780340),(1431,262470492037476332793191841836),(1432,140203773083820),(1433,1148557009240989885),(1434,136905574064343),(1435,9002983995448989761608),(1436,36573474445607390108893204),(1437,1103491867922202676),(1438,1098995419684708499),(1439,2393579378500919497736044788629526),(1440,106115624304809),(1441,968384434159108228),(1442,846776247359185044),(1443,9335079442970970595496),(1444,140200685994143),(1445,871548477969045276132095819807),(1446,846786653983331405525146026057),(1447,9335178529859219923118),(1448,139104932790487),(1449,631425893227580086235621040293),(1450,16644472873),(1451,1139548159443640477),(1452,7896021713497137275014),(1453,16711868629),(1454,2596462903819903255551481781420063),(1455,1053947328648847525),(1456,1116972980930379896),(1457,139102986543292),(1458,139101979771037),(1459,119305065381960),(1460,125355601207437),(1461,2924885),(1462,2353014560200310512591923113656340),(1463,3449209),(1464,7969952819276588228755),(1465,1148557009912316094),(1466,1144032512986611838),(1467,140204444647649),(1468,118761685508244),(1469,8302007728899599098006),(1470,3383655),(1471,2941285),(1472,115457138711701986202050622),(1473,9335052421375286984858),(1474,9335065933273479381197),(1475,1819512527466643500),(1476,140204444647640),(1477,118761685319815),(1478,1148541614534819999),(1479,1139548159779184797),(1480,1121513419298078901),(1481,12953567401),(1482,1693423836756607064),(1483,63477573699765219608126880083576602646),(1484,972894631594852533),(1485,3671433088694405910588113621262409),(1486,118207634505758),(1487,118761685688467),(1488,13134545706772720951337),(1489,103367622126017478889357334),(1490,139101174366365),(1491,4686036011202275639356),(1492,968391031363379333),(1493,74357940935342691024781490),(1494,8633945525690375291025),(1495,7822320306140880773172),(1496,106115624304815),(1497,77077138437119287250354216),(1498,107598678045244541303857188),(1499,118757793005701),(1500,274854729019115366590001463342),(1501,3449175),(1502,115759001083088888255914006),(1503,3449161),(1504,2892105),(1505,2596388617443576016460129555972104),(1506,2596388618048038926267444143325192),(1507,1148557009711120606),(1508,262468981064678267941168398340),(1509,316949224416969195148770803741),(1510,1139539361270243502),(1511,7969952816526467080339),(1512,21270183535851542438748247541600976928),(1513,314471832406338143370275766292),(1514,103367843486943064869191750),(1515,3992318007128177800448616884762115963963867177),(1516,12581075819022487437380),(1517,77078356106898279945904287),(1518,123314344747336099095494722),(1519,7707625167042179892444456842395668),(1520,9924825742699498405954),(1521,8634058124478226407589),(1522,115759370031484460199510096),(1523,38388006895682650980876319),(1524,3514711),(1525,12953493677),(1526,115461676898979994475085918),(1527,9039706321523815121043),(1528,8412616123095850721344),(1529,12617996333166656921670),(1530,21270183535851542438757256940415844384),(1531,2596462895357238023783994054197280),(1532,140204578291884),(1533,3514697),(1534,1053948427489239197),(1535,69125028401890842928941720276881260617),(1536,108505815248920068880187454),(1537,3121493),(1538,125356406153333),(1539,15643410979491829563423),(1540,8412616116498780954676),(1541,8458081755156237015113465793757261),(1542,272377941729657552404193001494),(1543,2596388617443576016460129421754376),(1544,1783483730447679532),(1545,21270183535851542106675325717560139796),(1546,14610298737421724516418),(1547,1053948428361834670),(1548,21270000932259644685932203904264806420),(1549,2924873),(1550,316949224343209240451831373846),(1551,3481929),(1552,945894393560854486646461612094),(1553,841834289141892124979080306756),(1554,871548477747684348346891501597),(1555,1148557009711120574),(1556,309521886043794948980335935524),(1557,314470321470415540720478142508),(1558,8117414156583860076691),(1559,2596388618048038957796489825615894),(1560,255046176864326375480163336233),(1561,102762421346446116274118676),(1562,63475173286816934754680979),(1563,4204022622071227701916505867201507861409112134),(1564,860283745827127432),(1565,959382182841196677),(1566,9933226007),(1567,114360551874702),(1568,1148557009576632508),(1569,8117553784115361456276),(1570,108203214782563297228677193),(1571,871548476862227120910640980041),(1572,9371972933313453039716),(1573,21270183501184687682448588200282234940),(1574,9002984003701568995476),(1575,17114800341),(1576,871548476862218111511355981841),(1577,6896645719727638112269359454502980),(1578,1026918033095172228),(1579,8670830005538557829223),(1580,123709958062287),(1581,9003038032051945513128),(1582,1053948428428943505),(1583,841837009925958029095454613524),(1584,9335106468967116873896),(1585,9335174023512826806453),(1586,68916889132202542184505492),(1587,1148546560793477265),(1588,1032498818955705305665744052292),(1589,14496743557),(1590,1026940575633997924),(1591,21270041497080665636306441369171525654),(1592,118760745967749),(1593,7674638264415529607304),(1594,1148557009710989502),(1595,2150128559605231334346751075393563),(1596,2596448046424512636448182318530592),(1597,1053948428160475281),(1598,136905708282069),(1599,136904298913973),(1600,3121509),(1601,106115489988671),(1602,2596457949944125916191783693582358),(1603,9408893426020367376532),(1604,9372062948129113825311),(1605,954849990944653375),(1606,869298644079460476),(1607,1053948428361777309),(1608,117111478722729),(1609,9408947491757964665004),(1610,954862087519248519),(1611,102762421305909871135719444),(1612,6896583826352857004366684597256212),(1613,9408839397120100843670),(1614,118759403692165),(1615,2596462901704283057712883156107296),(1616,102762974748767778006278212),(1617,123709958062281),(1618,123709353525384),(1619,871548477969045275582340005917),(1620,123709958054089),(1621,8633945524590393647252),(1622,103366241058973),(1623,287233222348656069942127542292),(1624,9003002018649834406021),(1625,1121490876490883204),(1626,9187469459386929922181),(1627,1098997068482363525),(1628,14093889002893778542623),(1629,1148557008100319422),(1630,77078171589914098054824056),(1631,26296571781038489540403204),(1632,9408812373322977894601),(1633,123709957972125),(1634,21270102396309607517783509552932847633),(1635,9335065929424987373764),(1636,16712032328),(1637,981897982156210240),(1638,103065538357668497993728060),(1639,940873120095352198416701071405),(1640,8302039248048467902494),(1641,139650057355305),(1642,106115624198311),(1643,136901277843508),(1644,125356405981225),(1645,7674638254518985359493),(1646,128655814000799),(1647,1053948427824783505),(1648,3481959),(1649,871548477895258300936769511453),(1650,1008926177124515936),(1651,67103426737415239834312830),(1652,9002898420463094104198),(1653,7261949424761281316156492445171734),(1654,2039848),(1655,1116979029250982008),(1656,38388007003766293057208349),(1657,138555109113897),(1658,75564874335441879278280861),(1659,115758115495227372037423126),(1660,103366240837765),(1661,1144031963700273247),(1662,16644923433),(1663,14020102025498824892508),(1664,139105000005820),(1665,7969961827575153287318),(1666,136353669611561),(1667,114852675792886372512522269),(1668,86441664369572614550757395),(1669,136354944974948),(1670,115457138711704186634248239),(1671,262470492037476332790507159556),(1672,4270766951194122470694117637802793984787652674),(1673,38690312263661193588809759),(1674,37480722203628425615786028),(1675,136905708208309),(1676,37480722203630075017445425),(1677,1040453574143418569),(1678,9076798001594171465878),(1679,99135496273114493245530180),(1680,13208400238163695689735),(1681,108203214751035350655295561),(1682,869298644079050780),(1683,13134604257418516668484),(1684,626471413061271037147977580700),(1685,103367843595028905834700873),(1686,99135496273110094796341256),(1687,123709823836368),(1688,999917878961668231),(1689,549710667369995835210221011076),(1690,13208413752811003355174),(1691,13909241388481083113480),(1692,19949194611138482535448580),(1693,17074501448522424316815757059485457138541192538345491493191686),(1694,1135012667871666273),(1695,1783486482179801134),(1696,118758598410373),(1697,1148557009576493229),(1698,119687567288493311217205314),(1699,70730204196258027646017668),(1700,1148557007965823133),(1701,981902380337037398),(1702,2596388618048038926267444009107464),(1703,1819515279198765102),(1704,963886881912594521),(1705,556749474090244277097970156648469169831942),(1706,17614096571487847391846150224063021060),(1707,604183655912936430039030988932),(1708,581890155813443708799176089687),(1709,16644923560),(1710,129208119992497),(1711,9372080983420290474079),(1712,1139548161054310573),(1713,118761551528117),(1714,21270224108098389977810386484313161760),(1715,6937215504901526848446236531023957),(1716,581886527855172554618091266133),(1717,70730573144651400432124101),(1718,40546200519853740955700543665076764820),(1719,2941239),(1720,9408947485157740609695),(1721,13134608761018009550884),(1722,14093889002893577404478),(1723,139103993036981),(1724,40878527773946781016543881756594700310),(1725,128655813984433),(1726,135255702618238),(1727,9408979016953410085045),(1728,1130537659036631188),(1729,1117021912352202885),(1730,40878527714545607218616081178587013140),(1731,8458212977707206243046224053313604),(1732,15385107034410947723332),(1733,12953550993),(1736,73752444949314404689027219),(1737,21270000932261458332952081026183856148),(1738,118211661054084),(1739,21270224100671354684636769964616515616),(1740,115457138711705835902189662),(1742,140204712829133),(1743,936844940431990924),(1744,1148555360443162783),(1746,13134644785966536564809),(1748,1067478469435760772),(1749,13208400238163494838351),(1751,1765480330611507246),(1754,10773389459995748507652),(1756,118757189001256),(1760,16712106199),(1763,136900472766504),(1764,106390158035979087915786269),(1768,62871669684270893469147278),(1769,1098981675319574685),(1770,1013431976446255305),(1771,8117540287063193264261),(1775,9187451443338951557268),(1780,118760746164357),(1781,9335065929974743072916),(1782,139105000005852),(1783,549711876332749477534313398420),(1784,2596440612436530886939045869641757),(1787,1013430876733325493),(1790,140202162692255),(1794,114852638899398225093468189),(1795,139104933036245),(1796,92918800089233),(1798,1031423831812767891),(1799,12101681153885826760772),(1800,99137451898202833453367364),(1805,12138534127781561663576),(1806,8523368657784919343254),(1808,139101174309021),(1809,1139540462862344349),(1810,140200685936799),(1811,972888031773245588),(1812,140201625632927),(1814,118760477458565),(1819,1148557009710604447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c146c6c2ef130d 0x8c43a88adf0c1a 0x35f26c7c6fb0466 0x29d46c78a4d1ace) (w 0x1bec3998749118a 0x48c4384d67893a 0x2524438c3c903f2 0xa7c1b389f9130e)) (q (w 0x1ecc5128a4d0a5a 0xd2424e8d670f7e 0x356416682a50592 0x28646ae8a3b0e96) (w 0x35dc52484fb0776 0x40c6ad42a586f2 0x29141528a090a4e 0x1d442d381768207))) (q (q (w 0x35f41b385e2854b 0x359e2128421149a 0x2fa447687b514c5 0xf246b385a7154a) (w 0x14bc50489f919ca 0x1d2c081852b0a62 0xd2421284210836 0x1ccc1bc8d771492)) (q (w 0x357451d83bb1432 0x35e410d8c3c8207 0x356416481d103e6 0x1c545048c6d148a) (w 0x40c36d87210e3e 0x106c11683bb1432 0x28ec62b84250842 0xde46bb8a491aba)))) (q (q (q (w 0x52410d81f28207 0x315c1168d590592 0x357451d8d771492 0x20ca1ddc3790206) (w 0x1c8c0a182cd01ba 0x315c1dd871f1ab2 0xde40818d771492 0x32ca06ecd5d1476)) (q (w 0x1d3437482cb043a 0x28ec62b822d0e2a 0xeee08183791aba 0x4bc0a3806d1ab5) (w 0x3746a58b9f1066 0x315c08183bb148a 0xde421284210836 0x52206ecd5d1476))) (q (q (w 0x261a06ac14701aa 0x1c3c3c0410385ce 0x268c14f810286f3 0xba44d140dd81ba) (w 0x19c433b83788777 0x1d2e3288d5a86f3 0x3540a3812f1065 0x1d2e3a58a30987b)) (q (w 0x20ca62bc7390f51 0x315c6ad4c6d81fa 0x37633b867301ba 0x1cf4081892f1345) (w 0x106c6a58d8d148a 0x295a081c4250842 0x27e424e882d15d6 0x1d3449885311412))))) (q (q (q (q (w 0x315e1cf8c30925f 0x1d443da81771991 0x164c2b0877f1492 0x1bcc49386d71412) (w 0x33942d3892f0dd2 0x108420d86770046 0x7e438a8671084a 0x32341bc4177930e)) (q (w 0x1d2a1bcc2311492 0x40c06e8a4d02ee 0x30ec13540dd9ab6 0x5de0868ca48207) (w 0x3743a5c2e71345 0x32346bb40dd930e 0x372497c2311492 0x1ecc3b840dd853e))) (q (q (w 0x205445a4d4b8ea2 0x356637e8748916b 0x19c433b870f0efd 0x35de082813e9acf) (w 0x20ca6bcc11f09bd 0x3626bec0fb0216 0x1d441404d8d8046 0x2922140c30f191a)) (q (w 0x12fc436854f0f0e 0x127414082cd01ce 0x291450c89270dfe 0x1cec3a186f3149a) (w 0x19dc36d86e90e7e 0x28c23c3c6710462 0x357451d486d873e 0x3f40a240dd81ba)))) (q (q (q (w 0xbb44de4d5d8252 0x30526cdc0dd1b1f 0x1f3c3e385590ad6 0x331e2538cc69b47) (w 0x15fc38c84a71961 0x31b60868c6c9b4f 0x186a6d6c02503bd 0x4fa11fc23f048a)) (q (w 0x1f44fc4db1825a 0x1d0446d4db38a0e 0x292246dc6730cee 0xbac4de4a499ace) (w 0x2e861cf8ba09acf 0x33aa42fc3c910bd 0x2922675c3d1024a 0x359a524c54f0abe))) (q (q (w 0x197c52240dd81ba 0x37606e89871b36 0xb2a6cdc12d09e1 0x217a6dbc6db0dd2) (w 0x17da42fca7516fa 0x1dca6ddc55f09fa 0x154c6154dbd8ea2 0x20cc0348c3c9b7f)) (q (w 0x293261ecb9f193a 0x29d45be8825154a 0x292424e881b10ba 0x286450489f90792) (w 0x19dc6e089310a62 0x20963a684fb0c1a 0x18d26e1c333124d 0x2eec4348a570da6)))))) (q (q (q (q (q (w 0x1cb42d3896511d2 0x372e2b389269b8b 0x197c4c383790e95 0x209438a874a86f3) (w 0x261c3238a3b0e72 0x363451286511462 0x32043ba474b8cbe 0x28244d18a491742)) (q (w 0x28ec41289310e2a 0x1c0c4c38cc90c8e 0xe1418786511462 0x29343da875101ba) (w 0x197c6c68a250e96 0x2a24416482586f2 0x28640fc85a706e6 0x29343da88250e7a))) (q (q (w 0x28ec1c183490e96 0x28c44c38cc90c8e 0x363406e8a250ca2 0x17ca1bcc3790cbe) (w 0x306c1f9474b8b4e 0x4242cb48258c32 0x261a524c4cd1bbe 0xde46b34a898cbe)) (q (w 0x300c40d43799512 0x15e02b83e89513 0x7ba5d0c39f0981 0x157c5cd41ef8072) (w 0x187c6da86189807 0xccc6e58ba69837 0x33261bc8a45061e 0x359e2d586950f2d)))) (q (q (q (w 0x36d60eb83a70c3d 0x18b26e5c4a50f9d 0x37365188b050e3e 0x19cc33b87410f51) (w 0x37661ce83f29b9f 0x37326edc55d0bf9 0xa044934dcd8732 0x127460542818666)) (q (w 0x12742808c0a9bbb 0x3740704c0b8df6 0x28243c3863e81c3 0x13ec296852707ce) (w 0x19cc6be82050286 0x81633a84210462 0x1e1c09f8051009d 0x13ec2938a091ad2))) (q (q (w 0xde452286750ce6 0x43c6b48a08809f 0x18fa6b4c379148a 0x1e1c10283e70432) (w 0x19d42108673009e 0x14b427d813f09b2 0x35a40a185271412 0x47c1d087d2809f)) (q (w 0xf2443e83f9024a 0x302c209804f1476 0x17c4fc8a09093a 0x4fc27d852d0a4e) (w 0x29144ee86670286 0x35a453e8aef06f2 0x81601884ce809f 0x50c0a3806d1af9))))) (q (q (q (q (w 0xde46c78a448433 0xb241408a0887cf 0x20cc03a81e5194a 0x16c402781270256) (w 0x2524531879908ba 0x2a645fd8cb901c2 0x23144678a7d14ea 0x27e42838749118e)) (q (w 0x1c941188d69039a 0xde452287b30df6 0x20ca027c92f0ea2 0x2e7c0978d7d1a82) (w 0x13c50c851d0432 0x29141dd8d8d07ce 0x28ea027ca2506f2 0x1bec6c28caf0e7e))) (q (q (w 0x3862b68379148a 0x19c433985ff0d79 0x259c582428181ba 0x1cfc1678a3b03a2) (w 0xa043d386db0dd2 0x28246c680e101ce 0x19dc296852713f2 0x24bc11982310ce6)) (q (w 0x2d244a481230706 0x3741c28333124e 0x1bdc3d1860481c3 0xb1c16084b30b32) (w 0x106c33b80fb021e 0xe3a140c675084a 0x12742b6860b08ee 0x28c45048599073e)))) (q (q (q (w 0x36cc05f89f9179e 0x4d402f8d8d039a 0xa0439181430292 0xe14199892701c2) (w 0x1d9c37d8b490706 0x109420d83e7125e 0x28941bc8a4501ba 0xeec26c804f149a)) (q (w 0x2912070c379148a 0x2862140c37905d2 0x13c52680e111b6 0xa044d1404f944a) (w 0x278c6648c8281c3 0x13c1bc8a4501ba 0x41c0e74281925e 0x268c14089bc8583))) (q (q (w 0x291428282e905da 0x13c52685a706f2 0x88c32582068503 0xe3e1bc8cfc858f) (w 0x132a259c0dd1691 0x282425989490246 0x24bc1c7898705aa 0x13c2f489a307ce)) (q (w 0xba41408379148a 0x33aa140c379148a 0x370c1bd438f83fa 0x12ce02780dd0382) (w 0x19cc25988d30bf5 0x12ce02780dd0ce2 0x2932265c7bf125d 0xde452287b91b9e))))))) (q (q (q (q (q (q (w 0xde46ad45ff809e 0x300c6e680f48f0f 0xdec2908c8d13f2 0x221c2598907187a) (w 0x12ce3a488c7119e 0x88a3d1c5211c4d 0x142c25948db80ea 0x1e1c16a8a090dfe)) (q (w 0x8cc11885ff0e56 0x291406e86750ce2 0x286402785e906f2 0x50a259c3e70502) (w 0x70461245ff8a42 0x43c0838a09124e 0x148461e89070bfe 0x19c60278379148a))) (q (q (w 0x13c1bc84cb1489 0x15846198b048997 0x41c09e89270446 0x374119823101ce) (w 0x21b41fe4675809e 0x241c419847f017e 0x17c03a807900da 0x13c1bc8a450a16)) (q (w 0x211c0e0890690db 0x19d44938099184a 0x4fc08581071afa 0x19c44fc821910da) (w 0x291406e841b045a 0x28241408a1906f2 0x132c02785e905aa 0x52427587a68ce3)))) (q (q (q (w 0x35f4419874100ea 0x4b4097812906de 0x2bbc5fd88870ce2 0x142c3a488c7119e) (w 0x1e1c16a8a090dfe 0x19dc259872b0996 0x291411982310ce6 0x286402785e906f2)) (q (w 0x29141dd83e70502 0x744111423186f2 0x19540fa44b383ee 0x2fec443867089d7) (w 0xf9c46388cf15de 0x1bfc2858b950f0e 0x29143c382d51412 0x132c02785e906f2))) (q (q (w 0x360c164467187ce 0x4bc0948d7d1066 0xa0450c83790ce2 0x22da118c231061e) (w 0x8c41dd46718a42 0x2bb2118c379148a 0x386c4364673873e 0x132c083813f0e56)) (q (w 0xde4522850b0dfe 0xf9c33889f9009e 0xeec1408a190f0e 0x23c21ddc379148a) (w 0x34ec02a8847035e 0x19c410c89f90cea 0x286406e89dd0cce 0x1e1c118859d0502))))) (q (q (q (q (w 0x249c2b080e7097a 0x1cac3a488c715de 0xde4522850b0dfe 0x1041f384cb009e) (w 0x106c08580991afa 0x8cc07d816d045a 0x4fa02ac3bb084a 0x1542ff89f910da)) (q (w 0x1cac3a488cf17f6 0x1bfc1408a190996 0xf9c1bc8a450a16 0x156070804f0f0e) (w 0x108463687a307d1 0x13c42798743049e 0x15450484a70a2e 0x16741408a190f0e))) (q (q (w 0x167467340558462 0x108409781291066 0x25242d784250836 0x154096804f0462) (w 0x34e2027c2811432 0x4943e94055808e 0x3861a0830681bb 0x8661d282610975)) (q (w 0x2712116c67d0ee5 0x1ecc6cc4231866a 0xe0419b82148467 0x1d446ee8412842b) (w 0x8b2127c5b10b6e 0x209c49a422d8632 0x3192130caff1386 0x343a140c1070666)))) (q (q (q (w 0x24aa183c3a1078a 0x2fb41bf43198502 0x15ac68743798f06 0x2bfa1c0c0f10ab2) (w 0x181c302847707fa 0xe6c20943a5936a 0xd5e3ac83568777 0x1e6c22d87570825)) (q (w 0x1ecc4e043e78f3a 0xbe43cd441b8f76 0x1f8430744218eb2 0x26d2212c3c50792) (w 0xeec25d426184c2 0x206c33683808777 0x2b5451444cb873e 0x132a2ffca2b1336))) (q (q (w 0x26da265c49d078a 0x269a307c9c1049a 0x199e4d4899d049a 0x12ec26d802700a9) (w 0x231c4628aef14ea 0x1ca437f8749112a 0x1560298501093a 0xc1e1cd83cb060d)) (q (w 0x1382338c52d1945 0x3ac1c04675823e 0x1cfc3538bc68703 0x2b5455e89b9179a) (w 0xdfa33bc04f0e36 0x2f1a3c3c04f190e 0x267a413c73f0d3a 0x29aa320c99d0c82)))))) (q (q (q (q (q (w 0x13c11a4833809e 0x211e02788fc846b 0x2d4a436c04f155d 0x13c5fe48fd809e) (w 0xcbe027832e920f 0x305a195c04f0655 0x13c6474927809e 0x25260278cdc925f)) (q (w 0x2d7a3b1c04f0ec5 0x13c4244987809e 0x239602788e49093 0x276a4d1c04f1799) (w 0x13c62e49bd809e 0x3e027800e938b 0x319a4edc04f18c1 0x13c63d49dd809e))) (q (q (w 0x4e027801293f3 0x264a00ac04f0029 0x13c5ed4993809e 0x1b5602786d49413) (w 0x35b250cc04f169d 0x13c6494a25809e 0x28ee0278d6a9463 0x1aaa522c04f190d)) (q (w 0x13c66f46ab809e 0x29ae0278d7a949b 0x35fa557c04f15f5 0x13c6a34aed809e) (w 0x2c160278bac95f7 0x27525a7c04f1955 0x13c49b49d5809e 0x274602789d0926f)))) (q (q (q (w 0x2f8a238c04f08e1 0x13c4144b53809e 0x291c3df8cfe809f 0x157c3df82909053) (w 0x49c44642918dfe 0xe0c138892696bf 0x9c652287ad0f0e 0x4fc57f811b10f9)) (q (w 0xfec57f47878292 0x291609f814300be 0x1bca5d6c00f1179 0x19c46044bcd8e3e) (w 0x26d4140892097b7 0x89c1914be39336 0x2fb6199837e8647 0x22222ffc5ff1369))) (q (q (w 0xd9c5f64bfd81f6 0x27044a6892b17db 0x305e1998b129817 0xa7c5a482e91265) (w 0x3176577881a987b 0x362630ce251265 0x2abc61ec2ef187a 0xbbc330897298cb)) (q (w 0x31b6174898e98cf 0x12741488c6717e1 0x270430a85010e52 0x116422983f28523) (w 0x1a7462289b898cf 0x1ba43f54c7b8d26 0xb2419e87a70db6 0xdac1b4823503c2))))) (q (q (q (q (w 0x21745be8c7b0f5a 0x12740e689af1036 0xbbc4b985010e52 0x16740738c6d067b) (w 0x26e23f5c935136a 0x88c32581f7105a 0x3ec085888900da 0xa5c4c7833d03c2)) (q (w 0xdac1b4823505d2 0x19c44d78c7b0f5a 0x1fac25f885d16fa 0x25cc49a8291136a) (w 0x1ca437f849d18ca 0xa462ce82ef0a02 0x21223f5c2e91351 0x2634632c29f17d6))) (q (q (w 0x253c4e187eb05de 0xcc441942918522 0x321e1c1838518f7 0x249c647c83306fd) (w 0x321e6438289052a 0xcdc4194c9391e6 0xa7c651c383070a 0x266a65cc9211957)) (q (w 0x2b0443e4cc985d2 0x267c25d812319bb 0x1bfc24e8bdb132a 0x185432582e90a02) (w 0x337e17488bc97b7 0x1674664867117b5 0xa4464988f30b52 0x21f43258a4097b7)))) (q (q (q (w 0x206c42e812314ea 0x140424e81cd13fe 0x88a649c2ef131a 0xe0c49382c304e6) (w 0x223c036829f1626 0x263464980fb0216 0x28ac3f58c9385de 0x2f6e14885a917b6)) (q (w 0x206c673c661135d 0x33f632589b899d7 0x33fe4d78123195e 0x29d4091887d19f9) (w 0x7344d78ceb10ba 0x26d44b98501093a 0x19c467f4d3b85de 0x25cc37f8d3b01ce))) (q (q (w 0x16a45ed89b505de 0x2eb2148c59d0522 0x33fe00a8bdb8026 0xdfc1c282951065) (w 0x1ba423987a89a77 0x6c40d9830d0256 0xa5449b8bf902b2 0xd9c1bd8289053a)) (q (w 0x11ce32a899c861b 0x11ca6a3c655146d 0x351c1748d5b990e 0x16fa6b4c29111e6) (w 0x14e636685391a46 0x25cc691c655136d 0xbbc1488d691ad7 0x21b449b837a8523)))))))) (q (q (q (q (q (q (q (w 0x23f415689369ad3 0x1c6c19a82c9059a 0x34ec194893691fb 0x2d026b6c9331692) (w 0x30f46bdc33515da 0x3c00a8876987b 0x20cc49b838290ef 0x35f669d83390652)) (q (w 0x26326bfc29111e6 0x1faa6c1c2ef01c6 0xbbc6bf898d01c6 0x36844de4d7f8522) (w 0x227e1b5889e9b0b 0x1ba41668d8f9346 0x1c6c3ad833f1b0a 0x39c63689c31b67))) (q (q (w 0x26dc306861a9b87 0x36dc680867903a2 0x363c38d875b1602 0xcfc3b18d851372) (w 0x218c44c82e9131e 0x1bfc24e8dc3097e 0x24d44e1875b0a02 0x37361b582349b87)) (q (w 0xa442ce85a91b85 0xab41b64dcf9afe 0x38dc4de4de18dd2 0xb243748de103c2) (w 0x26da6f1c71b059a 0x79c08d8de592ce 0xb3c4dc81b503a2 0x1eb4374873f04fa)))) (q (q (q (w 0x379e38d836b18ea 0x7440f38de51371 0xdb409182cf0e7e 0x268c6f389351bc2) (w 0x7344d78de3065a 0xbbc4b9859d0e36 0x379663680e7136a 0x4ac05789cd0369)) (q (w 0x18843388bf0815f 0xb2c0e881e7136e 0x332c44480af1bc2 0x160c07d810b0cf2) (w 0x1e0c6f18b010ae6 0x1c6c17789730dfe 0x9824e6c75b171e 0x49c657816d0ae6))) (q (q (w 0x26e40da81b30236 0x31d43d6873f04fa 0x26d44e1819706d6 0x120c2b9801284c3) (w 0x35430486051112 0x2bfc03e848d1bd2 0x13844dc83c9135e 0x24d41b681230e7e)) (q (w 0x273419689a304c2 0x25cc2ce8729171e 0x29d44da875b05de 0x12fc431889910ba) (w 0x35fc4e18dcf1bca 0x127428086ff0522 0x1ec2130cd7f18da 0x9f637782ad1662))))) (q (q (q (q (w 0x1382130c2ed04c1 0x183430f42918796 0x37841b58c748907 0x193c16789a30dd2) (w 0x230a246c1e70e36 0x49414848c386d6 0x273617689c08523 0x4ac4468a610666)) (q (w 0x262c49581cf024e 0x39c3a384d9129a 0x2b546a489149663 0x2cc46bfc2ed171f) (w 0x17a42a782ef096a 0x9842b0855f0b52 0x9bc541802a9663 0x2241b580b10366))) (q (q (w 0x298401f832b0312 0x4ac446807503ca 0x24ac08381cf024e 0xe646bf894d1316) (w 0x231c577849d0982 0x1d1c2ce85e90abe 0x1bfc3a484b509b2 0x14042a785a90bda)) (q (w 0xbbc13085610e52 0xfe6c78ad28057 0x302a015cb310055 0x7344fe40b1971e) (w 0x2c20c4c98b1452 0x16fc2b480b185da 0x14c13085370a9e 0xccc18641b38056)))) (q (q (q (w 0x9be4bf8941136a 0x24ea186c27112e5 0x348a2f6c9af17da 0x1db455780250c42) (w 0x233c2708749197e 0x210c5fd8a7114ea 0x1ca425c83f3108a 0x41c18681cd0bda)) (q (w 0x1bfc28082ef04de 0xccc5a74a83893a 0x2912099c1070266 0x29d45fd84e10236) (w 0x3262522c8c5119e 0x4cc32a8bf117b2 0xc340e685ed1506 0x140424e810704de))) (q (q (w 0x2452137c2ef0a9e 0xbbc1378911190e 0xc360e7897e84df 0x11642ce82ed04dd) (w 0x153c0d980b108a6 0x2c6029802b04c2 0x356a0d9cbb312e5 0x6244e083f3073e)) (q (w 0x14044378c1f05de 0x123455889b684df 0x33841378ad50cee 0xbbc0d9872910de) (w 0x9c613889c084df 0x1e0c49a88c31345 0x9c43ad871b15aa 0x127413784e10236)))))) (q (q (q (q (q (w 0x2702137c5010e52 0x4ac4614271990e 0x1e0c49a88891346 0x9c43ad871b15aa) (w 0x6cc13780fb0216 0x114c22e82ed05de 0x15b42b585bf08b2 0x14dc2a7859d0162)) (q (w 0x2c6029802b04c2 0x32e40d9c2ed1369 0x17fa137c2ef12fe 0x153c137856d05da) (w 0x2452137c02b04c2 0x19145f8427185da 0x228c02c888888bb 0x121c34e87fb019e))) (q (q (w 0x6c09f87c71986 0x117426083a500be 0xf2c1e489b90e7e 0x29145778bfb0786) (w 0x127426c88c7119e 0x14c28087290dfe 0x7343038477135e 0x209202cc133020e)) (q (w 0x18444dc83c90c1a 0x26dc5f88ccb0ec2 0x1db432a8cc3090e 0x181c23b80590e92) (w 0x140439486ff135e 0x7342a781330ada 0xac47982ed020e 0x2c4137859d032e)))) (q (q (q (w 0x321c138405984c2 0x9842b688f300b2 0x9c6136834280b3 0x259c4d78aff159d) (w 0x123416789b703a2 0x88a1a1c71b0cee 0x2702138cccb04e2 0x245229bc1331a92)) (q (w 0x14de29b892b15aa 0x9c22f6c54f05da 0x59c44480bb03fe 0x42c161813d0dce) (w 0x268c1a1836d01f6 0x181c302843f065a 0x1c6c3bf8abd1bc2 0xbb464389c10eb6))) (q (q (w 0x48c47985ed02e2 0x2c40cb826f00b2 0xac130854f0b3a 0x78414b82228057) (w 0x1f4296814480b3 0x2ee176898e8163 0x59e17789711956 0xac130856d1226)) (q (w 0x9c605480c284df 0x269c1768d7d131d 0xac177897104de 0x9be5778bfe8057) (w 0x8d21a1c2f11369 0x8d221fc28d052e 0x6540c8808d02b2 0x22dc4d7408d865e))))) (q (q (q (q (w 0xba401545ed95fe 0x270c09987ea8057 0x9842b6892d0a9e 0x382099c2ed0056) (w 0x1c6c1a08dd30dde 0x17fe07189c284c3 0x294c177898d05da 0xac3f5802b0266)) (q (w 0x27640e180548057 0x140437f849d097e 0x54420940558f8a 0x20961f68ce68267) (w 0x73a451c46b0f4d 0x136425a8a9101ce 0x178a45bc5e90e8e 0x291663a8c2708de))) (q (q (w 0x22da541c57b1995 0x2b8245bc8950236 0x35f43df86550cc2 0x299c4358aef0976) (w 0x140439486ff093a 0x389445c4acf916e 0x2b3c0918c3d0f7e 0x321c4d34acf916e)) (q (w 0x2b3c2af82e91afa 0x17ca567c8f30056 0x221c25d84db104a 0x23144678aef14ea) (w 0x1bfc24e8749118e 0x2fc2412c5010e52 0x12ec57fc6550cc2 0x1274533886b15de)))) (q (q (q (w 0x2cc628087290dfe 0x332a5d9c2c11229 0x370c5ecc5d70bbe 0x48c4128d3d126a) (w 0x23cc567802b1662 0x10fc35186bc9663 0x1e0421e832d1346 0x1c6c3ad86870efe)) (q (w 0x209469e8b3117db 0x31b4567802b11e6 0x2e3c6364825959e 0x153c2af85611382) (w 0x1202412cacf104a 0x10ac22883ed10b6 0x12ec02a81c5000e 0x14c4ec8a910be6))) (q (q (w 0x233c44388c715de 0x231453a84db008e 0x1ca428086ff0e92 0x1e3e28895093a) (w 0x262c49582c1134d 0x25c202ac11b09b2 0x267a215c9111a92 0x187c30684518c96)) (q (w 0x14c25c87c7004a 0x13043308c088903 0x29c4333824d0902 0x47c24e84db008e) (w 0x17a402a842b1a92 0x29d42af85610e8e 0xbbc4638aef118a 0x1bfc3a480070a9e))))))) (q (q (q (q (q (q (w 0xac3e288950e52 0x120625a8501104a 0x3c00a8013002d 0x2fb401f85d70bbe) (w 0x10ac2408913121e 0x1d1c25a812300aa 0x1f1444a85e905de 0x1c2b0855f0a9e)) (q (w 0x2094178802b104a 0x15667589b6800f 0x734215c65517e1 0x195402a4481936a) (w 0x18b43468cca80ab 0x12341e085cd0b86 0x1521e0c71b03ce 0x299c4358aef190e))) (q (q (w 0x12e62808729093a 0x12ec26d845d1015 0x231c4628aef14ea 0x140439486ff093a) (w 0xcf44db466787d6 0x1d40368889017e 0x26f219ec5d1027e 0x26e439f820300b2)) (q (w 0x1b453a84db0792 0x42c25f888910ba 0x230c19e80e701f6 0x26d449a85d10bda) (w 0x12e408d8123155e 0x140439486ff093a 0x1cfc3538c2680b3 0x67c4dc83490407)))) (q (q (q (w 0x130430c81790c1a 0x33f20bcc56d1382 0x1bfc30c833d8c1a 0x12063b684811a46) (w 0xf061cc83c117e1 0x183449a85d10ced 0x1dfc33c861902f2 0x1d6c38d87831346)) (q (w 0x5e6260817d0a9e 0x1a342e685c31995 0xf040bc89b7091a 0x14dc3ad871b0efe) (w 0x12740e684811382 0x321c4da854f0dfe 0x2bbc43987ff112a 0x1ca4533886b14e2))) (q (q (w 0xa3411141798a02 0xf064d182c303fe 0x27043ad871b0f06 0x2454444856d00da) (w 0x5e408380fb0216 0x1c02c8c870a9e 0x55c4e841798056 0x136c26589150903)) (q (w 0x2bbc5388a751932 0x2fc41d288451086 0x1b444480bf136e 0x127409f805f00ea) (w 0x14c28087290dfe 0x1e0a1d2c5ed07d6 0x27043ad871b1346 0xe9408389150ada))))) (q (q (q (q (w 0x49449a85d11186 0x5e408d8123023e 0x1642a78c87136a 0x166015800711e6) (w 0x185425d81cd1811 0x2ce42398aef01ce 0x31844ef812310d6 0x32ac4d389130ada)) (q (w 0x1644c7899b1afa 0x140437f849d11e6 0xdda003c0070056 0x17446d9405984ba) (w 0xe963a9880e82f3 0x1d403681571179 0x250a246c13f13a2 0x1a25cc93b1036))) (q (q (w 0x21da003c2e905da 0x1efc45b45378026 0x360c52946778abe 0x26340158a2b0cee) (w 0x1c4d489c305de 0x15b46498d468057 0x305c632892d129e 0x17fc52982ef131a)) (q (w 0xbbc4c689a90056 0xbb417480071386 0xae0ac8d68800f 0xa2442441598322) (w 0x25a2ffc92f066e 0x6341bd844b053a 0xae015886d02b2 0xc1c56f863107a9)))) (q (q (q (w 0x11c22d811f05ba 0x130426d87970712 0x155c5778a751532 0x225446388c50ad2) (w 0x1d444f187491522 0x1ca437f849d0f66 0x186a04bc0070a02 0x20bc4a042dd96d6)) (q (w 0x305c4874307861a 0x73463284b90ada 0xb2432781e5060e 0x1d1c24e84d9096a) (w 0x1d244638aef05de 0xc1e39485010dfe 0xccc6788c65121d 0x16ec3d98307061e))) (q (q (w 0x2c7a183c0070b4e 0x1e2c26c80e318ca 0xf56183830d800e 0xe061c087d30775) (w 0x2b7a1ddc0e707a9 0x47c15584e1084a 0x2c5c1d0839f0fa6 0x1b409584c1028e)) (q (w 0x2bbc1278a750082 0x23142b48017121e 0x41c07d810b118e 0x1f9418387491522) (w 0x1bfc24e87b30ea2 0x169c02985010e52 0xeec00385b10b76 0x187a183c8f3061a)))))) (q (q (q (q (q (w 0x7444db8bf1067a 0x4fa186c2c90c9e 0x120219ec06d0256 0x1e1c67e43bb824e) (w 0xcf41dd888900ea 0x33c45d389150a9e 0x12740e6830d061e 0x29c44da89350b3a)) (q (w 0x1d244628a75118e 0x1ecc39485010dfe 0xc3600385a70b76 0x39c08387e51229) (w 0xc3600387b3061a 0xb340f282af1111 0x3ac1c043bb8592 0x1d43c3438181e2))) (q (q (w 0x117405f89b91112 0xa441c084c11932 0x231c4628aef14ea 0x140439486ff093a) (w 0x26d40e689af00a6 0xf5610f82ce8703 0x120609382af027e 0x46c4dc81f707ed)) (q (w 0x79409f864b0446 0x222225cc28d00ea 0x1d243c984b90902 0xeec4d182310702) (w 0x12740e6833d135e 0x16c428087290dfe 0x26d42dd89350b6e 0x270438d80070b4e)))) (q (q (q (w 0x47c43e4481861a 0xe8422e87d31372 0x2bbc53a84130982 0x2a4446388c50ad6) (w 0x1ca437f849d0e92 0x1c2db85b10a02 0x311467e445d87d6 0x2b5a2b4c1e7136e)) (q (w 0x1bbc1568a19087e 0xf0438d85690596 0x10ac260885d16fa 0x17b41f5845d0f1e) (w 0x2224020806d0256 0x41c07d810b122a 0xc344e0848101ce 0x1bfc24e8307126a))) (q (q (w 0x14c47985010e52 0xc1e00385bb0b4e 0x15b4489809302b1 0x214c212881b0a9e) (w 0x22f400c87d30556 0x1bfc08d812709c2 0xa44577833d00a6 0x24e24e87290a02)) (q (w 0x3c42a7848d1225 0x1f3c1d084c10976 0x4fc03a88bd019e 0x1bfc24e82910126) (w 0xcf402985010e52 0x1094429409395de 0x33c42ff891282b3 0x29d460a8093061e))))) (q (q (q (q (w 0x231c462824f1bba 0x1bfc3d987510e92 0x167402985010e52 0x24cc4c785b70b62) (w 0x266c0e689950b76 0xc1c00385a711e6 0xe1414a886c8127 0x24dc424429586fe)) (q (w 0xc3614a83390652 0x47c155815909c1 0x26541d0839f0fa6 0x1b409581470a5a) (w 0x41407c88bd0082 0x377453a89130982 0x23143f28aef049e 0x24c3a480e7118e))) (q (q (w 0xc344d387b30ea2 0xc1c4cd898f1266 0x12742d385bb0b62 0x1c28087290dfe) (w 0x277a049c05311e6 0x1c6c1bc415994ea 0x349454c82c11256 0x153c2b088c50236)) (q (w 0x22dc33b8749112a 0x136425a85e90f72 0x140439486ff0e8e 0x86c1bd424f800e) (w 0xf245dc421b8592 0x33c45d38b170aae 0x99c10d830f0666 0x50c26d823308b6)))) (q (q (q (w 0x377453a8a99027e 0xd2446388c50236 0x1d444f18749112a 0x1ca437f849d0f66) (w 0x93c02980070a02 0x28d210dc8f30126 0x7440f38a3f12ce 0x2232155c2230c96)) (q (w 0x113451a8075017e 0x1e4036890b036e 0x9cc4a688b90556 0x24dc1c188490692) (w 0xcc41928c8d0312 0x86c58983351a4a 0xbbc049824f0e52 0x1b4111418991e6))) (q (q (w 0x223449b821b83fe 0xcd41928c8d0586 0x3ec08580971626 0x24c479818901ce) (w 0x158408d8bb28313 0x26d43dc88b7112a 0x93e3a384d9096a 0xaae3dc8561116d)) (q (w 0x1302183c1231129 0x2bbc1ae80550822 0x299c439886b0ffe 0x140439486ff093a) (w 0x56442e437995fe 0x99c6a7415998a6 0x34ac11987e10792 0x29d454c855709b6))))))))) (q (q (q (q (q (q (q (q (w 0x231c46286671bba 0x1ecc3a889e30e92 0x140439486ff093a 0x93c0e689af00a6) (w 0x62447980070126 0xcf40ac89348783 0x127432783bb17e2 0x56638d85010dfe)) (q (w 0x156419e8d2b0701 0x2314333893514ea 0x1bfc24e8749060e 0xc1e00385010e52) (w 0xb5c4dc83c91819 0xe0625c864b0f22 0x17c57483cb0995 0x49c05f813f136e))) (q (q (w 0x24d419e83811112 0x1304075817d06f2 0x21ac5778a7100aa 0x1ca437f849d14ce) (w 0xf5202ac0530a02 0x1d40368889055e 0x2bfc02a811b027e 0x56411889a3060e)) (q (w 0x26bc1e089c10e36 0x62412785e9039a 0x15600388f30126 0x19844d783c919f9) (w 0x1540738aff15ba 0x15604988f30312 0x266c0e787b90e21 0x5663a384d9096a)))) (q (q (q (w 0x278c1a4822106f5 0xc3409189328313 0x6260c48231934e 0x377413385571771) (w 0x1d444f18233174e 0x34ac54c88c700a6 0x29d426d83c9000e 0x140437f8749118a)) (q (w 0x8c4049849d0e52 0x46c09f8189061e 0x26544c78501112a 0x23cc0498159039a) (w 0x88a0c4c055000e 0x5f4561423189d6 0x11cc30a881b089a 0x48c4ef886b15de))) (q (q (w 0x2e941c189130692 0x269c186829f1266 0x7344ca81890f66 0x1ca437f849d02b2) (w 0x24c02a898f0a02 0x24ca0acc00711e6 0x244c19d8123052a 0x266c3dc82ab112a)) (q (w 0x269c00388f3131e 0x24c0ac80e7012e 0xe7c239400780aa 0x72c260817d932a) (w 0x2ce4435854f15de 0xc34499812314ce 0x39c04b89a7000e 0x24c02a898f02b2))))) (q (q (q (q (w 0x1ca437f849d11e6 0xe846aa40078a02 0x24e133869880ab 0x30ac142823f06ed) (w 0x25e306879d0d2e 0x181a003c2ed000d 0xa7c4834159890e 0xf2453b84da8313)) (q (w 0x1e1748006849f 0x251c1a78c651375 0x29d454c87450f32 0x19bc3948749118a) (w 0x38c52342858cd6 0xa143dd87b31376 0x1c4c285010dfe 0xa1600389a105de))) (q (q (w 0x26ea14ac1070399 0xbbc4c282ed190e 0x1c1428a4b1342 0x15b418f8ccc800f) (w 0xba40034285942e 0x21f4575882c800f 0x9be137881a8557 0x99c183c2450645)) (q (w 0x1dd43b882f90647 0x1d442af8a631b32 0x37242b08af086f3 0xc6c6094381893a) (w 0x210456143a18ea2 0xaac51e43bb933a 0xa3411181f70402 0x79453080750656)))) (q (q (q (w 0x46c093812b16c2 0x15b454488368403 0x80449443c18636 0x252c24e89fb0782) (w 0xa54208c0071a26 0xe8407381cc884b 0x127420884251252 0x4ac5b04411800e)) (q (w 0x31944df4425824e 0xde2208c4110857 0x23b43ba814b02f6 0x9044358be914fa) (w 0x169c2af8a6514ce 0xaa1bcc751093a 0xae1998a61168a 0x46c1bc8411144d))) (q (q (w 0x344c4a584d90276 0x1b841ea4379800e 0x2d84157815701ca 0x41c19e813f00ea) (w 0x1c689894b067b 0x3724513441186f2 0x27ec46f80b1110e 0xe841e0877501ce)) (q (w 0x1044494831b0ada 0xde43a88007093a 0x1c689894b0856 0x80610089fa8163) (w 0x21bc1118c1f1c1d 0xaac43e81d103ee 0x192c51e83c912ce 0xe7c003849d051a)))))) (q (q (q (q (q (w 0x28f21d0c32b06f3 0x7444b383c18c96 0xb2400389fb0236 0x27ec08d81070742) (w 0x2fe447d4411800e 0xa54208442b846a 0xde40ae82348823 0xb2437081e10faa)) (q (w 0x48c15783a11ba6 0x1d4036894b16c2 0x1c083813f067a 0x104414a800713f6) (w 0x16a4100894a82bb 0x4ec24e811b14ce 0xe7c6c3886b09b2 0x8062af800713f6))) (q (q (w 0x299a14ac1c518a1 0xb0219ec1230b52 0x289c26c84b50402 0x2abc4df4201800e) (w 0x80633082008743 0x3fc0ab8bef0599 0x57410040ff855e 0x11643a985be82bb)) (q (w 0x237c2708a670eea 0x361c432867b10d6 0x12741cf881b1896 0x2adc6f484248403) (w 0x804208c9fb0bd2 0x17a42b680070236 0x2fca100c1970636 0x184451e83c90a72)))) (q (q (q (w 0x228446f87750e9e 0x361c432867b10d6 0x12741cf881b1896 0x29442e881970bd2) (w 0x23344fd445d800e 0x15b4003820108ba 0x21f41e042018636 0xe7c6c3886b08bb)) (q (w 0x27ea240c007093a 0x48c240848d8cc2 0x24a42b682011296 0x321c4df4201800e) (w 0x136409d80530402 0x1c0ae80b114a2 0xd2c02c8a3c8403 0x341c2cf8b2f0c96))) (q (q (w 0x228446f8d1f19c6 0x19ec41a88451106 0x312c6c388650cfa 0x1c24e839f1036) (w 0x123418d81c30ada 0x4ec4948201144e 0x1c0ae805309b2 0x1c0588a510742)) (q (w 0x27ec20888cc80b3 0x259c25982aa8163 0xa3424e864b147a 0xabc07d83d482bb) (w 0x80603a806d16c2 0x5764fd89a302ba 0x25dc0acc5cf02b1 0x1e0c3c2875d0d0e))))) (q (q (q (q (w 0x153c1a5c1cb02ba 0x293c5558007144e 0x2b5c5b043a1800e 0x4fc07d810b0586) (w 0x268c14682010587 0x25da100ca4f1556 0x1e0c3c2875d0d0e 0x293c55581590402)) (q (w 0x153c1d0811b02b3 0x1172100c007144e 0x27ec40d885d14ea 0x160c4bb85cf0ce2) (w 0xe8624e834b0ae6 0x1a9435e43d5800e 0x268c3be828d0823 0x42c0578b6088bb))) (q (q (w 0x117440880af81f6 0x160c4bb85cf090e 0x293c13081590ae6 0x22641ea811b04c3) (w 0x2c41cf881b10c6 0x289c5278aab093a 0x1092058c201000e 0x8061a082c114c2)) (q (w 0x39c51e8caf0919 0x16746d986110583 0x9042d38a510eb6 0x8044948561093a) (w 0x70c25a84d90bd2 0x13642f482011252 0x2d821eac007096a 0x3ec085848180da)))) (q (q (q (w 0x25da0e7c1cf0586 0xa340e742c38bae 0x12d426c85e91346 0x8641f341cf800e) (w 0x1b343e98aef14e2 0x2fdc3cd80f11106 0x372464f85a71a22 0x158424e834f0702)) (q (w 0x183416e43818386 0x39c51e81d1097e 0x36146f186111b6e 0x2c042c986790bae) (w 0xcfc5f681cf15a6 0x46c2b08371093a 0x4941c08a510eb6 0x80449483d5023e))) (q (q (w 0x1c25a84d90bd2 0x15845ab8928839f 0x73c05842018a9e 0x2aac26c813b00a6) (w 0x572058c007149e 0x2ef4108415d8cc2 0x1e0c528874f0b76 0x12320e7c15d157a)) (q (w 0xb02108c007089a 0x16ec5288de3104e 0x121c22e82110b3a 0x160c49489770372) (w 0x73c2a785870ae6 0xd340918371000e 0x127466e881a839f 0x4ec0e78a268423))))))) (q (q (q (q (q (q (w 0x252c5278aab09b2 0x25a0e7c0070162 0x54c34c8d091742 0x29444af835704d2) (w 0xd040df834d15a6 0x1fcc3f088b31252 0x67c356845717ba 0x29c444088ed0342)) (q (w 0x154440687ff15de 0x2fa42a785610aba 0x904439886b14ea 0x73c2d481bf14ce) (w 0x2c44a58123069a 0x136409d8053093a 0x26fa04bc007149e 0x25c52780b181c6))) (q (q (w 0x28ca02cc00700b2 0x16400380978caa 0x54e1a08cac80b3 0x1232057c0af12ed) (w 0x1c02c81cf89fe 0xb060858d4080b3 0x25a16ec11f00a9 0x16602c80070e12)) (q (w 0xdfa1abca890ee9 0x197c02c438190da 0xa962af82a480b3 0x22321eac06d111d) (w 0xb221f3c07500da 0x2be222bc1070656 0x167c16e44b38a5e 0x295c52d887d07e6)))) (q (q (q (w 0x127439b82910792 0x20445b58c5285bb 0x6c6d144b98e12 0x2fcc1fc881b18ce) (w 0x226c53a8bfb10ca 0x187c08f81251126 0x18341e48b6d12ce 0x132e1cf8709093a)) (q (w 0x3112275c7371be1 0x78411a453995d6 0x154616682c9055a 0x26922acc1271179) (w 0x16400385698cbe 0x15d42c2801480b3 0x161e3e684ba8ad7 0x307c40d8d1f17b9))) (q (q (w 0x21ac43787d315de 0x132c52b824f003a 0x12ea127c737093a 0xa4217fc70905fe) (w 0xa4624e881b1582 0x26f22dfc6a90f61 0x1a2421345cf9ae2 0x183424e826e884f)) (q (w 0x2ffc3b68d8884df 0x1c1424e860d04de 0x29444fd83c1073e 0x28cc33080070f6e) (w 0x9be00387370e3e 0x1bbc0918da11295 0x115c16783790dd2 0x20b21bcc007020e))))) (q (q (q (q (w 0x1da45be885705be 0x8442c3885d10ca 0xde4494856d1036 0xe7c30684cb03a2) (w 0x19543258a33147a 0x1c140298737093a 0x9bc00387b714a2 0x198400389fb00b2)) (q (w 0x25a137c007039e 0x299c4358aef1036 0x29444a585bb0246 0x19844fd8c8718ca) (w 0x24a42b68737093a 0x9bc4df81cf182e 0x153c1d0426f800e 0x574629434b8696))) (q (q (w 0x16ec533886b15de 0x1c2424e834b1296 0x9842a7822486f3 0x46c091894b02b2) (w 0x1274384839f06f2 0x1c5278aab0e6e 0x16743088a3c84c3 0x153c226821106f3)) (q (w 0x252c569834d0372 0x28cc39b834b02ba 0x1d6c07089290caa 0x5e42b980ae82bb) (w 0x48c4a585d102b2 0x2fb4070815d0236 0x28cc1308a510eb6 0x1c5278aab0caa)))) (q (q (q (w 0x289c330800713f6 0x1fec01d40af800e 0x1c0e780ae81c3 0x1c1378a4f0162) (w 0x26fc6438a50815f 0x56600387c30f6a 0x29d4108837914cd 0x57624e881b10ba)) (q (w 0xb720bcc5df0585 0x1d8c51e824f0bde 0x48c08f894b02f2 0x218c53a8c1f02ba) (w 0xe7c40d829110ba 0x1c0298737093a 0x1954519848d09fa 0x1d6c100833f17da))) (q (q (w 0x56452787bd14a2 0x5760038059015e 0x2c2100c53d0b25 0x2bc0ac8a4f02ba) (w 0x16632f8059000e 0x15a2057c39f0b0d 0x2f6a02cc00700b2 0x33fa058c5750ad6)) (q (w 0x9520acc5730b06 0x21f44b3886b15de 0xe7c27f870d093a 0xadc30f415d8c1a) (w 0x2bbc53888530982 0xb9402c424f8e1a 0x9860958b5e84ab 0x9be0958127111d)))))) (q (q (q (q (q (w 0x295a148cc010dbd 0x68c0c842b78a72 0x68e1878c828323 0xb0e0038255137d) (w 0xb7641b8a9b030d 0x1f7415e8617012d 0xa9c433885d15be 0x24a40798a17050a)) (q (w 0xe14187870d0312 0x18cc1e04189853e 0x214c47682e30f42 0x21cc4358be91056) (w 0x16ec153812314ce 0x29443a881891296 0x1c34003849d0416 0x62614f83830692))) (q (q (w 0x15b43258caf1479 0x252c494812301e6 0x1c340c48b491956 0xa920c4c29f000e) (w 0x62424642a58f6a 0x9e41c14189800e 0x293c0c480588697 0x26fa0c4c2c3000e)) (q (w 0x73c0c442c385ca 0x1fda0c4c65f000e 0x11a40a380e700be 0x24bc1c241cf8a5e) (w 0x7600e83f886f3 0xe862b9858312ed 0xc346be8c891295 0x1c0c48255137e)))) (q (q (q (w 0x3cc7108928889b 0x13041cf848c8997 0x299c4358aef0996 0x9544df8d7d0416) (w 0x62402c870d093a 0x8d2226c007089a 0x48c4a5448d8d12 0x9544df830d0983)) (q (w 0x25c0038189089a 0x16a45654189800e 0x49c095888884ab 0x2bbc53882fe889b) (w 0x21f40ae886b0e9e 0x18341cf8733093a 0x93c3a782fe82bb 0x2f1a127caef14e2))) (q (q (w 0x2fcc622859d0d26 0xe7c127886b1142 0x1cdc387849d0c1a 0x384217fc3c90e72) (w 0x574127811b108a 0xf2424e860d073e 0x18341cf824e8997 0x14e62c78a82849f)) (q (w 0x103632f82e70819 0x21ac12782e71b8d 0x1cbc387849d17aa 0x46c0e7424f8792) (w 0x1c3c24e815d073e 0x25fc6e383c90e1a 0x197c206824f05ce 0x197c17387ae82bb))))) (q (q (q (q (w 0xb9c4b9415d82ba 0x1c340ea8b6c839f 0x93e23f813883ab 0x103632386511459) (w 0x1b522b5c68f1065 0x246c5d285758d66 0x161e57c853113fe 0xcec5d286b91589)) (q (w 0x1ce44ff892d0a62 0x161e38787670b0e 0x132c2e8c651146d 0x39c3238a410e66) (w 0x132e38780f30b0e 0x19e42a782251231 0x8961cf8b01157a 0x239441986a70f51))) (q (q (w 0x1d6c19c833b124a 0x1ebc112840c8bdb 0x2e92112c5ed0e1e 0x17be49185ed8d72) (w 0x2c042f7868f191d 0x194449145ef8e1e 0x89417f85ef0676 0x3cc2c3849d0996)) (q (w 0x334c4c642258cbe 0x89419dc73905ff 0x1782112c2b30cbe 0x310455e85930a7a) (w 0x132e3ad870f1602 0xce42f0c8330d55 0x14c44ff84cb0bdf 0x1c3c25a8af90966)))) (q (q (q (w 0xacc19d858702e2 0x29040ea85d08b0f 0x161c24e898d0c8e 0x2c042f684ca83ab) (w 0x1782265c4b30e1e 0x12d426583390e1e 0xcec32f822503aa 0x5760ae82b30cbe)) (q (w 0x1d6c3d4846f18e9 0x57432f81ce83ab 0x73e19a8cd682bb 0x2be4587865113b5) (w 0x2c1c66b42258e8e 0x73c11286e51a02 0x12e20e7c15d0cbe 0x10344cf8225873e))) (q (q (w 0x33845eb433b8c8e 0x21ac4378a71183e 0x30245ea87090c1a 0x12744b8899b133a) (w 0x276c206c3c907d6 0xcee259849d0676 0xb240ec86271649 0x194419d446f8e1e)) (q (w 0x8942378a368677 0x89624e833b1352 0x103419dc647133d 0xcd44d4865108df) (w 0x30c2112c4b3044a 0x12e61f5899d1812 0x2aa2234c11b08d1 0x267c2a784b90c2a)))))))) (q (q (q (q (q (q (w 0x1e243c0878312e2 0x1cec372870f0ece 0x11a415544b9844a 0x194424e899d081a) (w 0x25c44d4899f03f2 0x89439d84b9066a 0x276c23789a8844b 0x267a155c4b30ca2)) (q (w 0x267460489711862 0x153c68083eb160e 0x1cec372870f0f06 0x1c241dd440d8556) (w 0x267c0fc8651133a 0x1cec206833512e2 0x73c11280e70556 0x132a0e7c15d0cbe))) (q (q (w 0x1ce42f784b50e72 0x263a0e7c70f039e 0x5740e782258fde 0x50c0378bfc82bb) (w 0x73e6f4844d028e 0x2c1a02ac38900a9 0x1ccc31a42ab866a 0x38c63189da8713)) (q (w 0x20ca1ddc3350a5e 0x1a24436440d8d12 0x2c02234c78106fa 0x2622237c657081a) (w 0x12e60c484b385ce 0x2692265c15d000e 0x624265858793b6 0x132e30a815d000e)))) (q (q (q (w 0x289a2e8c5611251 0xc2c11a45e18046 0xdfc1c2826d1182 0x132c685430b866a) (w 0x132e0ae8007147a 0x4fa2f6c0771aed 0xc2c4ed45ef80de 0x2b6448445ff81c6)) (q (w 0x18c658989888c4f 0x57426580071485 0x161c52184b88997 0x290c0c489fb0ca6) (w 0x18c225cc00702ba 0x30c22c3c15d05ce 0x18541cf8b470a9e 0xc2c51946318412))) (q (q (w 0x1644c4430b8c62 0x132c2c389a50616 0xc2e0ae8a430972 0x262225ccd8d144d) (w 0xcd45aa84cb8312 0x1c0ae8a430616 0xce441982028617 0x1c4df420391ca)) (q (w 0xbac0aec15d0616 0x161e1498c728617 0x1b8436e81610a99 0x15361b48dcc82c3) (w 0x2d32185c30b01b1 0x94431646318e66 0x189e08d86268c67 0x310231ac5330285))))) (q (q (q (q (w 0x174c64d46578e1e 0x146e39e851a8ccf 0x3572337c5111b4d 0x1c9411946778a2e) (w 0x1a3637d8d4a8467 0x2822347c38d1791 0x1c1c18e46998bba 0x1a9e02987c6863b)) (q (w 0x1b5a354c7331889 0x140c68f46ab8e26 0x1ae60298d388d67 0x359a36ac7091b69) (w 0xcac21546d78e5a 0x84627f82108657 0x3d2215c1bf0c75 0x1c841ff40f58e0a))) (q (q (w 0x18ee397874487ff 0xe3a388c73310bd 0x1ba413e438f8e6e 0xa16383828484fb) (w 0x271a39dc7b51391 0x1efc60147458e66 0x86638482188ec7 0xef210ac3670429)) (q (w 0x11143128cb50cba 0x1dfc29286e7099a 0x1c3c63e86e50afe 0x189647e8de28a4b) (w 0x12323b4c39f192d 0x1d7e3c187850ebe 0x197c185476d865e 0x13fc32e89f08617)))) (q (q (q (w 0x197c1858d8d09fa 0x1e1e3fe89888617 0x624185815d06e2 0x6c20c4c30b1486) (w 0x13f425c478f82b6 0x27ec330830b0312 0x626185818909fe 0xc2e4cd82e712fd)) (q (w 0x12e627e84ff13e1 0x1e4638d832d18b5 0x16fe2ef836b0b7d 0x26521fbc1f907ed) (w 0x2eb23c9c91b01e6 0x17342e18993002a 0x1ec64d185508f5f 0x62428082ed02b9))) (q (q (w 0x140638d87b082bb 0xe422acc12b0ab1 0x12ac61a47b180da 0x15dc2c485368f8f) (w 0x1f5601c84ce8f9b 0x6523f2c9f90191 0x23d2089c0890226 0x25da3f7c5730b06)) (q (w 0x8d23fbc5770b12 0x1d5c29d480b84da 0x30b23abc5b10946 0xca453541018202) (w 0x80e101846e901f 0xe42237c53d11e9 0xee41da8013002a 0x541ca84d4876b)))))) (q (q (q (q (w 0x2046009800f1476 0x2bf44eb845b1a7d 0x29b2412c72f09ba 0x209457e84df04ce) (w 0x1cbc5cb48258e5e 0x29d454c8824904f 0x15dc2c48cfe904b 0xdc01880c4905f)) (q (w 0x128c26f4037877a 0x12946bc48378b62 0x31605280c49083 0xfd2240c0750901) (w 0x3c00a83950722 0x212c465848f0026 0x149c2bf81cb0c16 0x216e17482c2872b))) (q (q (w 0x23921fac3bd07e9 0x217e1c1838504e6 0xb9c43bc6611311 0x2256282850313f6) (w 0xb9c4bc48b78cba 0x225445b865f1173 0x8a40f948958a06 0x1bbc37a8a191876)) (q (w 0x194c16482cd0f22 0x1e4638c82d5066a 0x40e37386e90205 0x21dc4fd87910d09) (w 0x5744d289fb1642 0x225428185050bd2 0x22de3de89a88f23 0x2654460c65f0d55)))) (q (q (q (w 0x22543c888c38cba 0x35f425947918a06 0xdf2161c2c3112b 0x1eb21becb01081a) (w 0x1f342eb8abd1666 0x38a46ce87190a6e 0xa7c1be440d86ce 0x1df446985f486fb)) (q (w 0xd8c2f145378a9e 0xd8e3d685770efa 0xf92161c2e90585 0x1a944fd85370792) (w 0x28f42d387f710ee 0xca4535838287cb 0x8c407e87b08bc7 0x1ec62668cb109a2))) (q (q (w 0x183415b878d10ad 0x126c6f68a330e16 0x13745f487b10dda 0xf9433089fb0792) (w 0xce447285e304e6 0x48c15382b30e32 0x2e9449481bb0412 0x169c51e84b3053e)) (w 0x1e44161820b14a2 0x8262598b131296 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,8120885333),(4,1769950938648330244),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(14,99135164164157825475715077),(17,1843241),(20,124521868339641412000743429),(21,7121258456903845126292),(27,68916446482412814499717262),(29,118760477474949),(31,9408979010358152175775),(36,130868802688602808906743815),(38,999917878961578119),(39,9408979023550479843517),(41,67),(42,262470492295739760873408970758),(43,1035941177416278159),(44,761166616981053492),(46,4665484109443757495728421985124487),(53,7674750854955969683591),(65,126035128835749417312296977),(70,76472675441731484377055377),(73,1648378493358686271),(74,9076798003793396162710),(75,136350784225380),(87,2353026939601072332804643028090953),(88,68010231742057156204273716),(90,67103352923391505353326740),(93,105565196853300),(95,125906229469331),(98,7674561686727914750087),(106,14496718984),(107,9076798002144061571207),(108,1376296),(109,118209647952019),(110,15089828501747421822980),(112,972895180477939845),(113,139101174407337),(118,119311306784854),(122,1032480683002357733374919475260),(127,6936791010669057196179),(128,8117526762517597233299),(129,9113718510239037694120),(136,9002984002601856114836),(137,8117526762517462917253),(138,139102516584605),(142,115457138711705835902189630),(152,968373436358566035),(153,1010191111469124477347149619227),(156,99135164195684672134782993),(157,16644751479),(165,1720444885033271361),(169,139100368961693),(172,9335065932723052249140),(174,16979255381),(175,9224371956933029240979),(176,9039904516195933970589),(179,1148516871563059252),(180,13872528070710259261513),(187,123709353427077),(188,9408956492908697215096),(190,7379508370331184701492),(195,14093884498192760496193),(196,139096274690133),(200,66497967581804913314947220),(201,8117414171977157157004),(205,950370032092782724),(206,7674638263315883761800),(209,106114683756605),(210,999917878962151559),(212,122607224676495),(217,123158188204128),(228,123709958062225),(229,15101296841),(230,123708548391060),(231,7969898768932892041280),(233,123709555400911),(234,1148557009710866622),(236,1121499673456427156),(239,10773132750418941878276),(247,810742502202318997),(248,16980582615),(256,8265145769249046364316),(257,1148557009576845505),(258,8117540287059636330629),(260,2821381865941795805071537372017176219973509173),(261,139654620700759),(262,59489605696771159777096836939048624165),(263,14093884498192089227295),(264,31133566511758590756855830),(266,9408947485158948462749),(267,314474553190408551085539557407),(268,881516070392541703245054754893),(269,792729753027379335),(274,1139547607807819828),(275,1751958533056086060),(278,940873120095352198417305051181),(279,1135011022027219100),(280,54408155911284314405404804),(281,14093884498194371297374),(282,12483674284),(285,114852675792878126175232045),(287,13134604253569890099245),(288,21270041497080665636292930020198055958),(294,140204712960220),(295,99135496273106795925676049),(298,2393611564639857041178473961611284),(302,13208400238163695902767),(303,86441664311034065799340054),(304,1134994527406293116),(305,1648378493358686257),(309,8412674663849934520452),(311,1144001726661034110),(312,6494042131301458346120),(318,9408839381174900383916),(320,8412706195644597207197),(321,7674638255618496987271),(322,309521886043736398337828888605),(325,7674633757517367353480),(328,2596462902913983726155248462970918),(330,871548476862218111511356252177),(333,86321730297989),(338,4686035998007800537161),(341,9335165015762272690344),(344,9076770979996205965462),(349,4686035998007800537141),(352,118759403888773),(353,140204713115701),(355,6494037633200664150150),(356,103366241058964),(360,8302021240249378193558),(362,1008923427472842921),(366,314474553190431071833931915324),(381,126035017979635242799349786),(383,139650057699454),(384,9261364528668149719208),(387,269902967459890680502558244892),(388,123709823844557),(389,123157383282784),(390,139101174309023),(392,114852675792886372512571451),(395,810733703222796349),(396,623990696688986379089479696412),(398,114852675792889671047356461),(401,2251617368972795316747496375877660),(403,103367511432038389325045791),(405,9408654724793481027741),(407,139100905914525),(413,136901278089268),(414,103367511445549738097287199),(415,140204712566957),(417,1008911877768216629),(421,106114684674191),(427,174245343525695836867151463478174633500732),(432,15237474527328661594182),(433,347130055922492080304867793284282065485982),(438,77078356160941473930887326),(441,115457138711705834291388478),(444,106114684666013),(446,9408979022450968199337),(448,106115489955999),(451,8458066897759923964227587458506773),(452,13208364209366475923529),(455,13209409044479354789895),(456,108311694327940),(457,959376134184804486),(458,16980386005),(459,15436906723),(464,9335169517714511872120),(466,126035128804232467466305562),(468,73752887527039391577047172),(469,11953940565911115702276),(471,1071986467646464175),(472,7969952817076222886035),(473,120960574890117),(474,1031444175731146949),(477,1139547610023469237),(478,1026932878649892996),(479,1026937276696404133),(480,136350784225382),(489,5111771402567281864138860839272581),(490,9371707178055021658238),(491,12027736550504854511622),(496,139102651064477),(499,1135000024628928636),(500,1035941177416278150),(506,5132014198391834056808925222207620),(507,255042247670922662602304987158),(511,66498779337646440900370566),(515,1013428677844263047),(518,77078356012306741698224168),(520,1062963875161702575),(521,15053020595190753755202),(523,118758598549652),(525,1135012667871715449),(526,113809252466820),(528,115457138711701986000478267),(529,120406322233476),(530,1116980128896811128),(531,1148557009912037549),(533,314466089676631058707153936406),(534,136903760986196),(536,7748811438194792953577862356205630),(538,120960709206197),(540,959366238378991749),(543,12483698857),(545,5111771402567281864138860839272596),(550,864778549764063296),(552,98967388733492),(555,99517480599709),(558,76472712488368409553576105),(564,76473782561646574644363423),(567,8228243268954167541844),(568,869298093988085919),(569,98967388717108),(574,1144052852475240513),(576,1116985626119446648),(577,13134604254669603110948),(582,139104127238318),(601,136350717116469),(603,118760745910407),(604,1008916273667170389),(606,12544200349672429617172),(608,1116979577060253719),(609,117110136520868),(610,21270000932260853722454807573319385108),(611,871548476862218111512295505951),(613,74957828512114643976233000),(615,990910679573102740),(619,9335115471769868869780),(622,12617996333166656798742),(625,108313439240333),(627,1967626492090138552565161053650966),(629,316941969902780279295687516189),(630,871548476862218111512295497757),(632,999917878962077846),(635,1013428127551529110),(640,1139510223205376148),(653,139104932864215),(655,1148553159809392795),(658,139104932864213),(667,58491163853492281105421435150046789664),(668,9335047910077265846336),(669,126941712488478997090025498),(674,9076798003793396162695),(676,2596462899286431431994423353262112),(677,117111478624404),(678,140200551743647),(680,9002857884217687482516),(684,810735354235617332),(692,98967388880948),(693,1148557008569901247),(698,140204242903217),(707,936844940431990920),(714,1135030266232471708),(717,129755325522001),(720,122408425186410819356295234),(721,871548476862213607912533917727),(726,871548476862200092715202641951),(735,9408965512752537133215),(743,1148553159809269919),(744,9150287688079015387221),(752,136347495694377),(758,110511455912069),(759,110510986133639),(767,16980123829),(775,9408830375071331418176),(776,140204511650014),(777,1135037413527748780),(786,77078356052836390437986452),(787,614085967227608343624353505296),(789,9076770979996407218326),(792,103366958029716727928602697),(793,73753182891143743202107565),(794,74961665921338912623739028),(797,115465033922674080715825183),(798,2596448045819348727845869540999199),(800,98962892423220),(807,1031427680908943508),(811,1148557009912176828),(819,1148538315932745878),(822,1603345246199783492),(823,1139534415213011077),(824,15101313225),(825,107598678045237394344058916),(826,103367511405016791359471635),(827,118211795378312),(831,309521583406480148304010412061),(832,1639378441399271468),(834,136352327729193),(838,14020097521899533074524),(839,32039670540121858879045636),(840,118211795779765),(844,1148557007630278815),(845,1648386740299874350),(851,1918587496001439842308),(852,13208364209366677250121),(853,136903493329064),(854,871548476862200096563560718367),(855,115759370157600644539318332),(857,12101501009351378804804),(859,604183655912882370899107561620),(860,1918587497101152796676),(861,314474553264218049226603929629),(865,38690090785640917651496980),(868,139649252049017),(872,1013430327178879133),(874,13134536697925339521029),(875,115457138711704185628008527),(876,140204712960188),(879,13208400242012121243686),(889,1098984424098644125),(904,124825391341390493196558374),(913,14496727175),(925,2576175540340953888138649257287712),(930,272377942098623962375451623446),(933,871548477969045276132096270416),(938,114852675792886372512530491),(939,15495837029652341907482),(943,1139544860908814510),(945,448172077617814162800781205577),(946,1144052860663316666),(948,102762421305909871135760404),(950,1139544860908699805),(951,309521885785527021147976441885),(955,4990042280206309504225034221305990),(962,139104060407996),(963,136352328122488),(964,135802303979668),(967,8191340761509711290518),(968,1139527810223382615),(969,7379508363184359145493),(970,923334691171475592),(974,14093889002892771967038),(975,1612349146651205673),(977,968384432145875092),(982,140203706269886),(983,9408852910117267865652),(995,64381867651527906635710611),(996,56497301374353818056886856690868830228),(997,14352044320389790793794),(999,1787965337157812228),(1000,1823994134176776196),(1001,1842008532686258180),(1002,8117540287062857785477),(1003,14499618272979467206722),(1004,1032480683002335215376782622780),(1005,76473634987712128990462130),(1006,3547445),(1007,102762273731957281459183645),(1008,14942340130748496445506),(1010,7674714831655569309836),(1011,3350797),(1012,3350799),(1013,139650057355385),(1015,9335065932723455115348),(1016,1121517267924459677),(1017,3350811),(1018,118757189099653),(1019,9335169515514951745656),(1020,3547421),(1021,117658348609669),(1022,16644571177),(1023,3547423),(1026,3219749),(1028,3350821),(1029,105015844151468),(1030,3547457),(1031,139101174472881),(1032,4949472510447885535449209307201684),(1033,1427417853497886287820331148575534319357132822),(1034,1842030525603495980),(1037,102762421323925919114084425),(1040,1026930671908069381),(1041,314474552120375782775898505247),(1042,562167740377441488140241453561688577196036),(1043,7748727258272121426105486132363286),(1044,114857250567402254978785372),(1045,3547447),(1046,13208332683068834390054),(1047,9335047913926496256052),(1048,1026932878649893005),(1049,140200686117036),(1051,103367843581520306378563606),(1052,3252549),(1053,959370086871089300),(1054,3252551),(1056,12618104422856315822099),(1059,4422080338314117699579800034803847),(1060,106114684649631),(1061,123709823844559),(1062,12953452605),(1063,1117019166727536681),(1064,9408965512751597732015),(1065,126035018231867610875183154),(1066,127243944051482240049889330),(1068,9298059812248247607377),(1069,16644571189),(1071,139101174366375),(1072,3449173),(1074,3514709),(1076,3449191),(1078,106115691282591),(1080,255042247670922662602304987167),(1082,6973441285742484226136),(1084,1026900988382969956),(1085,900800198816596040),(1086,103366958002694580072947734),(1087,954843394345042004),(1091,3514721),(1092,864771401797632064),(1094,1134987379439861884),(1095,1143994578694602878),(1096,963850593599782998),(1098,9408979024649990897717),(1099,3449189),(1100,3481957),(1103,140202632143007),(1105,9408965512753544028359),(1106,1098994319703179412),(1109,118757927223431),(1112,1652857348336697348),(1114,33551602663459632861003820),(1115,9371756708302388994100),(1116,109962437656629),(1117,1008886589873487968),(1118,810728206269186100),(1119,657604719426961424),(1120,16711852213),(1121,136903492436020),(1124,38690238458672699331469372),(1130,103366958029716727928528918),(1132,7221379674952900427668552736743492),(1133,792726454291169413),(1137,3137889),(1138,139101174472878),(1144,711654512695975969),(1145,1376377),(1151,7379566923722537549840),(1152,7822288781492372094992),(1155,106114684543133),(1163,8523395679932774531204),(1171,106115557138606),(1175,106115557081245),(1176,16712122581),(1179,106115355779241),(1180,711649014467035166),(1188,12953551007),(1192,1121517267924459668),(1193,1121518367436087446),(1194,140204713124056),(1195,8117535783463230546077),(1196,136354877857879),(1197,1148524020469325969),(1198,8117540287063797440645),(1200,8412688192242479177875),(1201,14020097521897922011165),(1202,14093884498193632993367),(1204,77078356169943726322843768),(1205,126034501646459158531842116),(1206,15385147562958430838861),(1207,15385039469420347007053),(1210,314468809833471633322033012780),(1211,1117012568181407864),(1216,21270224100671354205007912149505785888),(1217,37480722203628425615786021),(1219,105015844151461),(1225,1148541615004549255),(1233,139100905971886),(1238,314474552895283167754157989920),(1250,106115624247441),(1253,954873080286224471),(1254,138551351017593),(1255,125358553636981),(1257,8486403092793753395252),(1258,9335178535359059845294),(1262,140200686092433),(1265,4686036011202409857086),(1266,792726454291046533),(1267,4686036011201940070431),(1268,1148538315999994054),(1269,138553766912117),(1276,106115355779217),(1291,102763306749625409194074141),(1292,1139548157161939118),(1298,4949472509843348838667799039115412),(1304,1148553159809441964),(1314,631425893670441575936614187166),(1316,41875732791398606323322789417916661956),(1318,106115020087441),(1322,954873080286290009),(1323,103366958043230825345597513),(1324,8265105220903373578304),(1326,1008923978503233625),(1327,1013431976714764495),(1329,115457138711705835902058558),(1331,103367511432038939215175702),(1332,118757927297159),(1333,12953534641),(1334,14093889002891698135102),(1335,73752444949314401467441285),(1336,3416421),(1337,9408812373322977894598),(1338,3383639),(1340,255044061096568090692025499656),(1341,1720444885033295903),(1342,3416445),(1343,106692426510490925729022012),(1344,9002984002601856041107),(1346,1148541614803321039),(1347,140203706269907),(1349,959382732328190084),(1350,136903425425480),(1351,1148557009039884501),(1353,9408839395470833500310),(1354,1148536666665402527),(1355,9002984002601855647877),(1356,3383679),(1358,2596462903820604222816333502840863),(1359,16711868597),(1360,4686036011202007195679),(1361,117111478452360),(1362,12618144956902162473030),(1363,7969952822025367494789),(1366,9003002018649834405957),(1367,17114341557),(1368,13208400242012121243718),(1369,136903760969800),(1370,119305065365576),(1371,119305065463880),(1372,977380080823631924),(1373,14130782487742193238104),(1374,1148557009576755388),(1375,139101174407316),(1379,139654687866952),(1380,1121530462130389064),(1382,103065649051646486838444092),(1384,871548476862227118710610714641),(1385,1148557007965880501),(1386,1148557007965921461),(1389,103669669072943054303297556),(1391,124826092412252981700476978),(1392,9298185943824139460677),(1393,119303454752840),(1394,534844504167757660019835174942),(1395,119303454769224),(1398,1148557006153965749),(1399,3416405),(1401,124522938512046053061689376),(1402,977386677893398592),(1403,21270041497080665636292930020198367264),(1404,139104933036248),(1405,8043748802220925706372),(1406,7748727258272121498166378772488214),(1408,1148557009576886460),(1409,990910679573217461),(1410,869299194305134737),(1411,9335165015761937146024),(1412,9408830389920510238877),(1413,81919253839900),(1414,255046176938117856474140295190),(1416,7822288786995836600404),(1417,12953551017),(1418,309517654471344368206515503124),(1420,9335178535359059820653),(1421,2576153250166027710283027342082068),(1422,900801844728102964),(1424,1116974629257904180),(1425,139103590645948),(1427,139104663568468),(1428,21270183535851542438757254739848855581),(1429,139104663273524),(1430,1143996227424780340),(1431,262470492037476332793191841836),(1434,136905574064343),(1435,9002983995448989761608),(1437,1103491867922202676),(1438,1098995419684708499),(1439,2393579378500919497736044788629526),(1440,106115624304809),(1441,968384434159108228),(1444,140200685994143),(1445,871548477969045276132095819807),(1447,869298094323490964),(1448,139104932790487),(1449,981897982156251301),(1450,16644472873),(1451,1139548159443640477),(1452,7896021713497137275014),(1453,16711868629),(1454,2596462903819903255551481781420063),(1456,1116972980930379896),(1457,139102986543292),(1458,139101979771037),(1459,119305065381960),(1460,125355601207437),(1463,3449209),(1464,7969952819276588228755),(1465,1148557009912316094),(1466,1144032512986611838),(1467,140204444647649),(1468,118761685508244),(1469,8302007728899599098006),(1470,3383655),(1471,2941285),(1472,115457138711701986202050622),(1473,9335052421375286984858),(1474,9335065933273479381197),(1475,1819512527466643500),(1476,140204444647640),(1477,118761685319815),(1478,1148541614534819999),(1480,1121513419298078901),(1481,12953567401),(1482,1693423836756607064),(1484,972894631594852533),(1485,3671433088694405910588113621262409),(1486,118207634505758),(1487,118761685688467),(1489,103367622126017478889357334),(1490,139101174366365),(1491,4686036011202275639356),(1492,968391031363379333),(1493,74357940935342691024781490),(1495,7822320306140880773172),(1496,106115624304815),(1498,107598678045244541303857188),(1499,118757793005701),(1500,274854729019115366590001463342),(1501,3449175),(1503,3449161),(1504,2892105),(1505,2596388617443576016460129555972104),(1506,2596388618048038926267444143325192),(1507,1148557009711120606),(1509,316949224416969195148770803741),(1510,1031430429688086685),(1511,7969952816526467080339),(1512,21270183535851542438748247541600976928),(1513,314471832406338143370275766292),(1516,9408843892471847182400),(1519,7707625167042179892444456842395668),(1520,9924825742699498405954),(1521,564568365877355874538238672924),(1522,115759370031484460199510096),(1523,38388006895682650980876319),(1524,3514711),(1525,12953493677),(1528,8412616123095850721344),(1530,21270183535851542438757256940415844384),(1531,2596462895357238023783994054197280),(1533,3514697),(1536,108505815248920068880187454),(1538,125356406153333),(1539,15643410979491829563423),(1540,8412616116498780954676),(1543,2596388617443576016460129421754376),(1544,1783483730447679532),(1546,14610298737421724516418),(1547,106115020169373),(1548,21270000932259644685932203904264806420),(1549,7221260810945512785523048309915652),(1550,316949224343209240451831373846),(1551,3481929),(1552,945894393560854486646461612094),(1553,841834289141892124979080306756),(1554,871548477747684348346891501597),(1555,1148557009711120574),(1556,309521886043794948980335935524),(1557,314470321470415540720478142508),(1559,2596388618048038957796489825615894),(1561,102762421346446116274118676),(1562,63475173286816934754680979),(1563,4204022622071227701916505867201507861409112134),(1564,860283745827127432),(1567,114360551874702),(1568,1148557009576632508),(1569,8117553784115361456276),(1571,871548476862227120910640980041),(1572,9371972933313453039716),(1574,9002984003701568995476),(1575,17114800341),(1578,1026918033095172228),(1579,31133566511758590756855849),(1580,123709958062287),(1582,126034243351507530727178313),(1583,841837009925958029095454613524),(1584,9408708771287342153758),(1585,9335174023512826806453),(1588,1032498818955705305665744052292),(1589,14496743557),(1591,21270041497080665636306441369171525654),(1592,118760745967749),(1595,2150128559605231334346751075393563),(1596,2596448046424512636448182318530592),(1597,1148524020670898357),(1599,136904298913973),(1600,3121509),(1602,2596457949944125916191783693582358),(1603,140200686035113),(1605,954849990944653375),(1608,117111478722729),(1610,954862087519248519),(1614,118759403692165),(1616,102762974748767778006278212),(1617,140200685994141),(1618,123709353525384),(1619,871548477969045275582340005917),(1620,123709958054089),(1621,140200685936797),(1623,287233222348656069942127542292),(1624,9003002018649834406021),(1625,1121490876490883204),(1626,9187469459386929922181),(1627,1098997068482363525),(1629,1148557008100319422),(1630,77078171589914098054824056),(1631,26296571781038489540403204),(1632,9408812373322977894601),(1633,123709957972125),(1634,21270102396309607517783509552932847633),(1635,1139534415213011140),(1636,123157382897760),(1637,981897982156210240),(1639,940873120095352198416701071405),(1640,8302039248048467902494),(1642,106115624198311),(1643,136901277843508),(1644,125356405981225),(1645,7674638254518985359493),(1647,810728206269186169),(1648,3481959),(1650,1008926177124515936),(1651,105564458254400),(1652,9002898420463094104198),(1654,2039848),(1655,1116979029250982008),(1657,138555109113897),(1658,75564874335441879278280861),(1659,115758115495227372037423126),(1660,103366240837765),(1661,1144031963700273247),(1662,105564458500160),(1663,981897982156111924),(1664,139105000005820),(1665,7969961827575153287318),(1666,136353669611561),(1667,114852675792886372512522269),(1670,115457138711704186634248239),(1671,262470492037476332790507159556),(1673,38690312263661193588809759),(1674,37480722203628425615786028),(1675,136905708208309),(1676,37480722203630075017445425),(1677,1040453574143418569),(1678,9076798001594171465878),(1680,13208400238163695689735),(1682,869298644079050780),(1683,13134604257418516668484),(1684,626471413061271037147977580700),(1686,99135496273110094796341256),(1687,123709823836368),(1688,999917878961668231),(1689,549710667369995835210221011076),(1690,13208413752811003355174),(1691,13909241388481083113480),(1693,140200686092457),(1694,1135012667871666273),(1696,118758598410373),(1697,1148557009576493229),(1698,119687567288493311217205314),(1702,2596388618048038926267444009107464),(1704,963886881912594521),(1705,556749474090244277097970156648469169831942),(1707,604183655912936430039030988932),(1708,13872528070710259392600),(1711,9372080983420290474079),(1712,1139548161054310573),(1713,118761551528117),(1714,21270224108098389977810386484313161760),(1717,105559827677224),(1718,77078355922227602391466014),(1719,2941239),(1721,13134608761018009550884),(1722,14093889002893577404478),(1725,1148557006153883817),(1726,140204712665257),(1728,1130537659036631188),(1733,12953550993),(1734,1843368),(1736,73752444949314404689027219),(1737,21270000932261458332952081026183856148),(1738,118211661054084),(1739,21270224100671354684636769964616515616),(1740,115457138711705835902189662),(1741,999917878962077855),(1742,140204712829133),(1743,936844940431990924),(1746,13134644785966536564809),(1748,1067478469435760772),(1749,13208400238163494838351),(1750,10773132750418941878293),(1751,1765480330611507246),(1752,118208171507848),(1753,9408979010355534749844),(1755,135802303979684),(1756,118757189001256),(1757,871548477895258300936702566432),(1758,114852675801898521180602428),(1759,21104030009139818081447655068085469228),(1760,16712106199),(1762,38388006954235494054682697),(1765,14647106653327127003140),(1768,62871669684270893469147278),(1770,1013431976446255305),(1771,8117540287063193264261),(1772,99135643847063234497028166),(1773,871548476862200095464049188896),(1775,9187451443338951557268),(1776,77078356052838589461323934),(1780,118760746164357),(1781,9335065929974743072916),(1782,139105000005852),(1783,549711876332749477534313398420),(1787,1013430876733325493),(1790,140202162692255),(1794,114852638899398225093468189),(1795,139104933036245),(1796,92918800089233),(1798,1031423831812767891),(1806,8523368657784919343254),(1809,1139540462862344349),(1812,140201625632927),(1814,118760477458565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82415bc30d0965 0xf9632584b28413 0x8222f1cb551311 0x26fa104c2e907ca) (w 0x270a385ca510f7a 0x1c2e38587c50f72 0x1c42104c2c30412 0xba444a42c383f2)) (q (w 0xe8c03180288f1b 0x2140ed80a301de 0x104c63b87e90fa6 0x3762014c151029a) (w 0x25c014806388f6 0x290c4f08c210d2a 0x338460f8a7504b6 0x67c5f488ed10de))) (q (q (w 0x137443987ff0342 0x24a40dd85a70792 0xb8c0fe829f174a 0x48c26e88731056) (w 0x169c47282a706ba 0xe140ae8ab50792 0xa64a584b3053e 0x294401483e51479)) (q (w 0x1e3417482b70416 0x22c2014c2090f22 0xa442d40858746 0x26c16b81a08053) (w 0x7dc439827f0ffe 0x48c1e48b0d09ba 0xbbc6be8970812f 0xdf44b8409b866a)))) (q (q (q (w 0x28e38c809b05de 0x29140518d7b160d 0x15dc3ad8d011066 0x26c5808689157a) (w 0x26e38c84d90bd2 0x17a416a40a38052 0x28c077c9a90d92 0x2c0a051c7b90052)) (q (w 0xd8c04b86e715ea 0x1a8c0ae84d9184e 0x24d41778973051a 0x21430c40979346) (w 0x117c0a686790d36 0x14dc0d0819f151e 0x21cc44088930ffe 0x13743a2836103fa))) (q (q (w 0x6ec2d483c9161a 0xd24673860d0246 0xbbc4b9828d012e 0x16a44d585e90dfa) (w 0x24d408a89150376 0x263c4d186a304b6 0xa341778972810b 0x25e35184d906c6)) (q (w 0x194c53a88d5135d 0x25c13685371102 0x1d9c04289b70c1e 0x24540dd85a90bd2) (w 0x1a8c49a8123022a 0x25ca042c98f1346 0x25e4dc82ef0c96 0xf241b04085810a))))) (q (q (q (q (w 0x186c3308893135e 0x25cc08782c903a2 0x2c0433c82ef0c1a 0x34044db86fd0e32) (w 0x21404b898f0eb6 0x1c2c042c9350b52 0x1f1401487910146 0x175c44f40978f72)) (q (w 0xce41948cff046a 0x28e1b38e29066a 0x33fc6bd82ef0819 0x38a40518abd0aee) (w 0x28e1b387191b3a 0x21b437781e10595 0xcd414f8b4108d2 0x1c6405189a90d92))) (q (q (w 0x82604b87b90052 0x332c136c3691c51 0x227c2bb827f9432 0x1d6c6ce8bd9007e) (w 0x25c104898f0e16 0x75204bc0290f8a 0xcd44b48d01160e 0x8263ad8aed1af6)) (q (w 0x10e426a85291b51 0x2a3c15bc10f1606 0xd8c37386e9049a 0x10fc38c84d9184e) (w 0x26944d186a3065a 0xf2455a8b0286c3 0xd8e26f84dd0936 0x14a415f88db1b51)))) (q (q (q (w 0x43c58184d5056e 0xe741d18d0e856f 0x113c330861d13f6 0x2d844bb81d10082) (w 0x12ac25484c30872 0x5340a882b70dea 0x21ac3ff8a71033e 0x2a3c33c836310e6)) (q (w 0x290c4f0871902ba 0x4ec6ce81151252 0xcb421f812309b2 0x269432a8a330c1a) (w 0x29d446a89fa856f 0x14dc22e8881090a 0x24a40dd85a90fee 0xadc196843f022a))) (q (q (w 0x48c08a89290376 0xd8413986a3069a 0x252c2d489bf0f0e 0xf044d289a30bd2) (w 0x11fc27342b78f0e 0x211c4fd89090792 0xabc5b0806d0cc2 0xb3414681e508c6)) (q (w 0x43c2a882c90c4a 0x24a40dd85a90e32 0x48c19f8d9d022a 0x2b4c2a78969083e) (w 0x1e1c15b83c1134a 0x26944a587910412 0x2afa104c0970052 0x8ac1b742b7821e)))))) (q (q (q (q (q (w 0xadc38542bf8452 0x25c4d2820906c3 0x9b411a42098052 0x5e401f889f0fee) (w 0x25c4d28d9d067e 0x26941b082090052 0x13a014c029012e 0x20ca027c3391066)) (q (w 0x25e39c804f084e 0x82601487391c0d 0x1332136c2e701b1 0x1c643bf8cb51b52) (w 0xd8e535884886c3 0xfea194c3390652 0x17c472877d0b36 0x210c49981471292))) (q (q (w 0x2c34388811b0246 0x1b9c1e481f906c2 0x230c32e833b0dca 0xa43c8852b1c0e) (w 0x8244d485a7133a 0xa4328826d12e2 0x9b445b898e8673 0xa432f82090672)) (q (w 0x133a104c0290d56 0x318c1554339888a 0x822155c3350e9a 0x27c2014c0290cbe) (w 0x7bc26a42098a0e 0x7e441641ef8c5a 0xda617a89b486c3 0x25fc1b7c2ef144d)))) (q (q (q (w 0xe766c6802906fb 0x75e0eb83a30c3d 0x18c21e0c8e50ebd 0xa466443e58946) (w 0xa4513839d05aa 0xe540148a270366 0x1c6465883f4873b 0x20c40c743f58afe)) (q (w 0x149c425440d89aa 0x197c355830a884f 0x301a014c029073a 0xc2e0fc836119c2) (w 0xa61ce85250051 0xe760ae82ef12f5 0xba44cb44398052 0x26c421c843f9af6))) (q (q (w 0x5743dc8a0f0f8a 0x195c23744458052 0x13c5b981d5157a 0x282c5938739012e) (w 0x7561948948812f 0x7e46708c07127a 0x25ec50383c906c2 0x28142228097141e)) (q (w 0x282c323802902ba 0xa44f68a03088a 0xbac4bd409782ba 0x25c4d8815d0052) (w 0x282c32f802902ba 0xa40ae8a03088a 0xa421f40979b1a 0xbb44d8432982ba))))) (q (q (q (q (w 0xca6014815d0652 0x57417480e3132d 0xca450787bb1362 0x25c194c15d0052) (w 0x10fe0ae80291416 0x25e21f865f012d 0x340419a82f3132d 0x1ee44d88a0f0eb6)) (q (w 0x57401480970f8a 0x282c3288096887f 0xa4501897b087e 0x195404b443f82ba) (w 0x25c6c6843f012f 0x10e45468a0a812f 0xa40ae809707d6 0x282a194c3290873))) (q (q (w 0xa40ae83290cc6 0x26a014c439012e 0x141410440978146 0x28e1708a6c8137) (w 0x17f2104c2ef12fd 0x66a194c47b0aca 0x66e26881410956 0x2b540428bd9007d)) (q (w 0x9fa01fcd9d0566 0x2142bb8bd9113e 0x25c6ce875b007e 0xecc0cd403f8566) (w 0x49c1c8419b8a52 0x14a40cd84cf0256 0x95c6e8419b8766 0xe3426d427f8192)))) (q (q (q (w 0x1a409f438b8716 0xe2c42080dc871b 0x1354255888e81bb 0x224065803700d2) (w 0xa4c6cf80a9011e 0x24342c68109011a 0xde38c892d129e 0xdc248848b1021)) (q (w 0x253c0e2819b121a 0x1c6401486ad0bf6 0x23649681090b1a 0x12a40ad819b0819) (w 0x1ab4046894f0832 0x4242c687190052 0x24c3cb408d925a 0x56e53686308127))) (q (q (w 0x1c4452b80a31839 0x3ba051ca9914ea 0x2144e14097812e 0x3be03c828a810b) (w 0x7140468477006d 0x33f201bc9c30386 0xa44db86fd0146 0x25c042408d91e6)) (q (w 0x1d244628a990c76 0x65c09184df0d8a 0xba428287290052 0xc34499408585da) (w 0x3bc280409785aa 0x263c49a88f9021e 0xb544db40a3812e 0x28a077cc050dfa))))))) (q (q (q (q (q (q (w 0x2142fd847708fe 0x23144678a75110e 0xba417680ef0e92 0x14142f487290052) (w 0xfc01b40a391e6 0x21404b808d131e 0x29d417480a307d6 0x1d244678887118a)) (q (w 0x17a447982ed01de 0xde01487290a0a 0xde01b865511e5 0xfe53a8a9902b5) (w 0xecc087844d0289 0x2bd449a898f00fa 0x4ac45e408d935e 0x1f41d9814701aa))) (q (q (w 0xb544ca89331572 0x17dc2a78085011a 0x23144678a75110e 0x14142f4802902ba) (w 0xbb4174803711e6 0x265416a89ae810b 0x1d24077865b011b 0xa417482ed010a)) (q (w 0x23cc28285e90e52 0x4ac4994085806e 0x43458588bd0376 0x152c0a380d5021e) (w 0xbb4046852900fa 0xdc04285e905d2 0x26a201bc8f302ba 0x36ca042c2d51ada)))) (q (q (q (w 0x263c4e18935021e 0x23cc2f482e9010a 0xdc2d485a70b3a 0x19ac3548a38806f) (w 0xde1768036810b 0x20b43eb82651b5d 0xeaa046c0850d52 0x25e1fd83f3003e)) (q (w 0x1f8c00484a50ce9 0xfcc1fd801f00ce 0x2602983c9071e 0x209a00fc0a5111d) (w 0x2652033ca751532 0x25c44cf899d06c2 0x3be31981ee8147 0x33220adc4a91611))) (q (q (w 0xde01b89b505aa 0x65e5c383d10fa1 0xbb41ca803711e5 0x7be07e83d4806f) (w 0xa2e513850313f5 0x29b2149c2eb01b1 0x23ac586863105b2 0x229c67085a717d2)) (q (w 0x28c4d481f90a06 0x255419d899b132a 0xa406c8cd904da 0x28e6c686650a56) (w 0x1e1a19dc6ab1311 0xadc342438b806e 0x1aac01b80a30676 0xdc2f140a38146))))) (q (q (q (q (w 0xcec15b838a8677 0x1e6a051c0a30c8e 0x164215bc75906aa 0x63421e86010a86) (w 0x363219dc0cd032a 0xe7c336438b8cc2 0xeae37084ee871f 0x17ea1eac437010d)) (q (w 0x176c1f4440d838a 0xa4221bc4f309ea 0xa46398835b03f6 0xc9e39885bb064d) (w 0x212421cc32514d5 0x178221fcbeb1292 0x132c0c48a4f054a 0x33520c4c4ff1486))) (q (q (w 0x15cc302427384e6 0x113606b83e8888b 0x3632227c2ed1365 0x11a650d845d8cbe) (w 0x11be4cb815d1331 0x1af2252c39f1a4d 0x171c6ea446b88d6 0x1bc431f44b38a32)) (q (w 0x2f1a265c74309de 0x123c67f44df8e82 0xfa4168801489cf 0x192c64a8119026e) (w 0x38c28e83950462 0xa245d282730452 0x123c69742319b1a 0x8c6118858305a3)))) (q (q (q (w 0x1c8c0948cdf16c1 0x7c428e82310286 0x3502118cd8d01c6 0xa24139823113ca) (w 0x1112118cd8d0a3a 0x239458942738b82 0xeaa118cd8d0462 0x74c11843ab8db6)) (q (w 0x265a118c38b0a3a 0x293a280c6ff0e02 0x56a28cc0290f6a 0x164585415b8af2) (w 0x2ad2292c9a11332 0x44229bc4fb0e92 0x19fa2a8c6e30dea 0x1bd4277458d8382))) (q (q (w 0x255c00b459b8dd2 0x153c2af856710fe 0x178e00389b28bc3 0x16c625185b10c61) (w 0x183e0ae80371405 0x18762ec85d319fd 0x18964cc803708dd 0xef2316c51d0c11)) (q (w 0xbb44444633876a 0xb861708c1c8c7f 0x18bc3a887530119 0xf1e1e383f28caf) (w 0x4441de46639b56 0x1a841f484f88cdb 0x1d043d587ad0dda 0x19fe23083e88ceb)))))) (q (q (q (q (q (w 0x133a316c5c90c59 0x15c430246ad8b02 0x2dea380c5c10de3 0x18623afc51d025a) (w 0x14546ef43ed87da 0xdfc4c383848a2b 0x1e362988b888f0f 0x1e46389852b1491)) (q (w 0x35a356c5270d59 0x1b3c27047b18b82 0x1c1452744e18d8e 0xd941a246c782ba) (w 0x2ba1a2c2fd0452 0x2be36786cd0d82 0x1dc23dec10d09a5 0x43c41d40af815e))) (q (q (w 0x1f8e2b68b9a8f9b 0x1fa603880691121 0x204603680751121 0xfe44b783cd0d1d) (w 0x12ea413c39f07fa 0x1c245778a710ce6 0x1c4c3368b908ce7 0x2304507466d8a56)) (q (w 0x158c2fe482b9352 0x20ac528483188f6 0x1f5601e87d49057 0x7a17fc2b305fd) (w 0x7e0a080c301fa 0x50a061c5d50129 0x506137814703de 0x504086802f0291)))) (q (q (q (w 0xbfc32f8a508283 0x169423c8c2e83df 0xbfe253851484df 0x2cb20f7c1ef1055) (w 0x20ae0f7851585d2 0x50a41dc2ed03dd 0x145c269803d16ea 0x283c38e882b094e)) (q (w 0x162c2bc800e9057 0x215e36481ee908f 0x37ba27bc4f716a5 0x216e25385c10ae2) (w 0x223c072819502d5 0x21dc028814490ef 0x172c115825104a6 0x132427a84f303ea))) (q (q (w 0xf436d86e30e42 0x355a129c85b094e 0x216c129811109ee 0x7a129c03d094e) (w 0x24b42c6890d00f2 0x17941248251032a 0x26a40fa8a530b3a 0x105420c844709e6)) (q (w 0x1b6c39087190992 0x27fc6ab83bd0a1e 0x129c1298a2b0f46 0x145c01e8b75007a) (w 0x7bc41588570a2a 0x1c846c8401f941e 0x9262be8308832b 0x26a2128c7bf18f1))))) (q (q (q (q (w 0x283c00f82e90d22 0x150c0b7401f83de 0x656255819482df 0x94e37d85671989) (w 0x4d220cc2d50fd5 0x79c0a1872312c2 0xba44d48b2d1922 0x283c20c85270282)) (q (w 0x20ec4e1801f03de 0x94a00fc1ef0d92 0x29420a0c7bf0382 0x142428589ff0cba) (w 0x283c3898ac883df 0x2d6c50f425389f6 0x94e50782530a06 0x143c4ff86610d91))) (q (q (w 0x7be0f7825314a2 0x34ca129c1090d59 0xc454544198b96 0x94c391814909a2) (w 0x16845c342538b02 0x13de09484f48993 0x1d4c29d81750ee9 0x351460a85f70946)) (q (w 0x4945d145158ace 0x256c4c743cb8796 0x21a29dc30f0636 0x14ec0c08779048e) (w 0x26a43f987e702aa 0x169c2f884131266 0x1f3c1e5859f0b52 0x23443fc814111ee)))) (q (q (q (w 0x159c68388c514ea 0x233c44384790a2a 0x1d245b788c714fa 0x18944d387bf0e52) (w 0x26444d0850309b2 0x1fcc0aa8182810f 0x187c20980250042 0x267a0aac3a30d66)) (q (w 0x16742d286570c22 0x159c28189910be6 0x55404341838e9e 0x602043c9a11322) (w 0x2102069c18501a6 0xc1ea80d30be2 0x13b404340038a06 0x11e420987e70006))) (q (q (w 0x1d4c33d867d0306 0x341c3ba87790d9a 0x29d45be8bfb110e 0x233c3fc8a7114fa) (w 0x1d2446888c7118a 0x2e9c3df81411352 0x1c0c4d089910e52 0xe2b38503133a)) (q (w 0x21e3da85a71ac9 0x34e57d83d9001d 0x14f4231843d19fd 0x6062b88cfe82ab) (w 0x60e3968c010f3d 0xf2e09781291179 0x226a231c12d1265 0xbac4b844ed910e)))))))) (q (q (q (q (q (q (q (w 0x197c32880a28a2b 0x13642378cd707d6 0x122c67f446f934e 0x11bc29189988a77) (w 0x11bc4cc873d15f2 0xc2467f446f934e 0xc2613981d302b2 0x1812273c48709cd)) (q (w 0x2c60e98cc30162 0x181430585c109cd 0x74c12481808b1b 0x2ac20c0c5110b1a) (w 0x23745be889707da 0x2da1f6c60d11ae 0x32406686a10096 0xd9412c82570d7a))) (q (q (w 0x2d241c283831066 0x11fc47b804b8546 0x2de22e899b08ee 0x229c47b8bfb0271) (w 0x1a4c358879f0096 0x17d45e081388097 0x244c24881bb11ee 0xd9434583790d7a)) (q (w 0x1ea42ce861d1066 0x24cc2ba804b0f4e 0x370436e86e1152a 0x302462b89990a46) (w 0x24c44cb8baf0abe 0x191c4ce899f016e 0x266c1f5846f0ca2 0x12e39c897108ba)))) (q (q (q (w 0x1b5410986d7104d 0x19cc4298bfb11d6 0x229c67082d314e2 0x1cb43cf81831142) (w 0x14421b40b78c1a 0x326096814709ea 0x206c36a8213104d 0x2bbc5388673177e)) (q (w 0x24cc53d88e711d2 0x1b8405b86950192 0x1d444d085231b82 0x1cf402589a90f6a) (w 0x11744cd855f175e 0x30244b8846f0e0a 0x18341f58b5b132e 0x191c328899f133a))) (q (q (w 0xb644758a62816f 0x26741b08b0d19c2 0x191c4cf81f90ca2 0x169c23787b512e2) (w 0x1cbc22e899b0a06 0x12c4d480b71332 0x24ca025c9a50ad2 0x2c2c08681bb0ab2)) (q (w 0x13f458d40b7932e 0x364a064c5a70e0a 0x60e2af8705093a 0x12e4d2804b19ad) (w 0x157c109ca7f0be5 0x6ec48942d38e0a 0x15a61878086886f 0x2d522bac49119fd))))) (q (q (q (q (w 0x179602585cb8e8e 0x4fa2f8c50f0281 0xecc1e546578a4a 0xf8c1e584f48767) (w 0x2a4a345c743117a 0x15141f446ad8c3a 0x1c4cb454593d2 0x1ace28e85271332)) (q (w 0x10ec205871d0779 0x19fa205c4cf09a2 0x3448b84f1080a 0x55c2cb400d8022) (w 0x10162ac81af02ca 0x1b265e1864713a5 0x1f0c2a78477037e 0x2694237804b131e))) (q (q (w 0x1b564cd89950a06 0x1c403484051179 0x30621e81550182 0x12c4c787c30d91) (w 0x265428189a508de 0x11dc47b81c51336 0x266c025898f0a9e 0x30436a8932880b)) (q (w 0x11bc3b3805f080a 0xf2c00640c1934a 0x1a403888bd0a46 0x340608998801b) (w 0x25c42e58155134a 0x137c4d3400d80f2 0x3063dc87bf1352 0x21b4202c1c5131d)))) (q (q (q (w 0x1e04245868911ee 0x13e40c586ed0dc2 0x55409681af036a 0x23da2e5c46708c2) (w 0x24cc0de86c98916 0x266c21e85930b96 0x145c27745cb883e 0x5542e586d5894e)) (q (w 0x14846cd45cb88c2 0xf2a3a7c1bd1266 0x13c44cd89970cde 0x189427d850f0a1a) (w 0xc2630083088cdf 0x1fd447b47798c4a 0x41423b8c79037a 0x11dc63c81bb1226))) (q (q (w 0x12144ca866f0a9e 0x11943bc899b0182 0x1cac09689330796 0x18940aa846109e2) (w 0xee425387bc8f03 0xf2c3c08c050a02 0x18940aa84f10756 0x714364478188c2)) (q (w 0x62c6b0886c8d93 0x145c0d781b50b26 0x107c21e8781025a 0x1b6c0aa85e908ce) (w 0x172c4c786250dca 0x153c23b8c790d92 0x118424289950cde 0x189423280c10bd2)))))) (q (q (q (q (q (w 0xc244cd418b82aa 0x62e312872b0316 0x1d24360835d0f35 0x22044428a9916de) (w 0x153c23b85af0be6 0x118424289950cde 0x11943bc899b0182 0x26a2184c1550c4a)) (q (w 0x1894232830909be 0x1e02184c72b02aa 0x24cc0c585010a2e 0x34a20c5c6250612) (w 0xc2627c86db0d12 0xfcc317839f0c81 0xf0c23b89950cfe 0x21b44728309092a))) (q (q (w 0x6bc0d880a50152 0x23dc4c78bfb025a 0x7040e188cf1266 0x1cac63c87490376) (w 0x18940aa854f08ee 0x244c280853f0a86 0x142c21e8cff0af6 0x5644cd882f132e)) (q (w 0x13c1c243098316 0x263c35a84678e82 0x1ee43e280c11352 0x5644cd862502aa) (w 0x1ae2060c3090316 0x136c5338027008e 0x2bbc53a84bf0976 0x169c2f988831102)))) (q (q (q (w 0x59c4d4418b893a 0xc2632a897082cf 0x25c2242c57109cd 0xc2460444db96aa) (w 0x2fec1fd83f300ca 0x13bc3a483c3119e 0x266439287b30e86 0x1844003850d1352)) (q (w 0x15c42a0853f132e 0x125c273899511ee 0x55423b86010926 0x19606089a70df6) (w 0x2f9c1fdc6111351 0x164e04a812d1266 0x63407c81050845 0x13e40d783e3017a))) (q (q (w 0x17cc2d78933025a 0x1d2418788cf110e 0x1efc37d8725174e 0x266c29f85430e86) (w 0x11dc2a78155134e 0x10f42c8841f0932 0xfec03280c10b2a 0x10f403285910a82)) (q (w 0xfea082c1550182 0x23dc3a78c790e4a 0x1504082849507b6 0x5542a784770b22) (w 0x266c3df86fb087a 0x41606089a700ca 0x153c2a085170b25 0x118436a43db8e86))))) (q (q (q (q (w 0x55423b83db19fe 0x269c032899b087a 0x41608287430182 0x23da1edc5410c21) (w 0x165c2458215080a 0x26a439f83db19fe 0x233c44385f30b4e 0x18f43a48c791266)) (q (w 0x11dc08289990e52 0x1bec21e81550a9e 0x269c032899b0f7e 0x346c4cb41058182) (w 0x143c2858999132a 0x1944cd81050a0a 0x198426d406582aa 0x2d7210ac747020b))) (q (q (w 0x8544ca43db8b5e 0x12144cd42158a1e 0x2652202c21507f7 0x1c28689991952) (w 0x8544cd8405132e 0x6f4128440582aa 0x125424988f71336 0x4b449986fb08ee)) (q (w 0x153c290840309e2 0x1c9c06089a702aa 0x100e2028065133e 0x19fc02d80a5035d) (w 0x39c1cd84bc80b7 0x16ac497833b0fae 0x13c44d48279017a 0x200433381af0362)))) (q (q (q (w 0x24cc0e3812d00b6 0x5542a789a11322 0x2e44ca840500ca 0x100c2f480c1001a) (w 0x5c41b885430a6a 0x26a2006c579132e 0x33fc00685af1946 0x36151843d0916)) (q (w 0x24cc096805b09e1 0x244c2ca81bb0a2e 0x100c03280c102aa 0x3405d405b8bd2) (w 0x122c67f854300b6 0x17cc4638aef087a 0x31e43a488cf110e 0x1bec032899f0e4e))) (q (q (w 0x153c23b80c1134e 0x145c278400d880a 0x11844998591025a 0x23dc24c81bd083e) (w 0x11dc2f48c79001a 0x1bec21e81550a9e 0x267c39380c1134e 0x36201840500ca)) (q (w 0x4b433f8c950169 0x3254698405b8ebe 0x4e4184899c816b 0xc84615839b12da) (w 0x1d445d3835d0f32 0x2d433f89e91352 0x11dc4c8805b1266 0x231454c8403132a))))))) (q (q (q (q (q (q (w 0x125c47b88cf17f6 0x265c27385430a6a 0x2c44898d070302 0x344cd81550c02) (w 0x10143a488c714fa 0x1bec032899f0e4e 0x362a780c1134e 0x27a429f87b10cfd)) (q (w 0x26a430084e70e82 0x343df87b31336 0x100c03280c1134e 0x16e5438a72801b) (w 0x23dc489815b0a75 0x18f40e281c31266 0x10f42a7847718f2 0x1944cf87270df6))) (q (q (w 0x26640038997080a 0x3044d387c1001a 0x1eb435a83828163 0x2c4499898f06ce) (w 0x12144cd87bf0c7a 0x1bec0aa854f08ee 0x265c20280c1134e 0x2c60068999000e)) (q (w 0x233c443874b07f5 0x2c44d487b30e92 0x344cc8007132e 0x1944cf8727080a) (w 0x11dc06089a70df6 0x11744d2400d8a9e 0x16a032c99b001a 0x1e9a02dc46508c2)))) (q (q (q (w 0x26940aa87390d62 0x35d2058c541001a 0x333c45a40b5869e 0x1cb422f82690622) (w 0x684531879d0d7e 0x22043ff8a7d1532 0xd4c2fc888b1106 0x2f63a887c30b5e)) (q (w 0x220454c818708dd 0x4b45f389328183 0x266439e8523012a 0x11bc3e185fd0182) (w 0x4b405e89328273 0x268439e80950236 0x3042fc40bd88de 0x13ec05e89990b4e))) (q (q (w 0x2f623787c30272 0x1cf409cc12d0129 0x60627d84fd1332 0x4e639e85230271) (w 0x4e44cc872f0315 0x15e44cb87050302 0x70c0df89131266 0x11dc05889a9017a)) (q (w 0x1943e181550a9e 0x12c4c789a508de 0x10f429d80b1801a 0x30462789a8817b) (w 0x2c42c8804b131e 0x1d9c21e80650bd2 0x30600689a508de 0x26a454384090f21))))) (q (q (q (q (w 0x17e428185a7132a 0x11dc0e280c10bfa 0x263c3e181550a9e 0x1942f485910096) (w 0x344d2846f0ece 0x10f40588cff08ca 0x30405e88f68183 0x1cf425384ee817b)) (q (w 0x55429580bd1332 0x1d9c03285e90b22 0x118400689a508de 0x19621e80b119fe) (w 0x16742d7846309e1 0x2f623781048163 0x33fa060c61d0c21 0x269209cc5d50bb6))) (q (q (w 0x8c4312415585da 0x6063b3846f134a 0x62e096813909e1 0x33fa0d8c4370bed) (w 0x60405d41c78156 0x2f63b380bc8303 0x1db43c281610919 0xcbc5b28cff0af6)) (q (w 0x1a842ec84de82c3 0xc261cd8c2284d3 0x1d644c783511029 0x244c3ce87971c46) (w 0xfcc2a7856108b6 0x16ac23c88ad0be6 0x26844c88d150d02 0x2f44ca850f0e4a)))) (q (q (q (w 0x1d9c23789a50f72 0xbbc0ef43118cf2 0x9402187d1100e 0x128425e83fd07e6) (w 0xc4410c855d12de 0x26445da86190486 0x2fec4628a9914e2 0x2bbc65088cf110e)) (q (w 0x1c943dc8749118e 0x269405e89950a1e 0x1e6a10cc76708de 0xf5c1f985eb0126) (w 0x20f445780f7000a 0x1f2c60a87d70fda 0x1e5c22d83f2800b 0xfe2049c5ab08f2))) (q (q (w 0x20f4000801b07ae 0x15840498c15000a 0x1834184881b0ed2 0x328410c86cd0da6) (w 0x13644d089911812 0x2a644638aef0c4a 0x1d244678bfb118a 0x30144ce87250f72)) (q (w 0x269405e89950a1e 0x312000c76708de 0x70449988f700d2 0x90c68a8ca70376) (w 0x183469386630c3e 0x10a421d8447133e 0xe641de868b117a 0x133465880fd1616)))))) (q (q (q (q (q (w 0x129c28b882f09a2 0x221c00089971656 0x233c5388b7d17f6 0x1ee43a488c7118a) (w 0x2f44ca89910a1e 0x1c946028625133a 0x163b3846f134a 0x144cd82310175)) (q (w 0x1d9c23789a50c4a 0x11142738602800b 0x189435981590b92 0x6e3b3846f134a) (w 0x1e14062c04f0175 0x26a431287410d0e 0x1d9c23789a5000a 0x30430e854481ef))) (q (q (w 0x1d0405e80f719fe 0x1d9c23789a50c4a 0x30600289a90eb6 0x11ec23c8d1512d5) (w 0x70c3a48c79118e 0x1e14027898f0f8a 0x147c11a82370d12 0x1d044c885351706)) (q (w 0x1b8405e89950a1e 0x137c3518cbb13aa 0x18444cf87270c4a 0x1d9c23789a50eb6) (w 0x328468c40f78ac2 0x2034577896b06ee 0x31e446888c708f2 0x263c3e281c30e92)))) (q (q (q (w 0x1a1c3c2830f009e 0x244c2b080f719fe 0xd244cf81610e4e 0x137c65d86110d46) (w 0x1d6c31287411322 0x269405e89950a1e 0x31207bc76708de 0x11bc4d286250e82)) (q (w 0x187434387850ece 0x145c4cb8c0901ee 0x266c3128c050182 0x2f400289a90036) (w 0x1d9c23789a5133a 0x206c36581688183 0x220c4428aef16de 0x1af2062c50f0bee))) (q (q (w 0x25c45a0829f0f4a 0x1f144c785e5009e 0x163c48981bb018a 0x177430e89330d0e) (w 0x1d0405e89950b3a 0x342a789a90c4a 0x363b3846f134a 0x17940278d3b12e1)) (q (w 0x26a43128741131e 0x3de3b3846f134a 0x25ac3398ca11305 0x114c463847b15de) (w 0x70c062874918f2 0x1c9c48980f70f8a 0x1844351899f02c2 0x265c604800d09be))))) (q (q (q (q (w 0x143c060854f105e 0x26a43ad801b1336 0x2f44ca8991000a 0x26946028625133a) (w 0xf5a002c76708de 0x361f983fd0086 0x6e2d584790be5 0x2a643b883230465)) (q (w 0x231c46282f914fa 0x1d443a489e3174e 0xa7c1bc40438e4a 0x3062f88994817b) (w 0x16bc4f1850f1329 0xd2449989a70cb6 0xe0c4838ba503ea 0x26a411482890436))) (q (q (w 0x2c0258cab017a 0xf2c29240bd9226 0x266c35981470292 0x1b4005804b017a) (w 0x1ca40a089a6817b 0x31628789990c4a 0x269c4cc884d0005 0xa7432a804b0c4a)) (q (w 0x12c05e80c511ee 0x2dc26389328007 0x2ae42a581470ab2 0x233c4438003132a) (w 0x1bec3df85670e92 0x16428289a7132e 0x2c4d089990c4a 0x267c39380bd00da)))) (q (q (q (w 0x462001c04b0c96 0x4bc09f81470a2e 0x265205bc00b0022 0x19430240c58cc2) (w 0x9244c940f78c12 0x141c55089a901ee 0x51c2ac8933018a 0x269c4cd89970d66)) (q (w 0x2664312800300b2 0x2c02589a1016e 0xe05e817100da 0x1ee400282691351) (w 0x2de3a08a308017 0x1d0405b804f1a85 0x3160278782817b 0x305208cc3e31c39))) (q (q (w 0x169c34a8a571b96 0x3942a380d28283 0xeb41d984f71a3a 0x134437186db099e) (w 0x4120acc4a70a26 0xf7409784f50e7a 0x4164ca8513094e 0x50a0b0c07d09b5)) (q (w 0x29ba0fac8bd01fa 0x145c07b4219821a 0xf2c09b82048437 0x434102429d8a2e) (w 0x15f414e81f5040b 0x86c2e385c119fe 0x1b46c6421b8a2e 0x136a10dc21b053b))))))))) (q (q (q (q (q (q (q (q (w 0x4dc03a803105fe 0x162c0d841378796 0x26a454986ad0b3a 0x233c54c888714f6) (w 0x1bec3df8749118a 0x6c62a7872b094e 0x221454c8b6f0861 0x1ee41ae85f71102)) (q (w 0x1ab40dd89a90b5e 0x269c1f085891226 0x1cac28b84a70362 0x1340fa41b18a9e) (w 0x1c6441782190bb6 0x145c09b8933094e 0xe6454088bc8613 0xf0c36d83f90432))) (q (q (w 0x4e40c5804d09e6 0x4e602f8517094e 0x3940b181a70fc9 0x34cc45e80fd0aa2) (w 0x263c47b806900e2 0x112c48983170be2 0x2fec09c84150b16 0x143c5d38749119e)) (q (w 0x1942a784a707d6 0x4dc57287b91266 0x1bec28b84b509b2 0x265209cc309134e) (w 0x1d1c09c816182c2 0x143c0b041638e56 0x1d1c09b81630362 0x22f407e815902c3)))) (q (q (q (w 0x4164ca810500ee 0x35320acc51703e9 0x13344d483990f72 0x6f40b086db0e82) (w 0x23dc27a859d08fe 0x129c0348051009a 0x414287805f0a2e 0x16743df8bc4809b)) (q (w 0x13d427989a70786 0x1b6c38c847f037a 0x564038821911ee 0x129c082850f009a) (w 0x266a026c05f0a2e 0x34da026c04d0436 0xe6427a87490786 0x134426786db0df2))) (q (q (w 0x2ab46a64069894e 0x2c423f81c10db6 0x29a402888f709ea 0x1a458580fd117a) (w 0x1ee42878139040a 0x1c9410d899b020a 0x1364026893315ca 0x17c28b84a7096a)) (q (w 0x14f42008632809b 0x3f44a882ff0222 0x13d41588051117a 0x1c4c39e89530432) (w 0x145c253804d134a 0x2d6c4d2404d826e 0xf2c086814880d3 0x332058c517009a))))) (q (q (q (q (w 0xc45e41058546 0x5144b8898f021a 0x145c5aa82ed0cee 0x1a43a380b1009a) (w 0x1a637d8dbc809b 0xa3c4fc892f0325 0x275413d8bc68163 0x16b209bc75b0f56)) (q (w 0x1c6409b413988f2 0x586182880a82b3 0x202a0b1c0ed09a1 0x2320c5c2fd0496) (w 0x70c594408d8c5e 0x128c69081408327 0x187c31884dd0746 0x29c45dd88691b4a))) (q (q (w 0x169c39688e711d2 0x37141e4860d0e06 0x5041d1801c834f 0x13746d280450946) (w 0x69c41686310d52 0x239c53885a70792 0x23a44348bbf1776 0xb7c42a401d8c1a)) (q (w 0x1d4429b849d14ce 0x169c27d87030f6a 0x23a45dd8b6f0e5e 0x5ec35340458c1a) (w 0x1dd406882b5074e 0xf4425f88550976 0x12746dd8a670abe 0x13ec38185370c72)))) (q (q (q (w 0x2dbc4738a7d15de 0x221c47488691776 0x1d44022860d11da 0x11639785a70f6a) (w 0x18bc02280850039 0x23a443484fb00a6 0x1162588baa803b 0x286a042c4ad0fb5)) (q (w 0xe920a0ca0b02ba 0x10720d3c49f0aae 0xc1a0d8c0fd021a 0x4ac1c641bd85f2) (w 0x81625788bc83eb 0x86e1b982671b31 0x92e2b8857d12ed 0x1fba13dc6ff0d8d))) (q (q (w 0x26c14542b18afe 0x91e12383d48137 0xe3a145c7211679 0x1cc415b42b58e12) (w 0xb7e36e8300856f 0x1a202dc5d900b5 0x1c3c15540698f66 0xbfe38484a48557)) (q (w 0x6f2180c7091769 0x19ac45a41bd8cd2 0x37639b80dc860b 0x60a183c10f0cd9) (w 0xf14137418389fa 0xc261cf867284df 0x64a188c7b507b5 0x1c7407741938f86)))))) (q (q (q (q (q (w 0x2be38480ae81df 0x72a004c7330011 0x270a0e5c6710a7a 0x121c23a431788fa) (w 0x1ed42b38a9c8647 0xcee23d8dda865f 0x12ec01382e5197d 0x364c120888315de)) (q (w 0x13f424e87c31b76 0x8e430d43518abe 0xe362f189b086f3 0x1154182438f937e) (w 0x8cc2f98c2b04ce 0x22ea1d1c7bf13c6 0xb221d3c129025e 0x14420c43ad8216))) (q (q (w 0x1d7c28e8c6b028e 0x171c52f4051825a 0x116422d82328767 0x1154229823287ab) (w 0x262c01b897a8467 0xf862eb878e87b7 0xf8e50680071439 0x1bc21f9c5270a3a)) (q (w 0x197c4c543fb8b8a 0x181421e86088803 0x127456d887c8807 0x102622683aa880b) (w 0x106624e84ff0ed1 0x100220ecae107f9 0x2e7c1f144018046 0xfcc03e83e7179e)))) (q (q (q (w 0x108e0038a4e87c7 0x19744fe44318802 0x10ee13689a6886f 0x111651f86470845) (w 0xc662a785610631 0x111e07381070f91 0x1cdc1e88125167d 0xc6462b8436824b)) (q (w 0x28a451a82eb1382 0x108c4c584450862 0x194421143198876 0xc66211865f0632) (w 0x294a1e8c3f30285 0x1aac52743f3955e 0x1bd465b442391e6 0x1ee41f944318432))) (q (q (w 0x37a4391888c87e7 0x223221bc5290762 0x9aa21dc12f0252 0x193432183070dea) (w 0x12a42b88df684d7 0x11166c68a28860f 0x293c22283e30291 0x43c51484010a4e)) (q (w 0x5245e783e687c7 0x33ca222c10f0a96 0xe6453c8a3f04d6 0x6544a685a90a06) (w 0x10ec4468261143a 0x46c02f843113fa 0x50c3918149086e 0x262c1f18721021e))))) (q (q (q (q (w 0xb544e64195888a 0x9861f185e90846 0x293a135c7210861 0x6560ca852b04c2) (w 0x2732130c6dd1b01 0x1b844524399990e 0x5245cf83e687c7 0x6545068319143a)) (q (w 0x1c943dc81688847 0xfce1f98d3c8863 0x10721ccc39914a5 0x1e41f38859017e) (w 0x19844fe850d00be 0x309205fc195141a 0x357c4e68d250376 0x2fc09f812d129a))) (q (q (w 0x10c44678bfb110e 0x28741f983990f16 0x27f40ca8a0d0632 0x108c28e8a290cc2) (w 0x283418c8a1d0592 0x233c5ca4399832a 0xfcc09f80bf17f6 0x19844fe850d0dfe)) (q (w 0x283418c8a1d0876 0x2fe1cc81e5032a 0x10ec05f83d11451 0xc6450e839903ca) (w 0x293a05fc195141a 0x273205fc0bf0cbe 0x51c2918a4f155e 0x3ec1f3810b0876)))) (q (q (q (w 0x283418c8a1d017e 0x128402a4399832a 0x12f400d8055893e 0x233c5778887088e) (w 0xe645298431118e 0x293c2b083f30dfe 0x13ec28e85231452 0xf9c4468041028e)) (q (w 0x42c07d892b0876 0x27f405f80e7020e 0xc6450e8a470cc2 0x12fa05fc195141a) (w 0x23ca02ac4bd00aa 0x148425b40bf817e 0x2a7c5274399825e 0x283418c8a1d017e))) (q (q (w 0x29ac1c240bf832a 0xf460848148832b 0x29c433e823f00d1 0x5d4021406994fa) (w 0x154c3ab85f7174e 0x1414467888716de 0x1d6c06240438b4e 0x2c04224861c818b)) (q (w 0x3143a0804f017a 0x1ebc07b40bd8e82 0x192c6c640c58492 0x8fe1e28d2c82eb) (w 0x14521f3c6e10811 0x1d1c025898f0cbe 0xfce33d8c2a8097 0x10264378ce10119))))))) (q (q (q (q (q (q (w 0x1bec34681bd0ee9 0x17ea20ec7b30ea2 0x934002442388f2 0x30cc239400584d2) (w 0x31629380c4849b 0x158c2f9842f0ee1 0xa8c24a806a885f 0x2f638b80bc80d7)) (q (w 0x198421bc04b09b5 0x430a84728877 0x111621b899b134e 0x23dc23f817d07f9) (w 0x39c09f8e0900be 0x29ec499812d049a 0x2bbc54c8bfb088a 0x1d2446388c5119e))) (q (q (w 0x1ee421b82150e56 0x265c21d89951336 0x12c4d2804d0a02 0x936245857482fb) (w 0x244c4d38e230175 0x153c4cb855f0ac2 0x2694026899b02fa 0x1a0c00043fd8096)) (q (w 0x265c1fe855f134e 0x6026899b02fa 0x195a0bec2e10e21 0x8fc02f874b0ace) (w 0x137408d843717f6 0x10c0be8bb9078a 0x231c53e842f05da 0x25943a888cf110e)))) (q (q (q (w 0x26444f1835b1532 0x29d421d89951342 0x1cac3dc8749118a 0x169c31289a70df6) (w 0x266c10a80011332 0x2ee423c804b134a 0x221c217896502fa 0x10c1ad8a7d1532)) (q (w 0x278c46388c5119e 0x1cac4c889a10e92 0x169c4ca87b9042a 0x269c17687510df6) (w 0x266402589a50c4a 0x64cd843b0002 0x334065808f038d 0x59a047c2a100f2))) (q (q (w 0x23a0b3c9130002 0x3074228408f849a 0x10dc63081230b52 0x1efc37d80011352) (w 0x269426c8625134e 0x269405d899b0096 0x12c0aa417d8096 0x5f421d899482ab)) (q (w 0x6ec655891282fb 0x35f44d3855f0bee 0x265c00089a9086e 0x8543a488cf110e) (w 0x134280872b1336 0x12c4d2817d1332 0x263c6308155131e 0x44d4843702aa))))) (q (q (q (q (w 0x269c05e800a838f 0x71c3e287bf131e 0x26a44cd804b134a 0x2f60be89990002) (w 0x254278846d19fd 0x26a40be89990e82 0x25605e859d0002 0x11b4053820509f1)) (q (w 0x167400089a90e82 0x5f44cc83cb017a 0x12c0b389a4814f 0x148402b866682cf) (w 0x44d4809519fe 0x2ea04ac17d1332 0x192c04a8091016e 0x26a402589a5014e))) (q (q (w 0x266405e859d0002 0xa840668c3f02fa 0x4fa048c43700f2 0x1e406680910066) (w 0x31e2019c4370542 0x19d44d3856b0016 0x23dc23f864b0182 0x167410a872b0066)) (q (w 0x12c4d28501017a 0x1344cb81670ac2 0xc4cd817d1332 0x26a40aa898f086e) (w 0x2e21d89950002 0x1940028251134d 0x854395800b08ee 0x269428080011352)))) (q (q (q (w 0x265c0b385610096 0x266c0be8999009a 0x1d40f182c6800b 0x2dc11480050796) (w 0x5544c78003053e 0x266400089a9086e 0xe05e859d02fa 0x32ac48981bb18c1)) (q (w 0x44d484371336 0x1940ce40058006 0x12b41f08b090a9a 0x1e4150808f025a) (w 0x6fc47b89131266 0x144c781c50386 0x26a40be89990006 0x64cd84370002))) (q (q (w 0x147407b4003818a 0x265c00389990b92 0x402589a50006 0x12c0c089a48007) (w 0x1acc4d240058002 0x2692005c0010096 0x269a019c04b0176 0x33444cc86251542)) (q (w 0x402589a50b82 0x266424784e70a0e 0x1dd42a7858d0c16 0xc3c3cd88e714fa) (w 0x19841c28349132a 0x1ecc6c6829f1726 0x269c2ce86fb0ea2 0xc00280f71352)))))) (q (q (q (q (q (w 0x269439580330016 0x15a000c0010096 0x110404c400388da 0x9e4002cc390196) (w 0x2e49383310316 0x16114828f0009 0x3ec3f4800b1b15 0x2e4e281070216)) (q (w 0xce1bf84390705 0x329429389611021 0x1f8c500810f05aa 0x1ecc4f786551426) (w 0x1cac5578a1f0cc2 0xccc48f865f1436 0x12e2ff80bf1626 0x3632026c5cd18b1))) (q (q (w 0x202bc44f1afa 0xba40004065955e 0x1f044d98d8d190e 0x181202bc057143a) (w 0x249c000408f8b86 0x256177897c8123 0x1efc4d98a1d1afa 0x15e02b8a110f8a)) (q (w 0xba400080e30129 0x1eec3d989b3143a 0x202bc057143e 0xdc05f4099866a) (w 0x2ee2888700814f 0x1d64154835505f5 0x3062b08a0c817b 0x2c649780b104e1)))) (q (q (q (w 0x152062c5791885 0x176465e40f78036 0x1ca4283874882ab 0x466097811882cf) (w 0xc620bec65d1275 0x5f20c0c15d0576 0x328c5a4879304aa 0x9b414f8181158e)) (q (w 0x1c1429884fb0002 0x2adc0ae83190abe 0x1d1c5b387371566 0x1ed400e837282fb) (w 0x2abc1a48ac70b4e 0x5f432389f50066 0xc6455b865113e6 0x2acc3a38b6702ba))) (q (q (w 0x15a44a4417d8a62 0x344c49d88ff0382 0x27c43da855f0972 0x1c24379891b166e) (w 0x1d344f689fd0dd2 0x459d86ab0556 0x25e43a380231172 0x62e32889f30cbe)) (q (w 0x62c564826d1675 0x5f60be87470cbe 0x5f20c5c06f1155 0xc64506417d8cba) (w 0x157c25f419d943a 0x1ed42d38182838f 0x90436789808307 0x57c5a142058b4e))))) (q (q (q (q (w 0x31320afc7610ba6 0x184a10ac72119d2 0x1c507423f8892 0x6640d3424d943e) (w 0x10842fb842f0746 0x2a643a885af13c6 0x9144678887118a 0x1d244638a7d0d1a)) (q (w 0x157c28587250dfe 0x2874053819c8333 0x221c21783a2814f 0x233c0218a7d1532) (w 0xc8418a88c7118a 0x1c942828ba70e92 0x159c3a886fb0f72 0x69e0f483ac8087))) (q (q (w 0x68e4f181a3174d 0x7a62af85671239 0x36fa128c60f1421 0x1c0c50242558ac6) (w 0x13f40e342718e0a 0x57418c8705093a 0xa3e1f5817c838f 0xd5a154c2590c25)) (q (w 0xdd41a842ab8e0a 0x1cdc02985a705ba 0x215dc55f0e0a 0x123c66542c79a2e) (w 0x85610a800085c3 0xbee12783091089 0x218ac12d1a05 0x6ec4c0433591b2)))) (q (q (q (w 0xd4639885af06ba 0xd5e4ee8c7b1389 0x219ec7370679 0xc3c07a41d983b2) (w 0x30621adc55f18d2 0x1f5445243758386 0x26ca1d1c95d022e 0x31ba1e5c9b102ba)) (q (w 0xf9a1f0c59f0aaa 0xeae36e83ab1146 0x127427e855f0975 0x57462f831887cf) (w 0x1086199800087fb 0x33d221bcc2b0f41 0xcce19982ad06be 0x21afc6ab0001))) (q (q (w 0x6645d344399ac6 0x66628587b90abe 0xdfa18ac3d90629 0xf6a1ecc383101e) (w 0x123c5c243db800e 0x1a8c1d787a88877 0x11062ee85ce875f 0x1512083c1070001)) (q (w 0x2222c41f0ba6 0x18a41d442af855e 0x1bd426783a307c6 0x2fd21d4c71309a2) (w 0xf6a1f1c7530aa6 0x59c4e7864505de 0x59e01b80290ece 0x1d9c1778d7d07b5)))))))) (q (q (q (q (q (q (w 0xbbc18683da888f 0x283c31d893d0ece 0x231453a8a99088e 0xdc283802902ce) (w 0x16c3164167800e 0x7860f0800080b7 0x2186c6f30001 0xb3c00042cb8596)) (q (w 0xb361668000859f 0x2192c3250001 0x43c00043318662 0xb261648000821f) (w 0x207dc0fb0001 0x45c000410b8216 0xf6e38a8000822f 0x2223c71b0001))) (q (q (w 0x1c7c000444b8e42 0x7960f28000889b 0x21a3c2b3068d 0xcb400042ad855a) (w 0x79e0f38000865b 0x20f5c1eb0001 0xb1400041ed83da 0xd061a08000858b)) (q (w 0x2227cb570001 0x33e4000445197d6 0x11565cc800088a7 0x222cc6910001) (w 0x2714000445f9346 0x8be159822e88c7 0x2098c1310001 0x31a40004465957e)))) (q (q (q (w 0x11be5ac800088db 0x2239ce0d0001 0x1a64000433f867e 0x11f6569800088eb) (w 0x2242c9610001 0x2a9c00043b18762 0x124e56a8000891b 0x224ac9010001)) (q (w 0x37a40004499949a 0x129657680008943 0x2254c64f0001 0x2d3c00044b199d2) (w 0x12ee6fb8000896f 0x206dc0db0001 0x130c00044c7953e 0x133635b80008987))) (q (q (w 0x2268cba90001 0x1e240004435886a 0xffe1ff800089b7 0x216ac2d50001) (w 0x327400044df973e 0x13ce5cd800089cf 0x208ac1150001 0xe4c00044f7979e)) (q (w 0x140664880008727 0x228acdb70001 0xa04000451f8ec6 0x14966f080008503) (w 0x213ec27d0001 0x2f34000452b9b66 0xcae19580008a63 0x207fc0ff0001))))) (q (q (q (q (w 0x305c0004535990e 0xae01580008a6f 0x2071c0e30001 0x54c000445788ae) (w 0x73e0e7800082a7 0x21ddc3bb0001 0x40c000453b8f9a 0x3be15980ee8207)) (q (w 0x2159c43f0001 0x31fc000443f8bc2 0xa2e14580008a7b 0x216fc2df0001) (w 0xb040004307860e 0x2fe05f80008583 0x2130c2610001 0x9ac00043ad875a))) (q (q (w 0x14fe3f1800084d7 0x22a0c5ff0001 0x2c00040338066 0x12e02580008017) (w 0x2053c0a70001 0xd5c00041a7834e 0xd6e1ad800086af 0x21d1c3a30001)) (q (w 0xea400043338666 0x282c3238a068003 0x151628e84448753 0x286c528818913f5) (w 0x152e174804a8a8f 0x152c4be454d9b1a 0x1c9455d8d988aa3 0x57450a45578f66)))) (q (q (q (w 0x150c0b545598752 0x94e293825282d7 0x1c0c6938c8117bd 0x129c2898cc08a87) (w 0x1b1436781928abb 0x15a61768a328327 0xde22b5c45d1415 0xbd44d8423d847a)) (q (w 0x1d842e987a686f3 0x16a458645758e82 0x57418c457b8246 0x15f42b88cca8633) (w 0x1b6c37482ce8b17 0x12e025897c8b1b 0x212a2c7c2811251 0x105620a841f0b32))) (q (q (w 0x1724316843d0c09 0x4bc0858b60883f 0x137c24081470292 0x74c1d0860a8903) (w 0xb1e2c682c68743 0x286a2c8c65f04d9 0x226424145938cbe 0xa4e2c982928b2b)) (q (w 0x2c2c500842d0001 0x28442a785670abe 0x650d859308d2 0x10b614985411365) (w 0x24fc23f850917cd 0x1944a4817d143e 0x287400084691422 0x286c0058903085a)))))) (q (q (q (q (q (w 0x43c50082931366 0x165e15687868017 0x26cc00581d90592 0x29ea005ca1b0526) (w 0x24fc3a887b50d5e 0x28741a2886d143e 0x28043828033061e 0x164c2348a1106be)) (q (w 0x28740008a1b02e2 0x2c1988091085a 0x25f2000c2931366 0x6000859305ce) (w 0xc3421082ad0329 0x26cc2c9826d07b6 0x448f8a1b0526 0x2e15787c68003))) (q (q (w 0xb320b8c2ed0001 0xbbc0254195855e 0x152c04a80008097 0xc5a04ac9b30002) (w 0x1ecc51542938836 0x1efc529430d9452 0x2bf2186c30d0f72 0xc5e54c8a750b4e)) (q (w 0x1032021c5a70085 0x6ec5a5434588fe 0x13e40208d94881b 0x18bc26c83c307ae) (w 0x10402a43c38e86 0xaee15d831880ab 0x15321ebc58316c5 0x106e0ae846902ba)))) (q (q (q (w 0x2804330839d0ad5 0xe76118841b072a 0x10b64fd88d51435 0x15aa213c57f084d) (w 0x109c17482310836 0x109e0ae856a8837 0x1bb43ae83b501dd 0x1a0c5918ded0dd6)) (q (w 0x57415884270146 0x3be20d839d08d2 0x3bc32f83950281 0xac62e0897681df) (w 0x28ba077c23101dd 0x3ba15ac9f7056a 0x38c6c640ef85d2 0x154450d40e381de))) (q (q (w 0x111c04c82cc81df 0xe760f282c8872b 0x106e4d982ed1435 0x109e34986870d79) (w 0x28e03c807b0145 0x30cc1cf859510c5 0xa9418c44698e12 0xb60168c4c8a97)) (q (w 0x24aa2a6c5071ab1 0x287a060c1e90182 0x17f20aeca0f02ba 0x14746a045518382) (w 0x164e3a380008ad7 0x22caccf70f35 0xf74315404b8096 0x12341c58391074e))))) (q (q (q (q (w 0x140432981030762 0x40e253851708b2 0x32942c6893106dd 0x112c6ab8219007a) (w 0x11642538517021e 0x36a01ec04b0206 0xe44210832502d6 0x116421a844b0962)) (q (w 0x40e087851716f2 0x5ae28b810f0e45 0x329401e82d501b1 0x5ac08182190772) (w 0x43c22c8517094e 0x289a01ec04b0896 0x42c0a44219898e 0xe9e2868ba68723))) (q (q (w 0x20cc42843b98432 0x24842b683b91456 0xcc404889f1017e 0x163418780990842) (w 0xbc229807704c2 0x1de501810b0722 0x1ea21bec52306f9 0xa24111826104ee)) (q (w 0x20cc1be81e500ea 0x1d0408583310122 0x9841ce820884c3 0x8262918a270216) (w 0x42c04c839d11e5 0x14fc2a78be284c3 0xe740f68a2109e6 0x9de08583710592)))) (q (w 0x24841bec56d174d 0xc3413b830f0842 0x28ac3928261017e 0x2b9c2918a270412) (w 0x12c501807709f6 0x77807a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362280022),(1,126457260597391),(2,477902587829106451718490620036),(3,8120885333),(4,59489890207579233041813707068386115600),(5,64381166666242057993084980),(6,6653437517734217381477503140962372),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,871548477969045276132096204873),(14,948327659004351385512732008535),(15,139649050722388),(17,1843241),(20,16979599447),(21,7121204408210624249908),(22,73752444958323253210849413),(25,12953567284),(27,139102516093015),(29,118760477474949),(30,959372829945151540),(31,8376952117345392167870998744997950),(33,21104030033899525561492944442492354589),(34,74357940935342691024519315),(36,130868802688602808906743815),(37,117660696887348),(38,140202833805519),(39,1148557009710751933),(40,1013428127484412063),(41,67),(42,56494928233389546616944317454810161172),(43,117656402206806),(44,761166616981053492),(45,1148541614534877391),(46,4665484109443757495728421985124487),(49,99135643887600029189873734),(50,17114341428),(51,1022577162761848156671816744982),(52,1032480380771010931502919467053),(53,905329638645047431),(59,8265010612873928032308),(65,126035128835749417312296977),(66,76473634987712128990503090),(67,2576175539736011340464121482543136),(70,59485508650031222213458178638443257922),(71,1148541614803345624),(72,106115557081140),(73,520005957599484056636809123845418814873668),(74,14362001472),(75,6653432565369597321141889568153670),(76,139101174472756),(77,1117015866312695895),(81,9335079439119793856599),(83,1135024762164027444),(87,7707632599820608633041558442778697),(88,544751954929949145337651363976),(90,14093889002893577404481),(91,1148539965200146604),(93,123709756727509),(94,1878070867628875802),(95,16912449588),(96,1135023664799686749),(97,9076784491345179041942),(98,8080633274370178130068),(100,314474552489432276285918461972),(105,981902929958609095),(106,14496718984),(107,9076798002144061571207),(108,1376296),(109,118207835955252),(110,123625283051928999770120196),(112,972895180477939845),(113,16980385985),(118,119311306784854),(119,1117010368284770344),(122,1032480683002357733374919475260),(123,32156827322209290117390692856362716320014966882310),(125,10000425012),(127,6936691930377273630772),(128,8117526762517597233299),(129,7933059324527602860084),(130,936854835097075848),(131,10537312308),(133,10000310324),(135,14295408692),(136,9002984002601856114836),(137,8117526762517462917253),(138,139102516387892),(139,117107988668468),(140,1040450275608510599),(142,115457138711705835902189630),(146,31133455813279749788450823),(152,968361341596360756),(153,1010191111469124477347149619227),(155,9408979023553902657756),(156,871548476862200092165044174879),(157,16644751479),(160,1139547059529613432),(165,1720444885033271361),(169,139099228053556),(170,9408956492909435781240),(172,9408979023552426246357),(173,1148538315798208669),(174,1144053407936053374),(175,631415919036265033522105000068),(176,105015240130715),(177,73752592523266991143714902),(179,9335092938921948667977),(180,13872528070710259261513),(181,118211795279924),(183,995397782834733202),(184,14362001473),(186,1892577),(187,123709353427077),(188,9408956492908697215096),(190,16711688264),(192,572010484829167669),(193,38388006895679902000087060),(195,14093884498192760496193),(196,9150157083689150488649),(197,118760745984135),(200,66497967581804913314947220),(201,37782510954694210417598493),(202,1098981673104728116),(203,17614360247762339142214889415664353284),(204,38388007003771790615396383),(205,9003002016999761240212),(206,138552828133500),(209,477898052586255840997158912088),(210,999917878962151559),(211,103365703934004),(212,122607224676495),(216,117111881113734),(217,123158188204128),(222,32945590051500394952376348),(227,1531277205459083284),(228,123709958062225),(229,15101288649),(230,123708548391060),(231,7969898768931414868020),(233,123709555400911),(234,16980123807),(235,107598678045244540498288645),(236,1121499673254854708),(239,10773132750418941878276),(240,95119098552372),(242,92919806599220),(243,125905424130100),(244,954848891298914397),(245,125905692565556),(246,125905155432500),(247,139646433239129),(248,16980582615),(250,87421107708039),(256,8265145769249046364316),(257,1148557009576845505),(258,21270224090761486845677428061761699862),(261,139654620700759),(262,59489605696771159777096836939048624165),(263,14093884498192089227295),(264,31133566511758590756855830),(265,21270183535851542438757256940416008252),(266,65289927318511755197464628),(267,314474553190408551085539557407),(268,1008924522084827188),(269,945824880326294207709663911983),(274,1139547607807819828),(275,1751958533056086060),(278,940873120095352198417305051181),(279,1135011021691519029),(280,139103322169537),(281,14093884498194371059791),(282,12483674284),(285,114852675792878126175232045),(286,13134604253569890000941),(287,1135037413527888044),(288,21270041497080665636292930020198055958),(291,1207024624592855044),(292,123709555384525),(293,9150598491986426708088),(294,1144031967324389497),(295,99135496273106795925676049),(296,1139533865389334624),(297,1099002018432000148),(298,2576175538225075449395465035399212),(302,13208400238163695902767),(303,86441664311034065799340054),(305,1648378493358686257),(308,140204712845519),(309,972894626695389236),(310,1376309),(311,316941969755201818707733250070),(312,125358553669749),(313,1139534415481471191),(317,136347294294101),(318,9408839381174766108724),(319,62871669742819887648219278),(320,8412706195643724701748),(321,7674638255618496987271),(322,309521886043736398337828888605),(325,117110606028852),(327,16711753921),(328,38690312250162490408476719),(329,1144052856703164537),(330,871548476862218111511356252177),(333,86321730297989),(334,15100616839),(338,4686035998007800537161),(340,1135037413527748797),(341,21270183535847008782439235897457713212),(342,12550823988),(343,12013690932),(344,74961702855361106359713912),(345,12953313332),(346,1603406825092112469),(347,1720445434923302971),(349,4685909891720541642780),(351,139650795937950),(352,118758598287412),(353,124825391341390493196558377),(354,134702859329588),(355,1121515065478119476),(356,103365100077108),(357,1098981675118133300),(358,1098981675118002228),(359,1098976176620339252),(360,123709823836365),(361,2596457951153051749317211616575548),(362,1008923427472744500),(366,314474553190431071833931915324),(367,1130528863346294836),(368,8302016732800856096832),(381,16783471068323683840258472132265410577),(383,13134568225872584286281),(384,13134536697925339783204),(386,4095636594410358423596),(387,123709756710964),(388,126034243351507530727104548),(389,314467903544975822719409266719),(390,1144052858850648185),(392,38388006895682650443612191),(394,972895730905194655),(395,1022577162761920219213724311574),(396,8322211925),(398,114852675792889671047356461),(401,8781663611061588770958),(402,106115557187636),(403,12618144951404470018079),(404,871548476862200091065532547101),(405,9408623198495705374772),(406,139100906020916),(407,2576175539736011317931827882352669),(408,106115557072948),(409,9224241334397867106356),(410,7221379674949948908082163337429044),(412,8744747601617900642452),(413,871548476862200095463847829536),(414,12618009843965539033119),(415,140204712501300),(416,139100905775156),(417,1008911877768216629),(418,871548476862227118710610993169),(419,9298010295745312423989),(421,106114684674191),(424,316951037953272568582898966557),(427,140200685740084),(429,8458081755155462166293977072435252),(431,136903493222452),(432,13208332683068834390057),(433,106115355738271),(436,1008911877768216617),(438,77078356160941473930887326),(439,136354475016233),(441,115457138711705834291388478),(442,21270000932259644685932203906479398932),(444,954868682239672361),(446,38388007003766842813022237),(448,106115489955999),(451,8458066897759923964227587458506773),(452,13208364209366475923529),(453,1843401),(454,963886881375723584),(455,1117010369560707136),(457,959376132037197876),(458,1139516820543406132),(459,15436906723),(460,14430052487),(462,846769648611401780),(464,76473708689114533082038392),(465,9003002018649833775156),(466,126035128804232467466305562),(467,38388007003769041836384316),(468,116556286443604),(469,631423778013390785985061249224),(470,103365099954228),(471,9408965512754483560623),(472,7969952817075350298676),(473,1013430876934693071),(474,1031444175731146949),(477,1139547610023469108),(478,1026932878649892996),(479,1026937276696404133),(480,1139544860908855470),(481,807206729271473409188224942151),(483,99135717634039529469452356),(485,1139528367697559616),(488,118761551274120),(489,5111771402567281864138860839272581),(490,14093884498194371043399),(491,139103322087612),(492,16980123838),(493,16712114228),(496,2596440612436493993450895095078934),(497,2596457949339663019896917323120672),(498,103366958029718377263194185),(499,102763306875732796166021188),(500,1035941177416278150),(502,7727890247903465320234632484626505),(505,21104030009141631691574042389962506284),(506,626466576952128180762808254664),(507,255042247670922662602304987158),(509,1013430327178862751),(510,102762974703728482190598164),(511,66498779337646440899985460),(512,138555177050236),(513,123709958062285),(514,2353014556271264705351282738774036),(515,1013428677844263047),(516,56993206157934504951763540400417611842),(517,544758907139085357161963921540),(518,871548477969045276132095811613),(520,1062963875161702575),(521,15053020595190753755202),(522,9298172441827256950940),(523,118758598549652),(524,12544240881519320178708),(525,136353804714070),(526,63140905975324750946952262498361131036),(527,1148541614534877389),(528,106115556941876),(529,871548476862227118711013711904),(530,1116980128896811128),(531,1139525068692783215),(533,314466089676631058707153936406),(534,6937198167393267421107041015103510),(535,63145469524914422841368397206182887501),(536,13872523567109222604873),(539,4259615216634865371870020713575019373090258988),(540,118761551527988),(541,1139534415682797773),(543,4361203381411245748106015319760948),(544,1148553159339507871),(545,5111771402567281864138860839272596),(546,77078097834465200302645448),(547,16980549684),(549,16443416628),(550,16443547700),(551,1139548159443443764),(552,12953428020),(553,103363288014900),(554,972894631594852404),(555,95668518756404),(556,118211795779636),(558,2040033),(559,139100905914420),(561,106115623952436),(562,139101174136884),(563,1148557007630377136),(564,255046177048816334215395442708),(565,1062963875161890992),(566,1032498816004185719276344737844),(567,7896012694752540540980),(568,869298093988085919),(569,1031417233333706804),(570,1148557007630098484),(574,1148557007965880372),(576,9150557956288291995700),(577,13134604254669603110948),(578,8412688192242478899252),(585,1148557007965921332),(586,7822288728163910664208),(588,106113543577652),(592,118760745771060),(594,1148557006153965620),(596,1031427680103465012),(601,123709488226505),(603,869298092578603060),(604,1008916273667170389),(605,1013430876733325364),(606,12544200349672429617172),(608,1116979577060253719),(609,117109935079476),(610,21270000932260853722454807573319385108),(611,16711868468),(612,2576128492272046993798201285656620),(613,71939609662750368669941926),(614,604183655912882369247961055284),(615,990910679573102740),(616,968391031362986036),(619,9335115471769868869780),(621,135802303709236),(622,12617996333166656798742),(623,118761685409844),(624,12618126937555850543126),(625,108313439240333),(627,118756987674676),(629,316941969902780279295687516189),(630,2924897),(632,999917878962077846),(633,2596457950851595089192046538858548),(635,7969952816525661593652),(650,135802303840308),(652,9150166094738910617687),(653,139104932864215),(655,309521584181274929547153317940),(658,77078356052838589326934068),(661,9408979010354058264628),(664,1031430429486587956),(666,140200685936692),(667,106114214764596),(668,9335047910077265846336),(669,117110606282804),(670,136904298913844),(671,2596457950851595089188197442682909),(672,16980123700),(673,2535568626638510956890274725855252),(674,77078097834468499038855368),(675,9372062999813207031893),(676,2596462899286431431994423353262112),(677,572010484829167689),(678,113643749955258444944171081),(680,871548476862218111511825719313),(683,38388007003782237653811288),(684,9335088446873300566118),(686,1148536116775346377),(692,136354743484481),(693,1013428125000958085),(698,140203706245335),(701,255046177048798320916397604895),(707,936844940431990920),(709,8302030245798761463872),(711,614087176374703329740239306780),(712,2039861),(713,16711860310),(714,21270224100671354094183299529998286870),(715,869298094189355060),(717,999917878962077875),(720,122408425186410819356295234),(721,871548476862213607912533917727),(728,103367843513966311968006217),(735,9408965512752537133215),(744,9150287688079015387221),(758,110511455912069),(759,110510986133639),(760,37783396506501086663909393),(776,140204511650014),(787,614085967227608343624353505296),(789,9076770979996407218326),(792,103366958029716727928602697),(794,74961665921338912623739028),(799,864771401797632121),(817,7261914762440181370545341903478852),(819,1148538315932745878),(824,15101313225),(834,136352327729193),(838,14020097521899533074524),(839,32039670540121858879045636),(845,1648386740299874350),(851,1918587496001439842308),(855,115759370157600644539318332),(861,314474553264218049226603929629),(865,38690090785640917651496980),(872,1013430327178879133),(875,115457138711704185628008527),(876,140204712960188),(879,13208400242012121243686),(901,1144050657679908961),(913,14496727175),(925,2576175540340953888138649257287712),(930,272377942098623962375451623446),(933,871548477969045276132096270416),(938,114852675792886372512530491),(943,123709488152735),(946,1144052860663316666),(951,309521885785527021147976441885),(955,4990042280206309504225034221305990),(963,106115490070693),(966,140204444647625),(970,923334691171475592),(974,14093889002892771967038),(999,1787965337157812228),(1000,1823994134176776196),(1001,1842008532686258180),(1003,14499618272979467206722),(1004,1032480683002335215376782622780),(1006,3547445),(1007,102762273731957281459183645),(1008,14942340130748496445506),(1016,1121517267924459677),(1019,9335169515514951745656),(1020,3547421),(1021,117658348609669),(1022,16644571177),(1023,3547423),(1026,3219749),(1028,3350821),(1030,3547457),(1033,1427417853497886287820331148575534319357132822),(1037,102762421323925919114084425),(1040,1026930671908069381),(1041,314474552120375782775898505247),(1042,562167740377441488140241453561688577196036),(1044,114857250567402254978785372),(1046,13208332683068834390054),(1048,871548477895258297637496496160),(1049,140200686117036),(1051,103367843581520306378563606),(1052,3252549),(1059,995412629462950021),(1060,106114684649631),(1063,1117019166727536681),(1071,139101174366375),(1072,3449173),(1074,3514709),(1078,106115691282591),(1080,255042247670922662602304987167),(1082,6973441285742484226136),(1084,1026900988382969956),(1085,900800198816596040),(1086,103366958002694580072947734),(1087,954843394345042004),(1091,3514721),(1092,864771401797632064),(1095,1143994578694602878),(1099,3449189),(1100,3481957),(1117,1008886589873487968),(1119,657604719426961424),(1124,38690238458672699331469372),(1137,3137889),(1138,139101174472878),(1144,711654512695975969),(1145,1376377),(1179,106115355779241),(1180,711649014467035166),(1188,12953551007),(1196,136354877857879),(1201,14020097521897922011165),(1205,126034501646459158531842116),(1206,15385147562958430838861),(1210,314468809833471633322033012780),(1216,21270224100671354205007912149505785888),(1238,314474552895283167754157989920),(1253,954873080286224471),(1262,140200686092433),(1265,4686036011202409857086),(1267,4686036011201940070431),(1268,1148538315999994054),(1269,138553766912117),(1276,106115355779217),(1291,102763306749625409194074141),(1298,4949472509843348838667799039115412),(1322,954873080286290009),(1324,8265105220903373578304),(1326,1008923978503233625),(1329,115457138711705835902058558),(1331,103367511432038939215175702),(1333,12953534641),(1336,3416421),(1338,3383639),(1341,1720444885033295903),(1342,3416445),(1346,1148541614803321039),(1347,140203706269907),(1353,9408839395470833500310),(1355,9002984002601855647877),(1356,3383679),(1360,4686036011202007195679),(1361,117111478452360),(1362,12618144956902162473030),(1368,13208400242012121243718),(1382,103065649051646486838444092),(1384,871548476862227118710610714641),(1391,124826092412252981700476978),(1393,119303454752840),(1399,3416405),(1401,124522938512046053061689376),(1402,977386677893398592),(1403,21270041497080665636292930020198367264),(1408,1148557009576886460),(1410,869299194305134737),(1413,81919253839900),(1414,255046176938117856474140295190),(1416,7822288786995836600404),(1417,12953551017),(1418,309517654471344368206515503124),(1420,9335178535359059820653),(1422,900801844728102964),(1424,1116974629257904180),(1427,139104663568468),(1431,262470492037476332793191841836),(1434,136905574064343),(1441,968384434159108228),(1444,140200685994143),(1448,139104932790487),(1456,1116972980930379896),(1459,119305065381960),(1460,125355601207437),(1464,7969952819276588228755),(1467,140204444647649),(1468,118761685508244),(1470,3383655),(1471,2941285),(1472,115457138711701986202050622),(1475,1819512527466643500),(1476,140204444647640),(1477,118761685319815),(1478,1148541614534819999),(1486,118207634505758),(1490,139101174366365),(1491,4686036011202275639356),(1496,106115624304815),(1499,118757793005701),(1500,274854729019115366590001463342),(1501,3449175),(1503,3449161),(1509,316949224416969195148770803741),(1512,21270183535851542438748247541600976928),(1513,314471832406338143370275766292),(1520,9924825742699498405954),(1522,115759370031484460199510096),(1523,38388006895682650980876319),(1524,3514711),(1528,8412616123095850721344),(1531,2596462895357238023783994054197280),(1533,3514697),(1543,2596388617443576016460129421754376),(1544,1783483730447679532),(1546,14610298737421724516418),(1549,7221260810945512785523048309915652),(1550,316949224343209240451831373846),(1551,3481929),(1556,309521886043794948980335935524),(1557,314470321470415540720478142508),(1559,2596388618048038957796489825615894),(1561,102762421346446116274118676),(1562,63475173286816934754680979),(1563,4204022622071227701916505867201507861409112134),(1564,860283745827127432),(1568,1148557009576632508),(1571,871548476862227120910640980041),(1572,9371972933313453039716),(1575,17114800341),(1578,1026918033095172228),(1579,31133566511758590756855849),(1580,123709958062287),(1582,126034243351507530727178313),(1589,14496743557),(1592,118760745967749),(1595,2150128559605231334346751075393563),(1602,2596457949944125916191783693582358),(1605,954849990944653375),(1617,140200685994141),(1618,123709353525384),(1619,871548477969045275582340005917),(1621,140200685936797),(1623,287233222348656069942127542292),(1624,9003002018649834406021),(1625,1121490876490883204),(1629,1148557008100319422),(1635,1139534415213011140),(1637,981897982156210240),(1645,7674638254518985359493),(1648,3481959),(1650,1008926177124515936),(1654,2039848),(1655,1116979029250982008),(1661,1144031963700273247),(1666,136353669611561),(1667,114852675792886372512522269),(1670,115457138711704186634248239),(1677,1040453574143418569),(1690,13208413752811003355174),(1704,963886881912594521),(1705,556749474090244277097970156648469169831942),(1707,604183655912936430039030988932),(1708,13872528070710259392600),(1717,105559827677224),(1719,2941239),(1721,13134608761018009550884),(1734,1843368),(1739,21270224100671354684636769964616515616),(1742,140204712829133),(1746,13134644785966536564809),(1748,1067478469435760772),(1750,10773132750418941878293),(1752,118208171507848),(1756,118757189001256),(1762,38388006954235494054682697),(1771,8117540287063193264261),(1781,9335065929974743072916),(1790,140202162692255),(1794,114852638899398225093468189),(1796,92918800089233),(1814,118760477458565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42c03b856b1b19 0x21d458940778096 0x724302807f0a9e 0x5a104c9e30b3a) (w 0x2c4c29b830f06fa 0x8c405f8d8d0a1a 0x137c29e8b6110fe 0xe2c43d42618a3a)) (q (w 0x137c032888f04c2 0x108416442618a3a 0x3ec25b80da84ef 0xf403b82611176) (w 0x194515437d8096 0x24842b68ba70723 0x13ec1be830f0842 0xabc1ca80bf09be))) (q (q (w 0x98450188bb01f6 0x86401e804b00ee 0xf4025807704c2 0x124c2248b0080ef) (w 0xab453542198132 0x866223821884c3 0x24842b683a70721 0xc3c04c8421017e)) (q (w 0x131c1bf89f1144e 0x3621bec3991406 0x2c4c4794395853e 0x3621d3c4c7144e) (w 0xe9c02543b983ce 0x15b45d38a2a874f 0xcc405f89211066 0xe9c18780990842)))) (q (q (q (w 0xe644f8850d06fa 0x12c50184c7144e 0x51a01ec077007a 0xf428e812f053a) (w 0x283a01ec04b00ee 0x9da03bc93d14f6 0xcc40d34277820e 0x250c2b0840c834f)) (q (w 0x17a46248a371246 0x103448d429d8a16 0x7b41d6437d9276 0x145c0b5821483db) (w 0x206c4ff4215821e 0xe9e4648a37141e 0x19540f48ba7159a 0x7941ce8277061e))) (q (q (w 0x17a416a8a550216 0x2e9c1d3439d8f7e 0x341c1908c2a874f 0x28b424f839b0c6e) (w 0x12f43618923146e 0x29f457784f3097e 0x1d244628b7d118e 0x13240d1439b8df6)) (q (w 0xc8469a867b0d2e 0x2814503868d1a0e 0x14c1cd8a0f123a 0x29f441488c516fa) (w 0x7a43df8749118e 0x1a3a0d1c6fb0ece 0x25b436b80411042 0x21ec25f84bd0ea2))))) (q (q (q (q (w 0x2c744ff89f313ea 0xb2407380fb0346 0x2a6441483a7061e 0x231c4628aef14fa) (w 0x19540fb872b0e92 0x295414f82230c96 0xe7437d87bf0ece 0xb540f480650cc2)) (q (w 0x68e01e85e911e6 0xa72190c37d13fd 0xc8403b87bf09e6 0x221c1d3830f08e2) (w 0x23144678aef1532 0x1efc52a8749118e 0x1cac03bc1e90df6 0xa7c0d181e103ce))) (q (q (w 0x1942f482d50cc2 0x21fa0d1c03d11e6 0x10fc43d887909e6 0xefc3958129025e) (w 0x108413b84a9027e 0x1efc1ce81a3020e 0x17a416a866100ca 0x68e02588f3007a)) (q (w 0x68c0f3c541017d 0x3ec10f82c88347 0xa741988076853b 0x17a416a8661053e) (w 0x1cac07d807788e6 0x21fc0cc8938853b 0x87c13b4199911e 0xb540298199053a)))) (q (q (q (w 0x23cc0d1807500da 0x2fc01e85e900ca 0xae083802a8333 0xac3958077017d) (w 0x21ec2f888be80ef 0x3ec03b4017802e 0x664395802b002e 0x1b401e866100ca)) (q (w 0x23cc0d1807900ea 0x239a00bc541017e 0x1de53d839f06b6 0x15044a58a33017e) (w 0x41c210802b0952 0x197c4fd8a0b0a12 0xae2f482d50cc2 0x6662b0850906a1))) (q (q (w 0x2e0417f8d0707e5 0x226446f8a3d0dbe 0x192c0fb8b7d1532 0x88c42e886310ca) (w 0xb24073813d1866 0x11c41a4823703c2 0x1c142b0805306f6 0x282c3a881991296)) (q (w 0x154209ec5e905aa 0x39c704890908fe 0x220c46e88611866 0x4f418787d90eea) (w 0x1c142b08509073e 0x17a416a8a0b0ea2 0x252c398812d0902 0xb5450587510332)))))) (q (q (q (q (q (w 0x195451981e70bd2 0x29444fd802b1252 0x12c14f86610cbe 0x79a015c03d002e) (w 0x131c528813d8f6a 0x5c01e804b0056 0x294409e803c8057 0x165c298413d802e)) (q (w 0xe644fd41a384ee 0x252c06d819916c2 0x11444a4838502c2 0x282c0f681a31252) (w 0x2d820b0c751042a 0x68e290839909be 0xdfa0cac0fb0329 0x12c2a080bf02c2))) (q (q (w 0x28cc09e8a51007a 0x5ac0814161802e 0x13a431186f68207 0x1d9403f80a9036a) (w 0x137c0b282cf027e 0x3ec15784af01b6 0x244192844d16c2 0xcc443681a30132)) (q (w 0x6b42ea816c81b7 0x36c00880ad036a 0x6644a58b9d10da 0x68c4fd81031416) (w 0x1d4404883250662 0x26405f84211252 0x1c145e8401194a2 0x242450581c108fe)))) (q (q (q (w 0x2de403884fb0a2e 0x2422038c5671b62 0xc4427d847f09ce 0x1c44a583510376) (w 0x36e08587510ace 0x5964fd8b670941 0x2fc494801101b6 0x58418780990842)) (q (w 0xac01e804b1466 0x4609e801714a2 0x2de406dca7b1295 0x1c406d41618a42) (w 0x235c54c816113f6 0x108449485670eea 0x1c63a8810b061e 0x59403bc50900ed))) (q (q (w 0x114c5058db11296 0x12c3818071042a 0x1c60858017007a 0x79a06dcd6f05c5) (w 0x2d0c27a407180e2 0x2d8409789fb16ce 0xe7c23f84c482c3 0xb2a0b2c7090a12)) (q (w 0x5940b086e10dea 0x39c07d85610382 0x9dc28a82c91252 0x12c0818a0b007a) (w 0x4bc5b04161802e 0x15842c7412f8252 0xe7c17d416b8a9e 0x68c4fd416d8a12))))) (q (q (q (q (w 0x3640b081d102da 0x1c40818a0b02d6 0x18540258a51027a 0x242401e802b0022) (w 0xe7c1274161802e 0x2efc0d189fb0a12 0x2fc3a8877511ba 0x24240b0830f0132)) (q (w 0x282c0b5870901b2 0x294409e80710206 0xac00886150096 0xada0b0c03d002e) (w 0x36940da8b2f0b3a 0x21b405480930ede 0x1b2c369849f112e 0x23744a5884511ce))) (q (q (w 0x1dd403b80f50556 0x2fc494825b0ea2 0x26421083310122 0x1c245218053061e) (w 0x11c2049c39f0a12 0x225c19a40a98546 0x2945b040f590c2 0x17c6d880cb01f6)) (q (w 0x341e1847707f2 0x27ec284812f147a 0x40c505803d0346 0x1992006c0170096) (w 0x1f5c41f800d0c5e 0x298c2ce80af0cf6 0x21145218053017e 0x3d446e88830036)))) (q (q (q (w 0x2c141a48b810532 0x239c39880a90456 0x364097809308da 0x14241cf861502d6) (w 0xf40b081a313f6 0x4403881031416 0x12c0158a51027a 0x79a006c541002e)) (q (w 0x27ec006894b00ee 0x1c40818a0b0346 0x12c528813d0022 0x12c2638017007a) (w 0x704313400d80ca 0x12d42f481830192 0xc12008c4d90abe 0xbe422d8267032e))) (q (q (w 0x365c57b8087048a 0x1c142af89ad1302 0x169c3a884fd093a 0x252c24c8908802f) (w 0x290c00b81bb0382 0x3ac078820b13c2 0x21a015ca510022 0x14ea01ec70509fa)) (q (w 0x17e164804b8b2e 0x4fc0a1806f0a65 0x13642128b6100be 0x4ac2f7406f801a) (w 0x1de003887e80e3 0x1dc39180710a65 0xbbc037407189b2 0x78406c81a7055e))))))) (q (q (q (q (q (q (w 0x1c429d82c908e2 0x1c6164800d18aa 0xb240f0829f08e1 0xb34130847080ef) (w 0xb24038844d03d6 0x49c31a407180ee 0x103c0a140938516 0x1c40938093027e)) (q (w 0xe02038c00d09b2 0xcca038c071034e 0xac4948a6b05be 0x1dc0d381ed08e2) (w 0x2fc0068a510a32 0x289c02f8a0b03aa 0x3c400b402b80e2 0x3fc49481c10022))) (q (q (w 0xac0378425019e 0x17c48480bf1416 0x289c28c849903aa 0x82c0388a4314a2) (w 0xb32008c00d00a6 0xa0200bc6dd0dde 0xb245b4818d02de 0x17e550893c8057)) (q (w 0x1364003806f849a 0x1de2a38a0a80e3 0x1c600684d900e2 0x14ec03889cb00ed) (w 0x19400684d903b2 0x27ca038c465017e 0x24e5108a370a96 0xb2426c804b0a65)))) (q (q (q (w 0x17c00f404b801a 0x12c21c8077000e 0x19400684d90136 0xb244a48541017e) (w 0x12c2cb81d88097 0x159c1a8404b8592 0x1ed43a8894b1252 0x2602052c2ef00ef)) (q (w 0x2be3a880a98f6a 0x2a2064c3f71481 0x2a63a88cfb0182 0x279c06c82d51405) (w 0x28ac4a08a2706de 0x198402540cf801a 0x304407887ce81eb 0x99c17c81bd008e))) (q (q (w 0x9040688669048a 0x26b439d803d17ee 0x12743da80af0306 0x1fec2f6403d8abe) (w 0xab4478853118aa 0x3426c8a6b0546 0x5ec02386a681ff 0x299c55280d1004e)) (q (w 0x2eec0e383e70eea 0x239c4748aef14fa 0x3fc1bd83490f36 0xdc413d855f007a) (w 0x1d4432e800d00a6 0xac05240278f6a 0xa2c29d8653055a 0x3d406c80271a0a))))) (q (q (q (q (w 0x33c67d820b0592 0x194025865d0022 0x7a008c00d09b2 0xb240088a51000e) (w 0x194025865d001a 0x13f421c8a0a8023 0x197427d800d0a0a 0xae16a88f2804f)) (q (w 0x440138a2714ba 0x12c32e800d09b2 0x128462a401183ce 0xb34038844d0a5a) (w 0x1e1c1c28b13055a 0x4616480110566 0x194013c4150bcd 0x3426c81350762))) (q (q (w 0x19c429684210132 0x440a182b30396 0x11e29681cd0e46 0x524163802f1965) (w 0xbe00883310a5e 0x7e00f84c31621 0x4441da848904fd 0x130c16281f309a6)) (q (w 0x151a025c4e7060e 0x12c6828071800e 0xd5c4fc846304f2 0x4d423780df0122) (w 0xcc4210800d09b2 0x3640238011064a 0x12e0a18723005e 0x72415181ab0705)))) (q (q (q (w 0x151a025c1430096 0x3426c800706ae 0x11c02585271a0a 0x362025c02f01b2) (w 0x1fa048c02f1a0a 0x3294293826b0e46 0x1c032854680ff 0x3426c802f0122)) (q (w 0xbe023804b00fe 0x34025c4d900e1 0x14bc20b82c680e3 0x282c283820880ff) (w 0x11bc27b801f13da 0xcc400684d9026a 0xd241608099017e 0x50c110838310da))) (q (q (w 0x1c419887230292 0x44023802f00fe 0x24dc424805e803f 0x13ec2938a0b141e) (w 0xcc40068071003e 0x4404c80bf064a 0x14d4017807f008e 0x11fc579401f805e)) (q (w 0x6dc482402f94ea 0x11e47889411242 0x33a02fc6af06e5 0x1c650182d506be) (w 0x1e404d835f13d9 0x13ec281814900f6 0x1fe4f1807680f7 0x12540dd87370151)))))) (q (q (q (q (q (w 0x522048c91d141e 0xb5403c865f0a66 0x29600684d90cc2 0x2942048c4d90121) (w 0x2441af807f05de 0x33ec03d80a501b2 0x126423180710692 0x2fc210800d09b2)) (q (w 0x19400f80110132 0x3240be40718172 0x13ac3df8a510c8e 0x7bc4a7855f0246) (w 0x1ee24e8a2b125a 0x157c67d87b500bd 0x17e3a8870509b2 0x5f451184b907ed))) (q (q (w 0x279c51386470cba 0x1ec02f89410246 0xe0c1a480a501b2 0x2fc210830f0546) (w 0x19400f80110132 0x12640068071093a 0xc94198836280bf 0xac0f440718022)) (q (w 0x1bec210830f010e 0x342828099017e 0x159c09188128057 0x1414015892d129e) (w 0xc3c00684d919f6 0xc3405f86fb0842 0x26405f80cf0132 0x17c038804700ca)))) (q (q (q (w 0x4ec0088421003e 0x28ca015c00d09b2 0xcbc04d87030ca6 0x24a4528835d00ee) (w 0x34015894b144e 0x26405f8421061e 0x1c4032801f0022 0x1de16a835e8057)) (q (w 0x33ec01e8c8b0151 0xbc19e403d89b2 0xf4507890d129e 0x136467d850303d2) (w 0x24c32c80d8805f 0xd74091821107ee 0x288c2b6849d09fe 0x28ac4908a031282))) (q (q (w 0x197439b8077005e 0x11c015864702fa 0xdc4032805f00e2 0x2fc210800d00a6) (w 0x4600f80110132 0x141c2db8233186d 0x9a00fc8c51532 0x2b8c013c6710396)) (q (w 0x48c2dd8c1d163a 0x1e2c3d982b3127a 0x1bec2f4810709b2 0x3400380e3017e) (w 0x932015c011021e 0x43c26c802b00ca 0x2e22015c00d0022 0x2c84507852f07b6))))) (q (q (q (q (w 0x315c51b402f821e 0x19440be856d01b2 0x41c528892d0cbe 0x44015802f0632) (w 0x250a017c065001a 0xf662b8caf0246 0xf42b68871121d 0x281201ec49d09fe)) (q (w 0x9c401e893d0616 0x197c328834901b2 0x5f41e482b30066 0x39c00683bb0802) (w 0xbc008810f020e 0x12c2968026807b 0xf40a08b210566 0x43c083800d09b2))) (q (q (w 0xbc3c5802b0022 0x29440e08182804f 0x252c03580651212 0x71c42e8a75067a) (w 0x289c4948b6109fa 0x3ec083810b01ce 0x9c1f5817d0022 0x34003800d0632)) (q (w 0xac1778b208057 0xfac00880d902fa 0xd24057402b8cc2 0xd4424a81c10066) (w 0x2fc06087510f6a 0x1ccc08385a70a82 0xac58e85031616 0x43c00680271406)))) (q (q (q (w 0x194507402f8022 0xbe008810f005e 0xc6438281e917a5 0x16ec15989408067) (w 0xff442e8a750c62 0x41c07380331242 0x1c1424e8011021e 0xac01784b90632)) (q (w 0x340be83c9004e 0x11e0138390807b 0x16a403282b3129d 0x71c42e8a750c62) (w 0x44073803d008e 0xac01784b9093a 0xf60be8027001a 0x27ea023c00714a1))) (q (q (w 0xce01983c9000e 0x39c0198065008d 0xbc008810f020e 0xae01e800d0056) (w 0xf40158007144d 0x9e0068027005e 0x362015c66111e5 0x194025402f80da)) (q (w 0x192451e4033801a 0x340038033004e 0xacc032806e8067 0x59c05f84d91aa2) (w 0x281c58e83a9001a 0x9c008810f0066 0x43c01983a90056 0xa3c015c0270022)))))))) (q (q (q (q (q (q (q (w 0xc9c15989448067 0x29d41ed8b771482 0xcc4fa83fd10ba 0x2fc503870501ce) (w 0x1d1c26c810f0ab2 0x41c0158647124a 0xf600680270022 0x281c01982a513e9)) (q (w 0x13640878559017e 0x288c00680110e8e 0xac3238027007a 0x340328a40801b) (w 0x36013802b0c8e 0x32008ccab04d9 0x161416840278b22 0xce07083bc8057))) (q (q (w 0x3201ec10904a5 0xfbc2fa404785d2 0x16242bb801280bf 0x1ae0238a2680cb) (w 0x3da02dc51d00b5 0x286c1cc89fb0a12 0x221c67781c70082 0x239c476892915de)) (q (w 0xd743988a7b0d76 0x39c2d780271486 0x157c3da800d0e1a 0x70c0df890e8083) (w 0x23c1fd82be80db 0x362037c5710a4e 0x1ee428c40718cc2 0x1ee290831480ef)))) (q (q (q (w 0xe8a03fc7410889 0x147420f40878896 0x2461b28bb0811f 0x9ba049c7290a99) (w 0x1cbc10d40998a06 0x2a6284833a814b 0x151205cc7030459 0x1d0422040c18e82)) (q (w 0x33e37d85568193 0xa42068c00d039d 0x13fc20240df8d2e 0x1a637e806881c3) (w 0x2ee207ac1fd0249 0x9e400240f78cd6 0x3fe36d83aa800b 0x812081c5030af5))) (q (q (w 0x1dac1c341258e5e 0x1834399821105fe 0x307c10680d900b2 0x185415a886f19c2) (w 0x29c424180e107d6 0x127427f887d10d6 0x1661cf83190e0a 0x362070c29701b1)) (q (w 0x78406c413583c6 0x58614480d8827b 0x3620b3c65501b1 0x192c06c416b8c8a) (w 0x5be15080d882db 0x3620bdc28d01b1 0x1e406c417d843a 0x1f603e80d880f3))))) (q (q (q (q (w 0x36203ac07501b1 0x79406c407380e6 0x6360ff80d88307 0x7a06cc22301b1) (w 0x3431f401f8e52 0x2dfc180419785d2 0xd1a0ccc60d105a 0x33b45b041a385fa)) (q (w 0xc6c16e41a7832e 0x9c17588888357 0x65e0cb8b61034e 0x386070817b0469) (w 0x5da0d3c5c70561 0xbc0cb417780ea 0x6d60178b8a835b 0x375a0dbc0fd032d))) (q (q (w 0x15e40af41bd908e 0x57e2ae81bd13d2 0x7060958127032d 0x5fa0e3c07d0291) (w 0x1aa0e5c1b918ee 0x18aa035c9b5004e 0xbc0a341cd8eee 0x766176806a839f)) (q (w 0x78608581830591 0x33b206dc0db0dbd 0x764513806b05d6 0x73625381cc80d7) (w 0xb3a016c0310059 0x112c24282af0772 0x19f40ed861a8063 0x118423541d98e0e)))) (q (q (q (w 0x7961ca8ba483c7 0xeba027c741009d 0x31043bf845f087a 0x79e223875b0d0e) (w 0x1bdc17e86d9072d 0x174c65d852506da 0x79c67281e9895a 0x5b41a18475088e)) (q (w 0x1d6c134874106d2 0x1eec5148a2b04a2 0x7ae02389b50f82 0x117c66586a30ae9) (w 0x13c134874103ce 0x7be36c82e903db 0x7ce1f481290ccd 0x7cc29081291525))) (q (q (w 0x7de31784af0ba6 0x332c0ffc2e903cd 0x816134874103ee 0x814104c16d1371) (w 0x1d040ff4205832e 0x18440fb89b883ff 0x7de134875b0ba6 0x7dc66582f303cd)) (q (w 0x65c1348741040a 0x8161ca838483ef 0x13c10282f30431 0xbcc038404f83ee) (w 0x32ec30884a503e6 0x7dc02780150ba6 0x13e134875b032e 0x174c04280b70a49)))))) (q (q (q (q (q (w 0x111c19f81e7001e 0x1d041cb82e908ea 0x15c02781ef04d2 0x2de0f587c50052) (w 0x1a742ba81ff001d 0x15c134804f016e 0x13e0f587c50052 0x1a742ba81ff0025)) (q (w 0xba425240b784d2 0x7fc00985d31976 0xa402b804f04d2 0x32ec181836c83e7) (w 0x4c1008085810a 0x1a24343877b0192 0x4a064c2690e82 0x367403281370ba6))) (q (q (w 0x19613487410e32 0x11f458085390191 0x194174844703da 0x13c05b839703e6) (w 0xa402b826903de 0x2fa027c1eb0f8a 0x7ac02787bf05d2 0x19617480a6809f)) (q (w 0x270a048c22f0121 0x1ee43e2804f008e 0x540cb404f83d6 0x15cc007c00f0026) (w 0x9d405940138b06 0x7240d2875f0996 0x171c1ef83230a3a 0x29e07189b0802b)))) (q (q (q (w 0x9cc0e982e10c15 0xa402b851d0462 0x382059c04f05da 0x59a05bc6bd109e) (w 0x65444440c98046 0x1a9405b413783c2 0x7263be832d08be 0x3240e48023026d)) (q (w 0x14740d282e9088e 0x4c24385c70e8e 0x13c01480570166 0x4de02780e305da) (w 0x2cc009869f0029 0x13c0148057026e 0x4c259804e802b 0x13c0148057002a))) (q (q (w 0x9241fa40158166 0x15fc25383b3076a 0x14441398cc70716 0x845f0824680af) (w 0x860bf818502a2 0x543e082f1017d 0x31642018cca8167 0x13c2e4851d0182)) (q (w 0xe2c17680150526 0x1f041c74137809e 0x543a38137033a 0x332c1748306834b) (w 0xa4c5428603091e 0x72600a804f0a4e 0x1152064c0c9009d 0x2a1c06482e90066))))) (q (q (q (q (w 0x15f424386a1171a 0x149c14981c90b16 0x4dc00a81a5009e 0x92466540338166) (w 0x2cc01985cd0b86 0x54149804f0a4e 0x5d4027838b034a 0x3040074015809e)) (q (w 0x52019c08f00b6 0x1340074015808e 0x92417e834700de 0x3465183850706) (w 0x181a027c3950a4e 0x3a02dc5710b86 0x924007406f890e 0x23e28881d30176))) (q (q (w 0x74c368802b001d 0xbc03a81968057 0x2ee09e84568167 0x11d40f381e9001d) (w 0x1d043ad8269088e 0x306176838d05d2 0x1c9c174851f1ad5 0x27044d789b11372)) (q (w 0x3060d982ed0182 0xcaa055c0ab001d 0xcc1c740bb8176 0x11c17680c10e8e) (w 0x174c007404780e2 0x79c2ba800e8183 0x5b402340c984d2 0x4de2eb800e808f)))) (q (q (q (w 0x168c05481390fc1 0x9a40f380c08153 0x11a060c7411976 0xc4c3aa404785de) (w 0x69600689b68273 0x9a40ac8577001d 0x5220d9c7411b3a 0x35c0188197005a)) (q (w 0x129c3a08517021e 0xb602382e90896 0x57c5a18b7101a5 0x34e2ae8513037a) (w 0xffc15780450885 0xe5c5a1839301a6 0x194c26880d709de 0x6cc25387410a26))) (q (q (w 0x11c174802d0896 0xc46dc8196805b 0x129c28b8119021e 0xba401680471a36) (w 0xb61778047011e 0x442018c10d032d 0x112c2538517021e 0x174c00782e9008b)) (q (w 0xb6023802d0bb2 0x1b448a81bb1269 0x1e5405580ca81a7 0x35e03c816f0157) (w 0x1e54055848b001d 0x1a542a440ab82de 0x2422088c5ab08f2 0x35e23b847f01ae))))))) (q (q (q (q (q (q (w 0x1d040ac8d9d02a9 0x7d414d81968233 0xe6406a819682b3 0x69a06ac07d18e2) (w 0x57e1d08605091e 0x10ec13983b3001d 0x26d42af89c0834f 0x2c20dec9b10367)) (q (w 0x1ce089808900e6 0x58c65881b5036d 0x282c59384a701da 0x7942e880b189b2) (w 0x26fc52782e70a9e 0x2ca089ca2705ca 0xb9c0a481430252 0x282c49480ed0212))) (q (q (w 0x289c089855f0ace 0x23c505411389b2 0x26fc1188a4f0ada 0xaa047c11305ca) (w 0x23c494802b8a3a 0x7c44e0408f8226 0xb944da89150ace 0x6f2089c08f004e)) (q (w 0x153c08987f116a2 0xb9404780270a46 0x31a013c08f08ba 0x5540d484910116) (w 0x9a43fb81188117 0x30e061800e811f 0x51c5bc80fd0165 0xf4c09740c7825a)))) (q (q (q (w 0x3b425381cd00fe 0x5ac03fc74109b2 0x2a5c6ab41138e3a 0x59c3fb81b10233) (w 0x3b425381b50162 0xb9c59384d91416 0x136407680c68163 0x2a6453d894b05ce)) (q (w 0x2c4527896311ae 0x2c651389291416 0x10cc04086cf086d 0x12f43ef8151029e) (w 0x2bbc54c817f030a 0x222c44188810ff2 0x1424079847f0bea 0x12040c5af0376))) (q (q (w 0x4fc06c88e50072 0x1e442f83d9070a 0x59c5194005872a 0x289c15c84690073) (w 0x30e2063c92901e6 0x4bc06c88e5006a 0x1442f83d9070a 0x202002c39500f2)) (q (w 0xd740028909018e 0x278401381d51296 0x289c4948735137e 0x21846198038800b) (w 0x14527896311ba 0x289c49480f3004e 0x28f44fd80b105ce 0x2ac402f8482800b))))) (q (q (q (q (w 0x207c5be8899110e 0x36a01ac819103a 0x284099405f8e6a 0x22743ff81a1033e) (w 0x1f443e98b8703b2 0xa9c02f81fd03f6 0x274024405f8c1a 0xfc45c383ef0fa2)) (q (w 0x221c24181d90bea 0x22a445088a714e2 0x17c1ac82d70dbe 0x1a4c01a82bd01d2) (w 0x112411a86bd05ee 0x74409a847f087a 0xedc06c8909099e 0x64086808b0852))) (q (q (w 0x18342ce81550166 0x3fc08d8129025e 0x1fc0e68a33040e 0xe540da81130122) (w 0x27ec4f08a43004e 0x1d0451e8735054e 0x1c1c26c80ed137e 0x6ec0478a4f063e)) (q (w 0x145288dfd1296 0xd61738929144e 0x12202fc39508cd 0x7ec09083cd00c2) (w 0x31dc01087d3013e 0x198c0a8814d0826 0x2df460f867b02fe 0x217443185430ff2)))) (q (q (q (w 0xe7c0ee81db10ce 0x28cc234860d1866 0x17c527831f02ce 0xe545a4894b0376) (w 0x1cd44f08a43004e 0x24a407989bf147a 0xd450582e70a12 0x289c4fd800514a2)) (q (w 0x14173816c800b 0xe1415f81a2800b 0x8c41ca838300a2 0xcc011851d03a6) (w 0x140ba89bf000a 0x11e41e3400585ca 0xb9c03880048043 0x13e400181ae800b))) (q (q (w 0xe09684af02ae 0x4b46d88c350165 0x33ba019c6e90dce 0xd652180e700aa) (w 0x51c0a180f90165 0x4bc0598bb68093 0xe2024c0490252 0x1dc418e8c2b0cf6)) (q (w 0x237c08e8b810272 0x278442e88651532 0x1d443da872d0e0e 0x1b5c471801a80a3) (w 0x11fc5f28a628037 0x1e400189090b3a 0xd46d880330166 0x282c396870700a2)))))) (q (q (q (q (q (w 0x1d4427d801b0a2e 0x140f28a4f0f6a 0x1460138a3d13f6 0x24242ce847f05a5) (w 0xcc05980790006 0x237443080351b62 0xd241bd830f0eea 0x282c383839500a2)) (q (w 0x1d4427d801b0a2e 0x140f28a4f0f6a 0xe0138a3d13f6 0x33409f8089025d) (w 0x11dc23f890900f2 0xc4a5804117ce 0x9c27d85171416 0x794527839513f6))) (q (q (w 0x1240024003800a 0xc6518a508037 0x26fc00283950036 0xe51382e505ce) (w 0xc29082e70035 0x1628e84068007 0x8c001851d0035 0x1644173816d0006)) (q (w 0x6e03b88248007 0xd9c0b088e506fd 0x16a4528894b1692 0xd2c06540278b4e) (w 0xf04484847700f2 0x22042a78ad10bf6 0xe540148067024a 0x79449481bb004e)))) (q (q (q (w 0x26c4fd81d51296 0x7544a5835d0bd2 0xc50d8071137e 0x338423d808c8067) (w 0xf241f0886f185e 0x27ec04d842d0132 0xd62f48a1b13c2 0x80c51e895900e2)) (q (w 0x24a40dd803314a2 0x794013894b1466 0xa44df81d502ce 0xb9c013c0031436) (w 0x286c5278319164e 0x1cc21240338006 0x116c62380f68083 0x10b426e8837014a))) (q (q (w 0x29d454c8317110e 0x159c4b188d711be 0x17a404d89fb13c2 0x294403b85a70416) (w 0x25a024c0031436 0x25d460a867d1072 0x23b43b983730dae 0x21bc5f48a7d183e)) (q (w 0x27841e4842d10d6 0x26c4fd87071486 0x286c03b85a70bd2 0x28f2028c7510006) (w 0x11fc028805582da 0x154c2b180411212 0x12d452889fb0a9e 0x1244948109027e))))) (q (q (q (q (w 0x6a020c3951692 0x1dd446b8a75085a 0x4fc21280190082 0x26c4fd870713c2) (w 0x286c03b85a70bd2 0x42452887510006 0xe545a480491252 0x63c19b84e28033)) (q (w 0x55c255810109aa 0x6c2a782128037 0x2424072847f0dc6 0x1e4255812702ae) (w 0x1c1c08480190166 0x169c2f4809b13f6 0x1d440018a1b00ee 0x2d24024892914a2))) (q (q (w 0x152c5054019872a 0x286c5a48a510032 0x664fd83950006 0x4141c182571065) (w 0x11dc23f890913ba 0x10b453a88810bea 0x27ec1ca816d147a 0x1062f48a1b0136)) (q (w 0x29d4028c42d00a9 0x242423f85f51102 0x6ec024804100f2 0x17a404d89fb0ace) (w 0x286c00c894b0b52 0x23b453d40418006 0x17a404d805117d2 0x12650d894b0b52)))) (q (q (q (w 0x294202fc3951945 0x104494805f0092 0xf4200cc0030032 0x1c400c40418a52) (w 0x661738033137e 0x26fc52781d50981 0xce0018a1b0032 0x55c07286e30035)) (q (w 0x4fc05980790956 0x159c50589290212 0xdca00dc54f0abe 0x1dd446b8a9905b2) (w 0x29442d380770ea2 0xc50d83951692 0x46c019801b0e0e 0x286c26089bf0032))) (q (q (w 0x6617380190006 0x2c9c0ea84c1004d 0x9e4df80031436 0x1d2c2a781910035) (w 0x24a408480c501ae 0x23b44438a0b063e 0x26c1bd834906e6 0xc3c4df83950bd2)) (q (w 0x9c52785a70032 0x294403b89fb0a96 0x14200dc0031436 0x2eec00d894b0246) (w 0xdec1a4837311d2 0x152c1ca8027149e 0x27ec00c830f137e 0x1dc2d385e90136))))))))) (q (q (q (q (q (q (q (w 0xb9c0018a1b14a2 0xc6417380268037 0x9e0018a1b149e 0x9c18f80111251) (w 0x6e00c89bf0036 0x1f402081811415 0x6418f89290036 0xb9c01380031436)) (q (w 0xc7c494801114a2 0xb944df8019004e 0x6607e80308023 0x70c2b3819315ed) (w 0x9e03c80aa8037 0x10940e780190285 0x6651381770a4e 0x3294370840b0c15))) (q (q (w 0x16040bb8109007a 0x12a018ca270a4e 0x5441d2403380be 0x185c01c40418b66) (w 0x21743ee8adf057a 0x13fc1428a1710ce 0x64505849d01e6 0x286c52882bf0ea2)) (q (w 0x1c1c15380030276 0xc3c03889fb149e 0xe0c17e83471252 0x289c1ca838501c6) (w 0x28ca00cc9bf0022 0x59c2b681230422 0x2d2451e8a0b1296 0x24a400c816d009e)))) (q (q (q (w 0x38c52780031436 0x289c1ca807113f6 0x282a00cc9bf0022 0x1c400c80310066) (w 0x440018a1b137e 0x44513802305ca 0x462bf81408007 0xa00cc59f07c5)) (q (w 0x232001c2e719da 0x26ca018c59f0b4a 0x29c506403381c6 0xce0198a1c8073) (w 0x126508802d1455 0x1f82025c48f00dd 0xca465385a10846 0xe1748002809f))) (q (q (w 0x572019c0331421 0xdc01c4051808e 0xce1288033000e 0x26ca02fc047141d) (w 0x148406a406781de 0x9e0ad802680df 0x1484096807b0185 0x1ee03c813e80e7)) (q (w 0x29ec49f81871269 0x92402d800e80ff 0x1362938497009a 0x7a005c0030015) (w 0x7e4628a9907aa 0x16e00687fd02cd 0x106251855b0081 0x2ba02dc00300b5))))) (q (q (q (q (w 0x169c1a782bb0386 0x20618c855f09fa 0x65a02dc65100b5 0xc083872309ce) (w 0x22e18c85928113 0xb3a048c2ed1415 0xc16440978006 0x27e00180fa813b)) (q (w 0x45a050c0030215 0xc0ef40a58006 0x2ae00183da814f 0x112a057c003088d) (w 0xc15640b18006 0x31600183408187 0x113a063c0031641 0xc22c40cb8006))) (q (q (w 0x356001845e819b 0x11b206cc0030261 0xc23a40db8006 0x3a6001848481cb) (w 0x131a076c0030941 0xc26140ef8006 0x3e600184cc81e7 0x1a9a07dc00309b5)) (q (w 0xc26f40fd8006 0x406001811481ff 0x147a082c0030449 0xc13e41098006) (w 0x436001852a8217 0x342089c00302a5 0xc29d40d18006 0x45e001828a822b)))) (q (q (q (w 0x43a08ec0031835 0xc20e410f8006 0x49e001853e8243 0x10a05fc003017d) (w 0xc18340438006 0x4c600184ba8253 0x41a099c00306b5 0xc04341078006)) (q (w 0x36001800c810f 0x5a09ac0030329 0xc0c140178006 0x4f6001813c8273) (w 0x7820a6c00303cd 0xc05d41518006 0x54e0018dac8177 0x692060c0030181))) (q (q (w 0xc06441558006 0xe00180448193 0x7040cb809f0285 0x24d2022c18b01da) (w 0x2422076c94d01c6 0x11744fd40898112 0x674045814082af 0x17e02f8a0a8283)) (q (w 0x1aa024c049144d 0x1440a0415d8a16 0x344d84051833a 0x2c403881188283) (w 0x16c28b810f094e 0x24a43818e048233 0x58602d82ed1466 0x26ca0b1c7fd0231)))))) (q (q (q (q (q (w 0x26c20b1c16302e2 0x3e2048c1630122 0xec6ab80730dd2 0x3340018517025a) (w 0x16c25380b1021e 0x11629480448077 0x25a039cd730c41 0x25e05880a50272)) (q (w 0x7442a78b1900e5 0x31408980db002e 0x1ce0578a71020e 0x3172052c8070239) (w 0x26042fb88830d9e 0x3640ac40f98a12 0x7144a58909025a 0x47603889fa8227))) (q (q (w 0x2fc06280170195 0x316083854f0abe 0x32e08381bf0225 0x4fa062c0c5144d) (w 0x4b406c80b38166 0x31407c85af1296 0x244083811d0196 0x1c2c1a78a330e62)) (q (w 0x1ff4176878b144e 0x1ff408e40c580b6 0x185c05240d985da 0x29c4184896b0fa2) (w 0x220c07880eb00c2 0x11fc14a8165181e 0x14240e185610e12 0x11dc1414061873e)))) (q (q (q (w 0x27c0508375032e 0x5bc03c813f01ce 0x2940308908814b 0x28cc1cf85090e12) (w 0x16bc4a5805b025a 0x15840e180d901f2 0x14c3fe80c51252 0x244519834f0e62)) (q (w 0x1e2c1768a270e16 0x1cc05f406180b6 0x2fc42188109118e 0x26dc4da806f135e) (w 0x1cc43fe805b02ba 0x1be0308091137e 0x2d0a039c0d101a5 0x514278809f0142))) (q (q (w 0x16742d78935025a 0x148403e80731796 0x1ce48a8015136a 0x89c02781730179) (w 0x29c12d8803100e 0x94121830f01aa 0x25ac06d88871866 0x233c05f8aef0612)) (q (w 0x2fc42188109118e 0x26ec4db8073135e 0x24542b0815d002a 0x1bc3fe805b136a) (w 0x1844df873100a6 0x272027c41b0122 0x45c08781970272 0x3694276883080c3))))) (q (q (q (q (w 0x13e006804e80df 0x3bc02740738b26 0xbb44db404f80e6 0x26a039c05b1466) (w 0x1ffc6a9409180e2 0x1d1413281fd0826 0x40c088847f10e6 0x1c44fd842d0792)) (q (w 0x15542b280910856 0x14c03b85a709b2 0x24a40e18a430c1a 0x252c09189bf069e) (w 0x71c04d4091809e 0x48c048812509f6 0x43c03980771296 0xd3c08089290386))) (q (q (w 0x2460278037137e 0x7d42c380d500c1 0xd1423b89090146 0x26c01f88810bf6) (w 0xd3c048804513f6 0xdc49489bf0386 0x1dc2d3810f0202 0xf2a01fc05b009e)) (q (w 0x13c26c8a0b05da 0x13c05f8319007e 0x3a41a28088807f 0x16c03889fb0136) (w 0x24a42b381aa808b 0x23b400e8887008a 0x1dc2d3818705da 0x48200ec703009e)))) (q (q (q (w 0xd5453e806904aa 0x10c06780df118e 0x26fc52c874913c6 0x169c39784d91376) (w 0x1834029804f00ee 0x282a022c7030ea2 0x1141768081003a 0x13c039872f007e)) (q (w 0x1541768208803b 0x1a1200ecced003a 0x13c00e80bf006e 0x26fc01b89c0807f) (w 0xfc1bc8a0a80d3 0xfe027801d0632 0x3dc0cd801f135d 0x43c058804500fe))) (q (q (w 0x221c21788c51532 0x153c37e8751119e 0x231c53e81210aa6 0x99c03b872f1ab2) (w 0x29642d380cf13c6 0x26ec4db804309b2 0x14c00e82eb137e 0x7e02d803f009e)) (q (w 0x1cbc17a80811415 0x136400f838f009e 0x7200fc01d009e 0x4144e0403f85d6) (w 0x104a021c01f007e 0x18c0eb85b101ba 0x210c4498b0d17d2 0xd8416181f9114e))))))) (q (q (q (q (q (q (w 0xf24281860d0b4e 0x19744d78dc50d2a 0x26e438189bb1356 0xfc02d89b70c8e) (w 0x7c00e804f0086 0x7e0328a4e803b 0x7201fc6f51aad 0x70200ec06b001a)) (q (w 0x10e0a1814900ea 0x11602d82ed02a9 0x74022845d1465 0x140cb404580b6) (w 0xf5c0a88135001e 0x1628e8273015e 0x13e0a38c6b0359 0x18e28e812d01fe))) (q (q (w 0x4c3be84870821 0x5ec0af801381aa 0x147428d800501aa 0x3407789be80cb) (w 0xae015801c80e7 0x7401182ed00c9 0x3347168d5680cb 0x31c50580b1094e)) (q (w 0x54a03ac05b0a3a 0x8f40e584131012 0x1c0c30684831b4a 0x8e40a940778636) (w 0x22bc6148b15100a 0x3dc131867b1b4a 0x34342de85b500ee 0x225c1bb814b016a)))) (q (q (q (w 0x237440687f91532 0xe7c0b088e111ae 0xc6c0ab80750ada 0x24a403881b906a6) (w 0x1cc41768a431296 0x114015801d0046 0x2fc3db875100a6 0x123c213406580ca)) (q (w 0xecc2ce800f0f3a 0x23140098a99034e 0xe406a816902f6 0x147402b800504e6) (w 0x1c4071835d135e 0x5400e80bf01da 0x166c07081e2800b 0x25c2e382a90186))) (q (q (w 0xc6ab8a2502a2 0x2c4253810f0252 0x24544d781271362 0x8c006851d00e2) (w 0x1402d8767002a 0x1cc392801d0046 0x18c022802b00ca 0x19a001c01d0046)) (q (w 0x8c0018a1b05da 0x2cd40004003803a 0x7400187470156 0x149c08780428007) (w 0x21c0388da8800b 0x149c0088deb09ae 0x7a008c05b021e 0x4e26c85e90066))))) (q (q (q (q (w 0x245200fc00d1269 0xe2c00e402b801a 0x136401b80108067 0x2cbc1e284e48073) (w 0x4c412f80b90936 0x53c3ff8a7d1776 0x23a42a7855b0ade 0x208c2ca88ef11ce)) (q (w 0x48c10781b9042e 0x252c1a7831b0b76 0xbb4521892902ae 0x2fc3a887030f6e) (w 0x2c4002803d0072 0x74011872f008a 0xe6001803300a6 0xbb4505818902ad))) (q (q (w 0x7400180330072 0xe600e802319da 0x26bc00f85071541 0x8c00e800d000a) (w 0x344df4043803a 0x4c0198042808b 0x1c0a0801d008a 0x33b401c8003008a)) (q (w 0x36e2001c01d0046 0x3fc027812f0142 0x4e02d8568800f 0xc000808f14a1) (w 0x1f4551400185da 0x1b449485a9006a 0x44091810100d6 0xa401b80c71296)))) (q (q (q (w 0x18bc00084d912b2 0xc25a80bf0026 0x36742ef81368003 0xec0878a1f021a) (w 0x36740bc40118006 0x760018a51021a 0x16c08a8151007d 0x6342df805c8053)) (q (w 0x30c09e8235015a 0x3ec04e812b005e 0x72017c061022a 0x40088037018e) (w 0x3a000c0bf096a 0x9a40a687a5010a 0x1d0405780c90182 0x2944317839706e2))) (q (q (w 0x2944072800300b6 0x402f805105da 0x4ba000c003017e 0x17f409f847719b6) (w 0x292007c0cb020e 0xfb411d4011825a 0x974143869b0cfa 0x2a41bb88171166)) (q (w 0x17f4008894b069a 0x3c494831b0386 0xa54484816f00f2 0x211444188a10042) (w 0xe7c2848133106a 0x27ec08c805f0abe 0x1c0c02987c300e2 0x286c52180130002)))))) (q (q (q (q (q (w 0x3e00182ed0e6a 0x3c024851d000d 0x1e00182ed1436 0x11e4046803107c9) (w 0x46058803c801f 0xaa412c823f0671 0x1674272401d80b6 0x229c301849b17d2)) (q (w 0x1a841c4824b144a 0x2c431789590d26 0x27ec1e4804b14a2 0x6a010c00300b6) (w 0x6e3e185a5079e 0x2ca00bc017005d 0x42a005c1070016 0x24240e28c2f0b3a))) (q (q (w 0xdac114802701ae 0xc528815b0176 0x2c08d8425012e 0x30c079402793f6) (w 0x8435e80b702fa 0x16c094862f0096 0xa44a5801d0246 0x31c058801d800a)) (q (w 0x27ec04d84ff00be 0x4c30684fb00e2 0xbb400380010ece 0x102421640218006) (w 0x16a4642809900de 0x13643068123037e 0x1f0c4fd862f12b2 0x46c03d40298006)))) (q (q (q (w 0x1dd414a84e11212 0x229c53e8be9110e 0x64037808d1142 0xc3c2b3801b0386) (w 0x252c01380171252 0x183402987c30052 0x256426c80010e06 0x4c0108a510c5e)) (q (w 0x1c03889fb0792 0x5e00182ed021e 0x5c03585270039 0x1d9c30680b1021e) (w 0xbb403880070002 0x15b407e40178026 0x2bbc20c881b004a 0xb6c41681991142))) (q (q (w 0x127402c80f5023e 0x1c44fd801700be 0x4009860d0042 0x15400182ed000e) (w 0x270a000cced05da 0xc0008007801a 0x43c57a81488027 0x17c00089af00fa)) (q (w 0x7a00bc00d0006 0x307408d81230016 0x26e43068da50062 0xdc4f5801502da) (w 0x44db802d012a 0x1a4029805b0006 0x2df44638a71012a 0x44db8d59118a))))) (q (q (q (q (w 0xb409d80150a1e 0x3a005c05b0026 0xc30680091b4a 0xb404a850f0412) (w 0x17c402d8001136e 0x2df45fd800b122a 0x23144678a7114ea 0x26dc0348d59118e)) (q (w 0x4ec287801500a6 0x4009802d012a 0x4022800d00b6 0x26001805f002e) (w 0x26e404685b91839 0x5b404181230082 0x1401588f9126a 0x23145be804d0022))) (q (q (w 0x26dc0348093118e 0x27ac00a8053136a 0x4c0168095006e 0x3402d80030002) (w 0xc004805f002e 0x112002c001008a 0x1425a80470002 0x1ff4000cced0026)) (q (w 0x261758000800b 0x2003c003000e 0x313c022400b85de 0x1e00480070016) (w 0x1e00380090281 0x1e32005c0ef0009 0x315c4d789c30156 0x26dc04587670366)))) (q (w 0x26cc00286471372 0x400380090016 0x4011800300b6 0x1a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h27 h28 h76 h80 h81 h91 h116 h120 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3470,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,Z4114,Z969,Z969⟩,Z1848,Z2472⟩,⟨⟨Z261,Z3758,Z261,Z261⟩,Z1182,(R Z2034 u56 56),(R Z2777 u56 56)⟩,⟨⟨Z492,Z3907,Z492,Z492⟩,(R u85 Z1482 85),Z2226,(R u57 Z2950 57)⟩,⟨⟨Z695,Z4026,Z695,Z695⟩,(R (R Z1656 u80 80) u128 128),Z2368,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1034 116),Z4133,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u101 Z1896 101),(R Z2567 u52 52)⟩,⟨⟨Z309,Z3786,Z309,Z309⟩,(R u120 Z1227 120),(R u57 Z2074 57),(R u120 Z2840 120)⟩,⟨⟨(R u27 Z529 27),Z3952,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1520,(R u76 Z2258 76),(R u121 Z2982 121)⟩,⟨⟨Z749,Z4044,Z749,Z749⟩,Z1727,Z2385,Z3237⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨(R u21 Z1082 21),Z4153,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u101 Z1935 101),(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨Z386,Z3840,Z386,Z386⟩,Z1320,Z2141,(R u57 Z2915 57)⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z3972,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,Z1545,(R u101 Z2310 101),(R u121 Z3037 121)⟩,⟨⟨Z792,Z4077,Z792,Z792⟩,Z1763,Z2409,Z3277⟩⟩,⟨⟨⟨Z148,Z3710,Z148,Z148⟩,(R u21 Z1132 21),(R u101 Z1985 101),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨(R u65 Z449 65),Z3879,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u27 Z1358 27),Z2194,(R u121 Z2933 121)⟩,⟨⟨Z654,Z3999,Z654,Z654⟩,Z1583,Z2342,(R u121 Z3143 121)⟩,⟨⟨Z920,Z4097,Z920,Z920⟩,Z1809,Z2429,Z3349⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3496,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z989,Z4119,Z989,Z989⟩,(R u116 Z1856 116),(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z284,Z3763,Z284,Z284⟩,Z1213,Z2046,(R u120 Z2794 120)⟩,⟨⟨(R u76 Z498 76),Z3915,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u85 Z1490 85),Z2234,(R u57 Z2954 57)⟩,⟨⟨Z705,Z4031,Z705,Z705⟩,(R u37 (R u1 Z1666 1) 37),Z2372,(R Z3210 u128 128)⟩⟩,⟨⟨⟨Z61,Z3578,Z61,Z61⟩,⟨(R u85 Z1060 85),Z4139,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1905,(R u116 Z2583 116)⟩,⟨⟨Z334,Z3792,Z334,Z334⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2096 121),Z2852⟩,⟨⟨(R u76 Z542 76),Z3958,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1530,(R u76 Z2264 76),(R u57 Z3002 57)⟩,⟨⟨Z768,Z4049,Z768,Z768⟩,Z1735,Z2389,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z113,Z3656,Z113,Z113⟩,⟨(R u85 Z1103 85),Z4159,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1939 101),(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨(R Z403 u80 80),Z3860,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1335 u92 92),Z2160,(R u57 Z2920 57)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z3976,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,Z1553,(R u101 Z2320 101),(R Z3073 u52 52)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4081,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1773,Z2414,Z3318⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3716,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1145 21),(R u101 Z1995 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z465,Z3883,Z465,Z465⟩,(R u28 (R u27 Z1398 27) 28),Z2202,(R u121 Z2938 121)⟩,⟨⟨(R Z666 u69 69),Z4006,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1595,Z2346,Z3160⟩,⟨⟨Z926,Z4101,Z926,Z926⟩,Z1814,Z2435,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1000 28),Z4124,(R u28 Z1000 28),(R u28 Z1000 28)⟩,Z1866,(R u121 Z2516 121)⟩,⟨⟨Z289,Z3774,Z289,Z289⟩,(R u120 Z1217 120),(R u120 Z2053 120),Z2804⟩,⟨⟨Z502,Z3943,Z502,Z502⟩,Z1504,Z2250,(R u121 Z2974 121)⟩,⟨⟨(R Z720 u80 80),Z4036,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u101 (R u65 Z1692 65) 101),Z2376,Z3220⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1068 85),Z4143,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 Z1911 37),Z2606⟩,⟨⟨Z346,Z3821,Z346,Z346⟩,(R (R Z1282 u81 81) u91 91),(R u121 Z2109 121),(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨Z551,Z3963,Z551,Z551⟩,Z1537,(R u76 Z2269 76),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z773 u80 80),Z4068,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1752,Z2394,Z3263⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1107 85),Z4166,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1959 37),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨(R u1 Z408 1),Z3864,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1340 u92 92),Z2166,(R u57 Z2925 57)⟩,⟨⟨Z622,Z3981,Z622,Z622⟩,Z1562,Z2330,(R u57 Z3106 57)⟩,⟨⟨Z883,Z4085,Z883,Z883⟩,Z1785,Z2418,Z3325⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3722,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1159 85),(R u101 Z1999 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z477,Z3896,Z477,Z477⟩,(R u28 Z1407 28),Z2218,(R u121 Z2942 121)⟩,⟨⟨Z671,Z4017,Z671,Z671⟩,Z1606,Z2356,Z3179⟩,⟨⟨(R Z931 u81 81),Z4105,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1833,Z2444,Z3420⟩⟩⟩,⟨⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨(R u116 Z1025 116),Z4128,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 Z1891 101),(R Z2562 u52 52)⟩,⟨⟨(R Z298 u69 69),Z3780,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1222,Z2059,(R Z2829 u56 56)⟩,⟨⟨Z510,Z3948,Z510,Z510⟩,Z1515,Z2254,(R u121 Z2978 121)⟩,⟨⟨Z727,Z4040,Z727,Z727⟩,Z1712,Z2380,Z3233⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1077 21),Z4148,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1931,(R Z2618 u52 52)⟩,⟨⟨Z353,Z3833,Z353,Z353⟩,(R u28 Z1299 28),Z2135,(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R u76 Z595 76),Z3968,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1541,(R u37 Z2290 37),(R u121 Z3026 121)⟩,⟨⟨Z780,Z4072,Z780,Z780⟩,Z1758,Z2400,Z3270⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R u116 Z2688 116)⟩,⟨⟨(R u65 Z441 65),Z3874,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u28 (R u27 Z1347 27) 28),Z2170,(R u57 Z2929 57)⟩,⟨⟨Z647,Z3990,Z647,Z647⟩,(R u27 Z1570 27),Z2336,(R u57 Z3118 57)⟩,⟨⟨Z900,Z4089,Z900,Z900⟩,Z1796,Z2425,Z3331⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3737,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1169 85),Z2016,Z2753⟩,⟨⟨(R u76 Z486 76),Z3903,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u21 Z1449 21),Z2222,Z2946⟩,⟨⟨Z678,Z4022,Z678,Z678⟩,Z1634,Z2362,Z3184⟩,⟨⟨(R u27 Z945 27),Z4109,(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z1842 u52 52),Z2459,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z972,Z4115,Z972,Z972⟩,(R u116 Z1850 116),(R Z2482 u128 128)⟩,⟨⟨Z262,Z3759,Z262,Z262⟩,Z1194,Z2042,(R u120 Z2790 120)⟩,⟨⟨Z495,Z3908,Z495,Z495⟩,(R u85 Z1484 85),Z2228,(R u57 Z2951 57)⟩,⟨⟨Z696,Z4027,Z696,Z696⟩,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2369,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1036 u92 92),Z4134,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1898 101),(R u116 Z2571 116)⟩,⟨⟨(R Z323 u5 5),Z3787,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1228 120),(R u57 Z2076 57),(R u120 Z2841 120)⟩,⟨⟨(R u27 Z531 27),Z3953,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1521,(R u76 Z2259 76),Z2999⟩,⟨⟨Z762,Z4045,Z762,Z762⟩,Z1728,Z2386,Z3256⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3652,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1083 21),Z4156,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1936 101),(R u116 Z2675 116)⟩,⟨⟨(R Z400 u80 80),Z3854,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1331,Z2142,(R u57 Z2916 57)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z3973,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,Z1546,(R u101 Z2311 101),(R u121 Z3039 121)⟩,⟨⟨Z793,Z4078,Z793,Z793⟩,Z1765,Z2411,Z3280⟩⟩,⟨⟨⟨Z154,Z3712,Z154,Z154⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R u116 Z2693 116)⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1367 27),Z2195,(R u121 Z2934 121)⟩,⟨⟨Z656,Z4001,Z656,Z656⟩,Z1587,Z2343,(R u121 Z3144 121)⟩,⟨⟨Z921,Z4098,Z921,Z921⟩,Z1811,Z2430,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3509,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z991 28),Z4121,(R u28 Z991 28),(R u28 Z991 28)⟩,Z1857,(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z286,Z3764,Z286,Z286⟩,Z1214,(R u120 Z2047 120),(R u120 Z2795 120)⟩,⟨⟨(R u76 Z499 76),Z3916,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u85 Z1493 85),Z2235,(R u57 Z2955 57)⟩,⟨⟨Z707,Z4032,Z707,Z707⟩,(R u37 (R u1 Z1672 1) 37),Z2373,Z3211⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1062 85),Z4140,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1906 37),Z2586⟩,⟨⟨Z335,Z3810,Z335,Z335⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2100 121),Z2858⟩,⟨⟨(R u76 Z543 76),Z3959,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1532,(R u76 Z2265 76),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z769,Z4065,Z769,Z769⟩,Z1737,Z2390,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1104 85),Z4160,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1940 101),(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨(R Z404 u80 80),Z3861,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1336 u92 92),Z2161,(R u57 Z2921 57)⟩,⟨⟨Z618,Z3978,Z618,Z618⟩,(R u27 Z1558 27),(R u101 Z2322 101),(R u116 Z3086 116)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4082,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1774,Z2415,Z3319⟩⟩,⟨⟨⟨Z174,Z3718,Z174,Z174⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z466,Z3884,Z466,Z466⟩,(R u28 (R u27 Z1399 27) 28),Z2203,(R u121 Z2939 121)⟩,⟨⟨(R Z668 u69 69),Z4011,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1599,Z2347,Z3166⟩,⟨⟨Z927,Z4102,Z927,Z927⟩,Z1818,Z2437,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1003 28),Z4125,(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2537 u81 81)⟩,⟨⟨Z290,Z3775,Z290,Z290⟩,(R u120 Z1218 120),(R u120 Z2054 120),Z2806⟩,⟨⟨Z503,Z3944,Z503,Z503⟩,Z1507,Z2251,(R u121 Z2975 121)⟩,⟨⟨(R Z721 u80 80),Z4037,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u101 (R u65 Z1698 65) 101),Z2377,Z3221⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1073 85),Z4145,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1912 37),Z2607⟩,⟨⟨(R Z347 u69 69),Z3824,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1288,Z2112,(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨Z556,Z3964,Z556,Z556⟩,Z1538,Z2270,(R u57 Z3013 57)⟩,⟨⟨(R Z774 u80 80),Z4069,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1753,Z2395,Z3265⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3668,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1108 85),Z4167,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1960 37),(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨(R u1 Z411 1),Z3866,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 (R u27 Z1342 27) 28),Z2167,(R u57 Z2926 57)⟩,⟨⟨(R Z643 u5 5),Z3983,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1563,Z2332,(R u57 Z3111 57)⟩,⟨⟨Z896,Z4086,Z896,Z896⟩,Z1787,Z2420,Z3327⟩⟩,⟨⟨⟨Z179,Z3724,Z179,Z179⟩,(R u85 Z1166 85),(R u101 Z2000 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z478,Z3897,Z478,Z478⟩,(R u28 Z1409 28),Z2219,(R u121 Z2943 121)⟩,⟨⟨Z672,Z4019,Z672,Z672⟩,Z1609,Z2358,Z3180⟩,⟨⟨(R Z932 u81 81),Z4106,(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1839 u52 52),Z2456,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,Z4130,Z1027,Z1027⟩,(R u101 Z1892 101),(R Z2563 u52 52)⟩,⟨⟨Z300,Z3782,Z300,Z300⟩,(R u120 Z1223 120),Z2064,(R Z2830 u56 56)⟩,⟨⟨Z512,Z3949,Z512,Z512⟩,Z1516,Z2255,(R u121 Z2979 121)⟩,⟨⟨Z737,Z4041,Z737,Z737⟩,Z1723,Z2381,Z3234⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1078 21),Z4149,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1932 101),(R Z2619 u52 52)⟩,⟨⟨Z378,Z3835,Z378,Z378⟩,(R u28 Z1300 28),Z2138,(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨(R u76 Z600 76),Z3969,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1542,Z2299,(R u121 Z3027 121)⟩,⟨⟨Z781,Z4073,Z781,Z781⟩,Z1760,Z2401,Z3271⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u37 Z1970 37),(R u116 Z2689 116)⟩,⟨⟨(R u65 Z443 65),Z3875,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u28 (R u27 Z1349 27) 28),Z2191,(R u121 Z2930 121)⟩,⟨⟨Z648,Z3993,Z648,Z648⟩,(R u27 Z1571 27),Z2339,(R u121 Z3132 121)⟩,⟨⟨Z901,Z4090,Z901,Z901⟩,Z1799,Z2426,Z3333⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3739,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1170 85),Z2022,Z2770⟩,⟨⟨(R u76 Z488 76),Z3904,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1470,Z2223,(R u57 Z2947 57)⟩,⟨⟨Z683,Z4023,Z683,Z683⟩,(R (R Z1653 u80 80) u92 92),Z2365,Z3201⟩,⟨⟨(R u27 Z954 27),Z4111,(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z1843 u52 52),Z2460,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z983 u81 81) u91 91),Z4116,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,Z1851,(R (R Z2484 u80 80) u128 128)⟩,⟨⟨Z264,Z3760,Z264,Z264⟩,Z1196,(R u120 Z2043 120),(R u120 Z2791 120)⟩,⟨⟨(R u76 Z496 76),Z3909,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u85 Z1487 85),Z2229,(R u57 Z2952 57)⟩,⟨⟨Z697,Z4028,Z697,Z697⟩,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2370,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1049 21),Z4136,(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R u101 Z1901 101),(R u116 Z2579 116)⟩,⟨⟨Z331,Z3789,Z331,Z331⟩,Z1235,(R u57 Z2080 57),(R u120 Z2842 120)⟩,⟨⟨(R u27 Z532 27),Z3954,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1527,Z2261,(R u57 Z3000 57)⟩,⟨⟨Z763,Z4047,Z763,Z763⟩,Z1729,Z2387,Z3257⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3653,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1085 21),Z4157,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1937 101),(R u116 Z2677 116)⟩,⟨⟨(R Z401 u80 80),Z3858,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1332,Z2143,(R u57 Z2917 57)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z3974,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1550,(R u101 Z2313 101),(R Z3050 u91 91)⟩,⟨⟨Z797,Z4079,Z797,Z797⟩,Z1770,Z2412,Z3283⟩⟩,⟨⟨⟨Z160,Z3713,Z160,Z160⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R u116 Z2697 116)⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,(R u28 (R u27 Z1395 27) 28),Z2196,(R u121 Z2935 121)⟩,⟨⟨Z657,Z4003,Z657,Z657⟩,Z1588,Z2344,Z3155⟩,⟨⟨Z923,Z4099,Z923,Z923⟩,Z1812,Z2432,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z4122,Z992,Z992⟩,(R u116 Z1860 116),(R u57 Z2490 57)⟩,⟨⟨Z287,Z3769,Z287,Z287⟩,(R u120 Z1215 120),Z2048,Z2796⟩,⟨⟨(R u76 Z500 76),Z3917,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1496,Z2237,(R u57 Z2956 57)⟩,⟨⟨(R Z718 u80 80),Z4033,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u37 (R u1 Z1677 1) 37),Z2374,Z3213⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1064 85),Z4141,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1907 37),Z2592⟩,⟨⟨Z343,Z3817,Z343,Z343⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R u76 Z545 76),Z3960,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1533,(R u76 Z2267 76),(R u57 Z3010 57)⟩,⟨⟨(R Z771 u80 80),Z4066,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1749,Z2391,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1105 85),Z4161,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u101 Z1941 101),(R u116 Z2681 116)⟩,⟨⟨(R Z405 u80 80),Z3862,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1337 u92 92),Z2164,(R u57 Z2923 57)⟩,⟨⟨Z619,Z3979,Z619,Z619⟩,(R u27 Z1559 27),Z2325,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4083,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1775,Z2416,Z3321⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3719,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z469,Z3885,Z469,Z469⟩,(R u28 (R u27 Z1401 27) 28),Z2214,(R u121 Z2940 121)⟩,⟨⟨(R Z669 u69 69),Z4013,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1600 u91 91),Z2348,Z3172⟩,⟨⟨Z929,Z4103,Z929,Z929⟩,Z1819,Z2438,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3525,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1006 28),Z4126,(R u28 Z1006 28),(R u28 Z1006 28)⟩,(R u101 Z1889 101),Z2541⟩,⟨⟨Z291,Z3776,Z291,Z291⟩,Z1219,(R u120 Z2056 120),Z2823⟩,⟨⟨Z504,Z3946,Z504,Z504⟩,Z1510,Z2252,(R u121 Z2976 121)⟩,⟨⟨(R Z723 u80 80),Z4038,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u101 (R u65 Z1703 65) 101),Z2378,Z3231⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z4146,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,(R u37 Z1913 37),(R Z2615 u52 52)⟩,⟨⟨(R Z349 u69 69),Z3825,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1294,Z2117,(R u120 Z2895 120)⟩,⟨⟨(R Z564 u91 91),Z3966,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1539,Z2276,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z775 u80 80),Z4070,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1755,Z2398,Z3267⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u28 (R u27 Z1344 27) 28),Z2168,(R u57 Z2927 57)⟩,⟨⟨(R Z644 u5 5),Z3987,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u27 Z1566 27),Z2333,(R u57 Z3112 57)⟩,⟨⟨Z898,Z4087,Z898,Z898⟩,Z1788,Z2421,Z3328⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3733,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1167 85),Z2009,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z479,Z3900,Z479,Z479⟩,(R u28 Z1412 28),Z2220,(R u121 Z2944 121)⟩,⟨⟨Z674,Z4020,Z674,Z674⟩,(R u28 Z1618 28),Z2359,Z3181⟩,⟨⟨(R Z934 u81 81),Z4107,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1840,Z2457,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1028 116),Z4131,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u101 Z1894 101),(R Z2564 u52 52)⟩,⟨⟨Z305,Z3783,Z305,Z305⟩,Z1225,(R u57 Z2067 57),(R u120 Z2837 120)⟩,⟨⟨(R u27 Z524 27),Z3950,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1518,(R u76 Z2256 76),(R u121 Z2980 121)⟩,⟨⟨Z740,Z4042,Z740,Z740⟩,Z1724,Z2382,Z3235⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1080 21),Z4151,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1933 101),(R u116 Z2626 116)⟩,⟨⟨Z383,Z3837,Z383,Z383⟩,Z1313,Z2139,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u76 Z606 76),Z3970,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1543,(R u101 Z2304 101),(R u121 Z3028 121)⟩,⟨⟨Z786,Z4074,Z786,Z786⟩,Z1761,Z2402,Z3274⟩⟩,⟨⟨⟨Z139,Z3707,Z139,Z139⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨(R u65 Z446 65),Z3876,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u27 Z1353 27),Z2192,(R u121 Z2931 121)⟩,⟨⟨Z650,Z3995,Z650,Z650⟩,(R u27 Z1572 27),Z2340,(R u121 Z3137 121)⟩,⟨⟨Z903,Z4092,Z903,Z903⟩,Z1800,Z2427,Z3339⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3752,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1171 85),Z2024,Z2771⟩,⟨⟨(R u76 Z489 76),Z3905,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u85 Z1475 85),Z2224,(R u57 Z2948 57)⟩,⟨⟨Z684,Z4024,Z684,Z684⟩,(R (R Z1654 u92 92) u128 128),Z2366,Z3204⟩,⟨⟨(R u27 Z956 27),Z4112,(R u27 Z956 27),(R u27 Z956 27)⟩,(R Z1844 u52 52),Z2461,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z988 u81 81) u91 91),Z4117,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,(R u116 Z1854 116),(R (R Z2485 u80 80) u128 128)⟩,⟨⟨(R Z270 u5 5),Z3762,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1205 u56 56),(R u120 Z2045 120),(R u120 Z2793 120)⟩,⟨⟨(R u76 Z497 76),Z3913,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u85 Z1488 85),Z2231,(R u57 Z2953 57)⟩,⟨⟨Z703,Z4029,Z703,Z703⟩,Z1659,Z2371,Z3209⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3577,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4138,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 (R Z1904 u69 69) 101),(R u116 Z2580 116)⟩,⟨⟨Z333,Z3791,Z333,Z333⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2093 121),Z2850⟩,⟨⟨(R u76 Z539 76),Z3956,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1529,(R u76 Z2262 76),(R u57 Z3001 57)⟩,⟨⟨Z765,Z4048,Z765,Z765⟩,Z1732,Z2388,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3654,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1086 21),Z4158,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 Z1938 101),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨Z402,Z3859,Z402,Z402⟩,Z1333,Z2155,(R u57 Z2919 57)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z3975,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,Z1551,(R u101 Z2317 101),Z3052⟩,⟨⟨(R Z798 u12 12),Z4080,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1771,Z2413,Z3317⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3715,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1144 21),(R u101 Z1988 101),Z2700⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,(R u28 (R u27 Z1396 27) 28),Z2200,(R u121 Z2937 121)⟩,⟨⟨(R Z665 u69 69),Z4005,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1589,Z2345,Z3158⟩,⟨⟨Z924,Z4100,Z924,Z924⟩,Z1813,Z2434,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z994 28),Z4123,(R u28 Z994 28),(R u28 Z994 28)⟩,(R u116 Z1864 116),Z2511⟩,⟨⟨Z288,Z3773,Z288,Z288⟩,Z1216,(R u120 Z2051 120),Z2797⟩,⟨⟨(R u76 Z501 76),Z3940,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1500,Z2240,(R u121 Z2973 121)⟩,⟨⟨(R Z719 u80 80),Z4035,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u37 (R u1 Z1678 1) 37),Z2375,Z3219⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1066 85),Z4142,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1908 37),Z2594⟩,⟨⟨Z344,Z3820,Z344,Z344⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u120 Z2889 120)⟩,⟨⟨(R u76 Z547 76),Z3961,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1536,(R u76 Z2268 76),(R u57 Z3011 57)⟩,⟨⟨(R Z772 u80 80),Z4067,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1751,Z2392,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1106 85),Z4165,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1958,(R u116 Z2682 116)⟩,⟨⟨Z406,Z3863,Z406,Z406⟩,(R Z1338 u92 92),Z2165,(R u57 Z2924 57)⟩,⟨⟨Z621,Z3980,Z621,Z621⟩,(R u27 Z1560 27),Z2329,Z3105⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4084,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1782,Z2417,Z3322⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3721,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1158 85),(R u101 Z1998 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z476,Z3886,Z476,Z476⟩,(R u28 (R u27 Z1403 27) 28),Z2217,(R u121 Z2941 121)⟩,⟨⟨(R Z670 u69 69),Z4015,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1605 u91 91),Z2349,Z3173⟩,⟨⟨(R Z930 u81 81),Z4104,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1820,Z2443,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3550,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z1012 u52 52),Z4127,(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u101 Z1890 101),Z2548⟩,⟨⟨(R Z296 u69 69),Z3778,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1221 120),(R u120 Z2057 120),Z2824⟩,⟨⟨Z505,Z3947,Z505,Z505⟩,Z1513,(R u76 Z2253 76),(R u121 Z2977 121)⟩,⟨⟨Z724,Z4039,Z724,Z724⟩,(R u101 (R u65 Z1704 65) 101),Z2379,Z3232⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z4147,Z1076,Z1076⟩,(R u37 Z1915 37),(R Z2616 u52 52)⟩,⟨⟨(R Z352 u69 69),Z3830,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1296,Z2121,(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R u76 Z593 76),Z3967,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1540,(R u37 Z2278 37),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z779,Z4071,Z779,Z779⟩,Z1756,Z2399,Z3268⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R u37 Z1962 37),(R u116 Z2687 116)⟩,⟨⟨(R u65 Z437 65),Z3873,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 (R u27 Z1346 27) 28),Z2169,(R u57 Z2928 57)⟩,⟨⟨Z645,Z3989,Z645,Z645⟩,Z1569,Z2335,(R u57 Z3117 57)⟩,⟨⟨Z899,Z4088,Z899,Z899⟩,Z1791,Z2424,Z3329⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3735,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1168 85),Z2011,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z480 u12 12),Z3901,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1447,Z2221,(R u121 Z2945 121)⟩,⟨⟨Z677,Z4021,Z677,Z677⟩,Z1630,Z2361,Z3183⟩,⟨⟨Z936,Z4108,Z936,Z936⟩,(R Z1841 u52 52),Z2458,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3569,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1031 116),Z4132,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u101 Z1895 101),(R Z2565 u52 52)⟩,⟨⟨Z308,Z3784,Z308,Z308⟩,(R u120 Z1226 120),(R u57 Z2070 57),(R u120 Z2838 120)⟩,⟨⟨(R u27 Z528 27),Z3951,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1519,Z2257,(R u121 Z2981 121)⟩,⟨⟨Z747,Z4043,Z747,Z747⟩,Z1726,Z2383,Z3236⟩⟩,⟨⟨⟨Z87,Z3644,Z87,Z87⟩,⟨(R u21 Z1081 21),Z4152,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1934 101),Z2646⟩,⟨⟨Z385,Z3839,Z385,Z385⟩,Z1319,Z2140,(R u57 Z2914 57)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3971,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1544,(R u101 Z2307 101),(R u121 Z3036 121)⟩,⟨⟨Z787,Z4076,Z787,Z787⟩,Z1762,Z2406,Z3276⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,(R u21 Z1131 21),(R u37 Z1974 37),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u27 Z1355 27),Z2193,(R u121 Z2932 121)⟩,⟨⟨Z651,Z3997,Z651,Z651⟩,Z1582,Z2341,(R u121 Z3138 121)⟩,⟨⟨Z904,Z4094,Z904,Z904⟩,Z1808,Z2428,Z3341⟩⟩,⟨⟨⟨Z190,Z3756,Z190,Z190⟩,Z1180,Z2029,(R Z2776 u56 56)⟩,⟨⟨Z491,Z3906,Z491,Z491⟩,(R u85 Z1481 85),Z2225,(R u57 Z2949 57)⟩,⟨⟨Z694,Z4025,Z694,Z694⟩,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2367,(R Z3205 u128 128)⟩,⟨⟨Z968,Z4113,Z968,Z968⟩,Z1846,Z2466,Z3467⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
