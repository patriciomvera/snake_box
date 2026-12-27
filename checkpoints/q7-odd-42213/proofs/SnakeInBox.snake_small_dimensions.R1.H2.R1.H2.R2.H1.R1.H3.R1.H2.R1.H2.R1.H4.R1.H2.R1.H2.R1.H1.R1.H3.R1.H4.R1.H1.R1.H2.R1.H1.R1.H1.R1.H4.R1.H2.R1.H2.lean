import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2720288 : Store4 := (node (node (node (node (node (lf 57349) (lf 94905178124558541550665754) (lf 51133398294557) (lf 3178773)) (node (lf 44531361898505) (lf 125907840344261) (lf 9371954918370892693662) (lf 3391859)) (node (lf 10478164998020038606868) (lf 1053962173398220994) (lf 893035) (lf 125354929586206)) (node (lf 8560081976655523119240) (lf 102762974726248130400632852) (lf 1126035161941164210) (lf 14362001475))) (node (node (lf 4630683653) (lf 106115557138605) (lf 121510733455517) (lf 3211591)) (node (lf 14295408787) (lf 56630687899719) (lf 1053968771944571074) (lf 3359103)) (node (lf 1302685) (lf 14832738445) (lf 15906480301) (lf 15435874339)) (node (lf 7315365933) (lf 12617996332616565440534) (lf 8523833435) (lf 125357748158536))) (node (node (lf 13355835527) (lf 106115691405471) (lf 1826911) (lf 3490133)) (node (lf 10671546515) (lf 8486466157489772093634) (lf 1062977070777794724) (lf 123154966773776)) (node (lf 417827) (lf 1712209) (lf 140203773452463) (lf 1925288)) (node (lf 16040452263) (lf 53332287332425) (lf 139105000063196) (lf 138552827412566))) (node (node (lf 11342585993) (lf 581699) (lf 140202833862875) (lf 3375461)) (node (lf 1269787) (lf 8560262142083443769540) (lf 9076870067985174806694) (lf 125354795368476)) (node (lf 1368103) (lf 8265082710607389065360) (lf 1007699) (lf 1572931)) (node (lf 12550840499) (lf 104576584825608357357961242) (lf 1148553160883421374) (lf 16913358972)))) (node (node (node (lf 1106053) (lf 12819325107) (lf 53332555767837) (lf 3522847)) (node (lf 10134659219) (lf 125907571875973) (lf 106390194929471084095537232) (lf 3424633)) (node (lf 12684861595) (lf 7315529805) (lf 1958123) (lf 138549069316126)) (node (lf 385059) (lf 121510599237781) (lf 8389566565) (lf 15302418532))) (node (node (lf 11074183301) (lf 139101174472861) (lf 139103322218701) (lf 3424585)) (node (lf 14295474325) (lf 98531217785703672605851654) (lf 107598678076773038304280612) (lf 3506559)) (node (lf 1843359) (lf 7449747535) (lf 69826438291535) (lf 17046683683)) (node (lf 12684992677) (lf 8191327264458147414166) (lf 16980598971) (lf 139651399532616))) (node (node (lf 7305658333200028598407) (lf 140200686117023) (lf 53332690001999) (lf 3424599)) (node (lf 14429642887) (lf 1646665) (lf 61029808365639) (lf 139647641436176)) (node (lf 99517413531813) (lf 53331750395921) (lf 16040730801) (lf 1474627)) (node (lf 8781505959783715618958) (lf 123709622509781) (lf 139104060407996) (lf 15033262176))) (node (node (lf 24740957921293) (lf 1630403) (lf 140202833862863) (lf 3539301)) (node (lf 87421711769747) (lf 8560262142083443769480) (lf 7047274569) (lf 138548935098396)) (node (lf 127005338443943) (lf 5704933395) (lf 679987) (lf 14362869846)) (node (lf 103915996881045) (lf 14832853147) (lf 8658083937) (lf 103915996881045)))) (node (node (node (lf 1597575) (lf 1548349) (lf 68725718556749) (lf 3309867)) (node (lf 12013723795) (lf 125908377182341) (lf 12987084341976316444752) (lf 3187075)) (node (lf 10551960982613777399830) (lf 100344827939109294114897932) (lf 68726792429645) (lf 1572899)) (node (lf 1925293) (lf 972894631594852500) (lf 17114783959) (lf 1925315))) (node (node (lf 1105927) (lf 7084401006900703232156) (lf 121510330736797) (lf 3195211)) (node (lf 117108525670533) (lf 113812943986823) (lf 125909316706469) (lf 9663963152)) (node (lf 1843357) (lf 14966989007) (lf 13503584176538449985582) (lf 1597608)) (node (lf 1433647) (lf 9076798001593970114710) (lf 2072701) (lf 126458065109076))) (node (node (lf 110510650499207) (lf 1144019871287689390) (lf 53332689936415) (lf 3391835)) (node (lf 1237141) (lf 99135754527523827993837576) (lf 131407277777095) (lf 12080873500)) (node (lf 125906229469349) (lf 15101206735) (lf 1071986469257216176) (lf 14362771542)) (node (lf 12953460911) (lf 15101272279) (lf 14093889002893577404478) (lf 126459138850916))) (node (node (lf 1171471) (lf 46734412161093) (lf 140202699612319) (lf 3457383)) (node (lf 120409073901723) (lf 1679555) (lf 128108608659625) (lf 12080889886)) (node (lf 126455515504774) (lf 14698586323) (lf 2023635) (lf 1572971)) (node (lf 846776247694688404) (lf 14698569883) (lf 3252619) (lf 846776247694688404)))) (node (node (node (lf 1409359877) (lf 106115557187765) (lf 123709890978005) (lf 3522871)) (node (lf 46731190509587) (lf 8412670172895966150788) (lf 15101305041) (lf 3416479)) (node (lf 12819095703) (lf 14832738501) (lf 15906676941) (lf 14227767331)) (node (lf 128655344124076) (lf 12617996333166656897094) (lf 2056315) (lf 17047249022))) (node (node (lf 11208302727) (lf 8523341883) (lf 9298167940976811344028) (lf 3391821)) (node (lf 1237015) (lf 127008023109831) (lf 1062977070778040516) (lf 9664225296)) (node (lf 1843393) (lf 16040845519) (lf 17114718415) (lf 15033761888)) (node (lf 12819243183) (lf 5973401685) (lf 114852675792889672658288700) (lf 123159664394326))) (node (node (lf 92918464454789) (lf 12953559217) (lf 52232641437727) (lf 3440993)) (node (lf 1220745) (lf 119310502125765) (lf 9076870068535266394278) (lf 109961632350236)) (node (lf 125906229436549) (lf 114912724066449) (lf 1007733) (lf 1474667)) (node (lf 12953460905) (lf 14564368585) (lf 1148555360443678942) (lf 15435915366))) (node (node (lf 113811198697607) (lf 55530236715013) (lf 140202699514015) (lf 3244399)) (node (lf 981886983952629915) (lf 1794255) (lf 15638241481) (lf 109961766567966)) (node (lf 97318121824393) (lf 14698569875) (lf 2056371) (lf 13422362691)) (node (lf 319511) (lf 53332555817045) (lf 3416479) (lf 319511))))) (node (node (node (node (lf 155655) (lf 12819341499) (lf 68725718605853) (lf 3522845)) (node (lf 7674638247921714299016) (lf 112713432342661) (lf 9371950412022486253726) (lf 3252619)) (node (lf 10478164998020038606860) (lf 1679437) (lf 909419) (lf 126454441230366)) (node (lf 1044928033423917192) (lf 102762974708232082422267924) (lf 1024117) (lf 15033172035))) (node (node (lf 10000343173) (lf 106115557138589) (lf 139103053766813) (lf 3227975)) (node (lf 117108525670547) (lf 47833655336967) (lf 1876069) (lf 3383707)) (node (lf 12953313437) (lf 15906480269) (lf 139104127590573) (lf 876579)) (node (lf 11879686309) (lf 135804653084887) (lf 8523833403) (lf 126457259802696))) (node (node (lf 11208417415) (lf 140200686117051) (lf 53332690034775) (lf 3539285)) (node (lf 14429642899) (lf 7896134315035445444742) (lf 1892455) (lf 125353990062096)) (node (lf 811043) (lf 53331750412361) (lf 140203773255855) (lf 16912810108)) (node (lf 12819226767) (lf 6510288981) (lf 139105000063164) (lf 139652339056726))) (node (node (lf 13490069641) (lf 680003) (lf 123710025162959) (lf 3391845)) (node (lf 17044376608787) (lf 7969930299079227113608) (lf 1908841) (lf 126454307012636)) (node (lf 6912598055) (lf 1728595) (lf 1007667) (lf 1597632)) (node (lf 12148170899) (lf 14967087323) (lf 9408965512754617893054) (lf 17046683755)))) (node (node (node (lf 1204357) (lf 12819325083) (lf 68725987057741) (lf 3227941)) (node (lf 10403094675) (lf 125908377247941) (lf 12986944728738600517712) (lf 3449251)) (node (lf 121508719730843) (lf 6241755205) (lf 1925347) (lf 139648580960286)) (node (lf 10994736881380318609442) (lf 121510330671253) (lf 8389566549) (lf 15435874371))) (node (node (lf 13221666949) (lf 103915996946589) (lf 123709890863261) (lf 3457353)) (node (lf 12147925125) (lf 98531217821735768159698950) (lf 107598382910851810972958756) (lf 3539327)) (node (lf 12953313425) (lf 7449731143) (lf 69826438291503) (lf 1474728)) (node (lf 15906218149) (lf 9076798002144061571222) (lf 17114816731) (lf 117661971955796))) (node (node (lf 1122313) (lf 140200551866527) (lf 69825498701911) (lf 3473751)) (node (lf 118208171532435) (lf 44535120453701) (lf 13208364209916567371846) (lf 86871887822876)) (node (lf 95119098552453) (lf 53331750363153) (lf 15906513073) (lf 1597620)) (node (lf 106114751783081) (lf 119311441764553) (lf 2089087) (lf 15772418144))) (node (node (lf 42333143965709) (lf 1728707) (lf 140202833862815) (lf 3359079)) (node (lf 120407194837147) (lf 8560262142083443753096) (lf 7047258185) (lf 139648446742556)) (node (lf 127004935774343) (lf 6107619411) (lf 13651140117477859147826) (lf 15033958496)) (node (lf 103366241173668) (lf 14967070931) (lf 8658067553) (lf 103366241173668)))) (node (node (node (lf 1597587) (lf 68723570860061) (lf 51132995575837) (lf 3326251)) (node (lf 12013756563) (lf 7822338331541218279556) (lf 15101321437) (lf 3219847)) (node (lf 10551960982613777399822) (lf 14027432133) (lf 68726792429613) (lf 548899)) (node (lf 1532079) (lf 990909030104334484) (lf 16577781975) (lf 16912449603))) (node (node (lf 4764803079) (lf 9298023808194401632412) (lf 139103053717661) (lf 3244363)) (node (lf 117110136348821) (lf 127008023060679) (lf 130307766132901) (lf 11275468816)) (node (lf 15101075613) (lf 16040730831) (lf 17114718439) (lf 13423149128)) (node (lf 7449468967) (lf 1777753) (lf 70926889492541) (lf 15772319828))) (node (node (lf 11342520455) (lf 1144019321196232862) (lf 69825498701855) (lf 3318163)) (node (lf 1237129) (lf 99135754527527676485877768) (lf 131407143526567) (lf 12886179868)) (node (lf 125905424130181) (lf 14027448465) (lf 130857723101360) (lf 15033860192)) (node (lf 106114751766697) (lf 14564384969) (lf 14093889002893577273406) (lf 15772450916))) (node (node (lf 17043571204103) (lf 55530505183301) (lf 140202699579599) (lf 3506535)) (node (lf 120409073868947) (lf 1794253) (lf 15638257865) (lf 12886196254)) (node (lf 97318121824421) (lf 14295916691) (lf 2023603) (lf 1925312)) (node (lf 103366241058964) (lf 16846119067) (lf 3293443) (lf 103366241058964)))) (node (node (node (lf 4630585349) (lf 139101174472891) (lf 139103322218715) (lf 3359035)) (node (lf 46731190509573) (lf 1630279) (lf 1013431976714764496) (lf 3441021)) (node (lf 14966841503) (lf 15906480325) (lf 15906676909) (lf 14362001443)) (node (lf 1417261) (lf 12617996333166656897046) (lf 8523849851) (lf 116561655005256))) (node (node (lf 13355786375) (lf 8523341871) (lf 9298167940976811278492) (lf 3375445)) (node (lf 5838659603) (lf 118211393151111) (lf 1062977070778040484) (lf 13087408144)) (node (lf 1008911880251736208) (lf 14966972559) (lf 17114718383) (lf 15302197348)) (node (lf 16040468655) (lf 53332287348809) (lf 114852675792889672121417788) (lf 125358687682646))) (node (node (lf 11342520453) (lf 106115624304816) (lf 69825364418591) (lf 3490145)) (node (lf 1777813) (lf 114912455614601) (lf 8781695141208057757862) (lf 116558702215196)) (node (lf 810742502202318980) (lf 15101206733) (lf 958563) (lf 1925300)) (node (lf 11879653521) (lf 15101272265) (lf 1148555360443678910) (lf 138553901154406))) (node (node (lf 783713206245908614) (lf 55531042086981) (lf 8265145767599913156766) (lf 3342703)) (node (lf 981886983818403986) (lf 1925327) (lf 15638241449) (lf 116558836432926)) (node (lf 128104447385737) (lf 1744981) (lf 1859795) (lf 13423370312)) (node (lf 4228276247) (lf 68725987057755) (lf 3547567) (lf 4228276247))))) (node (node (node (node (lf 286727) (lf 12685107355) (lf 53332555767885) (lf 3408159)) (node (lf 1204243) (lf 125908377215173) (lf 1843297) (lf 3375481)) (node (lf 10478164998020038557708) (lf 5436448837) (lf 1007723) (lf 10604077086)) (node (lf 1044931881915957384) (lf 102762974726248130400518164) (lf 958565) (lf 15033983072))) (node (node (lf 11074084997) (lf 139101174472885) (lf 123709890928845) (lf 3342663)) (node (lf 117110136283283) (lf 56630687883271) (lf 59930430971973) (lf 3408255)) (node (lf 1302673) (lf 8707854109071898083468) (lf 9298226494919463764140) (lf 1925155)) (node (lf 12685025453) (lf 135804653068487) (lf 17114833147) (lf 15772221512))) (node (node (lf 13355901063) (lf 106115691307167) (lf 69825498701915) (lf 3359063)) (node (lf 10671546503) (lf 8486430125394151096454) (lf 61029942616135) (lf 15771762704)) (node (lf 1351717) (lf 53331750395977) (lf 9372022478413690945710) (lf 17047027838)) (node (lf 16040583343) (lf 5973385289) (lf 139104999932092) (lf 125359358771296))) (node (node (lf 13490266249) (lf 811075) (lf 140202833862871) (lf 3457381)) (node (lf 32437673631771) (lf 8560226109437932765320) (lf 7047274597) (lf 10469859356)) (node (lf 6912532487) (lf 5839167571) (lf 811091) (lf 13423345736)) (node (lf 12550824083) (lf 14832853203) (lf 8658083965) (lf 17047576702)))) (node (node (node (lf 1597573) (lf 16845856923) (lf 53332555702301) (lf 3309861)) (node (lf 12013707411) (lf 117111747289221) (lf 12987084341976450695256) (lf 3473785)) (node (lf 14832607389) (lf 7315497029) (lf 2056427) (lf 1376291)) (node (lf 1433773) (lf 990910679573217476) (lf 7852564565) (lf 15436636262))) (node (node (lf 13221798021) (lf 139100905971885) (lf 139103322218653) (lf 3490121)) (node (lf 14295408773) (lf 118211393167559) (lf 107598678058756990325784612) (lf 85771570872336)) (node (lf 15101075615) (lf 7449731087) (lf 69826438094895) (lf 1573032)) (node (lf 15906349229) (lf 9076770979996205891734) (lf 17114816699) (lf 123159530176596))) (node (node (lf 1188959098322862084) (lf 140200551768223) (lf 53332690001951) (lf 3490135)) (node (lf 118208171532423) (lf 99135754527527676485877828) (lf 13208364209916567371814) (lf 10469269532)) (node (lf 125905692598437) (lf 123709085573321) (lf 130857723298000) (lf 13423247432)) (node (lf 97318524493969) (lf 14564384981) (lf 70927023726687) (lf 138553498501216))) (node (node (lf 774704907479523460) (lf 1859779) (lf 140202699612375) (lf 3408231)) (node (lf 120407060603027) (lf 12175328519692063703106) (lf 15638257893) (lf 10603487262)) (node (lf 127005338427527) (lf 5839151123) (lf 2056439) (lf 15302393956)) (node (lf 103366241173652) (lf 16846151899) (lf 3195139) (lf 103366241173652)))) (node (node (node (lf 106662426886276) (lf 68723570745373) (lf 68725718556701) (lf 3473719)) (node (lf 7748434236364146507923) (lf 8412634141899923931268) (lf 15101321433) (lf 3375485)) (node (lf 10551960982613777367054) (lf 14832771277) (lf 13429788191944845393964) (lf 1597475)) (node (lf 1925295) (lf 990910679573102740) (lf 1056873) (lf 16913031292))) (node (node (lf 4764917767) (lf 9298010295745849426076) (lf 139103053652125) (lf 3293515)) (node (lf 117110136283269) (lf 118210990497927) (lf 128108474179749) (lf 12080775184)) (node (lf 1581201) (lf 14966972615) (lf 16040911055) (lf 14228455508)) (node (lf 7449600047) (lf 53332287348821) (lf 114852675792889672658419804) (lf 138552693194836))) (node (node (lf 13490004103) (lf 12953575613) (lf 52232909938719) (lf 3375457)) (node (lf 1777815) (lf 99135754527527676485861384) (lf 131407143297191) (lf 10469531676)) (node (lf 99517413499013) (lf 123709085556937) (lf 130857454665904) (lf 15302295652)) (node (lf 11879686313) (lf 123709622493385) (lf 14093889002892771967038) (lf 138553766936676))) (node (node (lf 25840603766799) (lf 55531042054213) (lf 122609976598687) (lf 3178861)) (node (lf 837756402579759250) (lf 1925325) (lf 15638257833) (lf 10603749406)) (node (lf 92919941079177) (lf 14698602707) (lf 2056419) (lf 16913006716)) (node (lf 516135) (lf 9224371956933029675162) (lf 3326211) (lf 516135)))) (node (node (node (lf 2483134469) (lf 103916399665309) (lf 123709890977949) (lf 3178813)) (node (lf 1243008891726479364) (lf 47834058006599) (lf 6913040483) (lf 3506557)) (node (lf 122608365592719) (lf 13758931085) (lf 16980484301) (lf 15033172003)) (node (lf 4094009381) (lf 12617969311018801217558) (lf 8389615707) (lf 117661166649416))) (node (node (lf 10134610055) (lf 8523341855) (lf 9298154428528259072156) (lf 3391829)) (node (lf 5838725143) (lf 127007486173319) (lf 1044961022799544484) (lf 116557896908816)) (node (lf 303139) (lf 16040714383) (lf 16040714415) (lf 15436415078)) (node (lf 12819226791) (lf 6510288983) (lf 114852675792886373586534460) (lf 126458199326806))) (node (node (lf 13490004101) (lf 1597507) (lf 69825364353055) (lf 3514795)) (node (lf 1777801) (lf 128107132035269) (lf 9076843046387410583718) (lf 117658213859356)) (node (lf 1026915284316102788) (lf 15101206729) (lf 958547) (lf 16912908412)) (node (lf 1466419) (lf 1008925627905638600) (lf 1148555360443547838) (lf 139653412798566))) (node (node (lf 927837191354318991) (lf 55531042021381) (lf 9371954918371161194654) (lf 3482023)) (node (lf 1286173) (lf 1794243) (lf 128108474212521) (lf 117658348077086)) (node (lf 792726454291169416) (lf 102762974726248130400632900) (lf 1859763) (lf 14227767363)) (node (lf 1396149972701069334) (lf 53332555816989) (lf 3383707) (lf 1396149972701069334))))) (node (node (node (node (lf 9518817198302440767492) (lf 16845873339) (lf 68725987057749) (lf 3440927)) (node (lf 1543675923) (lf 117111478853765) (lf 53332690051153) (lf 3408249)) (node (lf 10537361557) (lf 6241787981) (lf 1941739) (lf 15771877406)) (node (lf 1044931881915941000) (lf 121510599237829) (lf 958549) (lf 15301640259))) (node (node (lf 13221568645) (lf 139101174472877) (lf 139103322218709) (lf 3408201)) (node (lf 12147990677) (lf 98530627489893313900199942) (lf 107598678076773038304280644) (lf 3441023)) (node (lf 1581215) (lf 5436465223) (lf 1957999) (lf 16912449571)) (node (lf 15906250925) (lf 9076798002144061571270) (lf 16980599003) (lf 138551887888456))) (node (node (lf 13356032135) (lf 140200686117039) (lf 53332690034719) (lf 3408215)) (node (lf 14429708439) (lf 8486466157489704943750) (lf 61029942616103) (lf 138548129792016)) (node (lf 1315075282931302404) (lf 44535388905489) (lf 16040960177) (lf 1573044)) (node (lf 16040452239) (lf 6510288969) (lf 1139548160517701820) (lf 126458870415456))) (node (node (lf 1155085) (lf 1614019) (lf 123710025162911) (lf 3506533)) (node (lf 50029859676187) (lf 8560262138234951729288) (lf 57731273498697) (lf 15771861020)) (node (lf 96218610196615) (lf 6107603027) (lf 811059) (lf 14228652116)) (node (lf 103915996995749) (lf 16846135515) (lf 70927023841377) (lf 139654889193596)))) (node (node (node (lf 1204359) (lf 9224227824150620029082) (lf 68725987057693) (lf 3162411)) (node (lf 10403111059) (lf 125907840311429) (lf 12987084341976450662480) (lf 3506553)) (node (lf 1302559) (lf 7315628109) (lf 1941613) (lf 1474595)) (node (lf 1532077) (lf 990910679573217428) (lf 17114783975) (lf 1925187))) (node (node (lf 7231862348606289805445) (lf 139100905971869) (lf 139103053717709) (lf 3162443)) (node (lf 14295670933) (lf 127007486189767) (lf 107598678076773038304034852) (lf 86871082516496)) (node (lf 1581213) (lf 14027448519) (lf 13503516619794991923246) (lf 1376323)) (node (lf 15906218125) (lf 9076798002144061472918) (lf 16846119099) (lf 125358553464916))) (node (node (lf 9731907719) (lf 864796144299262110) (lf 69825498701903) (lf 3539287)) (node (lf 963857191810515078) (lf 99135164195684672269221896) (lf 13208337187768711561254) (lf 11275567132)) (node (lf 99517145063557) (lf 14027448521) (lf 130857723297968) (lf 14228553812)) (node (lf 11879702697) (lf 123709622509769) (lf 14093889002893577404510) (lf 139653010145376))) (node (node (lf 918828892453732493) (lf 1613893) (lf 122610245099679) (lf 3424615)) (node (lf 120407194820755) (lf 1695949) (lf 128108608659657) (lf 11275583518)) (node (lf 95668787273862) (lf 14430150867) (lf 2023651) (lf 15436611686)) (node (lf 99517749035156) (lf 14967070875) (lf 3227907) (lf 99517749035156)))) (node (node (node (lf 1089541) (lf 1423171021246398492) (lf 68725718491165) (lf 3506487)) (node (lf 1220629) (lf 8412670170696942895236) (lf 123709890961617) (lf 3391869)) (node (lf 10671579287) (lf 15906513101) (lf 16980484325) (lf 13422362659)) (node (lf 1925307) (lf 1761367) (lf 1693423836420964440) (lf 17046683715))) (node (node (lf 10134560903) (lf 1564735) (lf 8265136760400524181660) (lf 3342667)) (node (lf 7822230220957683957892) (lf 127007083520135) (lf 130307497435301) (lf 12886081552)) (node (lf 1843345) (lf 16040714439) (lf 16040911023) (lf 14362673238)) (node (lf 11879702695) (lf 48934106603593) (lf 114852675792889672658419772) (lf 139652204838996))) (node (node (lf 110512261111943) (lf 12953575601) (lf 69825364451359) (lf 3408225)) (node (lf 14563860617) (lf 114912455614661) (lf 9076870068535266394310) (lf 13087506460)) (node (lf 125906229502117) (lf 14027432137) (lf 129757943038128) (lf 15436513382)) (node (lf 12953460909) (lf 15101272277) (lf 140203773386943) (lf 139653278580836))) (node (node (lf 43432789811215) (lf 46734143692805) (lf 140202699579551) (lf 3211631)) (node (lf 981871590655615122) (lf 1695939) (lf 128108608430249) (lf 13087522846)) (node (lf 128104447402149) (lf 14430134419) (lf 2056403) (lf 17047224446)) (node (lf 516119) (lf 1810525) (lf 3350935) (lf 516119)))) (node (node (node (lf 2483200005) (lf 139100906021045) (lf 139103053766869) (lf 3547567)) (node (lf 12147925139) (lf 56630151028807) (lf 15504023779) (lf 3539325)) (node (lf 8191210140077751713934) (lf 15906611405) (lf 16980484269) (lf 15301640227)) (node (lf 7315234853) (lf 12617996333166656798742) (lf 8389615675) (lf 123158724870216))) (node (node (lf 11208351879) (lf 69823216607263) (lf 9298167940976408625308) (lf 3473749)) (node (lf 5838659591) (lf 127008023044231) (lf 1062975421309026468) (lf 117657408552976)) (node (lf 319523) (lf 8781650092566125265038) (lf 140203773452495) (lf 1376363)) (node (lf 11745419407) (lf 5973401673) (lf 139104127525053) (lf 15772336214))) (node (node (lf 110512261111941) (lf 565315) (lf 123710025195735) (lf 3539297)) (node (lf 118757323341960) (lf 114912455598217) (lf 9076870068535266164902) (lf 123155772080156)) (node (lf 1026919682631049348) (lf 14027399313) (lf 1007715) (lf 17047126142)) (node (lf 483379) (lf 1794139) (lf 1148555359906676926) (lf 16912449643))) (node (node (lf 927837191354310790) (lf 117111747322053) (lf 9371954918371161129118) (lf 3359091)) (node (lf 51129237069845) (lf 1925339) (lf 15638012073) (lf 123155906297886)) (node (lf 1044931881915957412) (lf 102762089264516544363790356) (lf 1728691) (lf 14228676692)) (node (lf 4228358203) (lf 68725718605909) (lf 3211529) (lf 4228358203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa61e383c30f35 0x1fae15083bb0731 0x1fb63b483bd0ed5 0x1fbe3d583bd0f59) (w 0x1fbc1e183b90f71 0x1fc62cd85d28fdf 0xd941cd47f3847a 0x16d42b0837c8feb)) (q (w 0x90c12381988fef 0x1fee2b085d28ff3 0x198a3fec4f705c9 0x88c0f647ff8d32) (w 0x164423983a69003 0x201635186449007 0x201e22985e70fe5 0x195c404c6990d2d))) (q (q (w 0x203624685b51017 0x1362407c5110816 0x1762408c5730afa 0xa52409c5710aee) (w 0xe341c785170056 0x20561b885a70b82 0x41e083808b01e9 0xe3a40bc5690735)) (q (w 0x170240cc5c10aee 0xedc1c0481b8b4a 0x16441d5481d86ca 0x1a82410c0c7103f) (w 0x174c34a88238d46 0x20962cd845b0b72 0xedc413c0bd0739 0x15c41d7482986ca)))) (q (q (q (w 0x118c15683a98752 0x20ae1438390875f 0x145c3aa482d816a 0x145c3d7482f8eba) (w 0x9140cc48318f6a 0x127426542418482 0x1d341ec874e848b 0x1a8435186849067)) (q (w 0x20de2d285c4906b 0x18ea41cc0af071d 0x72241dc6450d46 0x1a4c318483d8a76) (w 0x210609386fe907f 0xd7424d48438272 0x211e1128836908b 0x1a84424c6a30ca9))) (q (q (w 0xe6441d83829097 0x21361b285870772 0x19fe2fe867f0ad5 0x1ee2427c24d0331) (w 0x1e72428c79f07a6 0x214642883d107b6 0x1bca429c8430ed5 0x215e09c88558252)) (q (w 0xad4024485390a6 0x19c433e864a90b3 0x21762b284ac90b7 0x195c42fc6990c79) (w 0x1d941ec876690c3 0x2126424864490c7 0x197432d48658732 0x219e15983ac8cb7))))) (q (q (q (q (w 0x122a434c4670755 0x161c1e1838510c2 0x21b613f838c90d7 0x21be3b283db0ed5) (w 0xea2438c5a50b85 0x4bc3654873856a 0x1b4405786da90eb 0x21e60e9819890ef)) (q (w 0x21ee3d987f90f6d 0x171a43ec27f0729 0x2bc395487f8a1e 0x2bc3a648818e6a) (w 0x145c2e448838f36 0x221e11285c8910b 0x22263af80af0f6d 0xbb430886530c69))) (q (q (w 0x14ec0cc488b8316 0x86c113888d8a12 0x22460f181ec911f 0x76412d4893814a) (w 0x225e15a8014912b 0x171244cc53b0a9d 0x15741c2489b844a 0x17dc309437f86fe)) (q (w 0xdbc1c743858316 0x227602381828c27 0x8940a487f904b5 0x228611785c4913f) (w 0x2082451c5a90331 0x2a43a7482188ee 0xba243bc877014e 0x1722189c2e70626)))) (q (q (q (w 0x229e21a88a58a3a 0x9fc21880a30729 0x190632e86408147 0x1d4c454c1390e8d) (w 0x225e13488969157 0x1eb4456c1390ecd 0x1ee409c8768915f 0x22ce0ec81869163)) (q (w 0x4bc3b548b582a2 0x48437f48b78262 0x143c2e448b98262 0x22f634586889177) (w 0x21ca45fc85f0d0d 0x119c1d448c188be 0x19ae351866a88cf 0xfd2461c5a10ba5))) (q (q (w 0x15fc0f548c58b4e 0x2326214849a918f 0x612308c6110315 0x233627b88cb82d6) (w 0x1532216c42d1141 0x3b41fa48cf8636 0x22fc2cb40ed86f2 0x74c0a4818691a3)) (q (w 0x147c0ea855683a7 0x23563fd839a91a7 0x19542fe86450d42 0x612350c3bd091e) (w 0x33c0cc80430396 0x235e0e9809103c2 0x153a37bc6f70029 0x13fc0c388d98356)))))) (q (q (q (q (q (w 0x1a8622586a091b7 0x13fc46ec1d90309 0x1a6e345869a91bf 0x21f2470c3e70b01) (w 0xfdc2dc487d8862 0x23962d7858091c7 0x9fc473c35705d5 0xbb441f867691d3)) (q (w 0x23ae3458648907f 0x1a2c31448ed8d4e 0x123c16986298cb2 0x23c62d285d891df) (w 0x662479c6830bdd 0x18ca47ac21f045a 0x23ce176800711e6 0xe62405c80b0b71))) (q (q (w 0x108c1fa48f78896 0x7840cc48f981d6 0x23f642585d291f7 0x2522fac5f70be9) (w 0x159425345f783c6 0x17e431e866306fa 0x1aa432d84888cc7 0x193247fc80708a6)) (q (w 0x123230bc6170cba 0xe6432285fd0caa 0x24062d385808bfb 0x1d92481c59b0b71) (w 0xc02482c76d04ea 0x15542a7832f0a42 0x202c246490784d2 0x15540d3854c9017)))) (q (q (q (w 0x242e2a685251213 0x18b2486c5ad0331 0x9d41be462d8cba 0x17c42f78006921f) (w 0x6f40db825a8bdf 0x155418b85248be3 0x9d43aa49118a9e 0xb414b49138e9a)) (q (w 0x17ee2fd8618852f 0x1e8230cc1690331 0xb3248ac27d04ee 0x18a424849178c4e) (w 0x18ce31982ec9233 0x7ca48dc2190331 0x66248ec4ad028a 0x16e2115c22b043a))) (q (q (w 0x18f434b837d0ac2 0x159448e45f98bf2 0x1a5e28b84ba8c7b 0x7b248ec3150a99) (w 0x19f4315491f8352 0x248629184ba8c57 0xe02491c40506f9 0x102424649258812)) (q (w 0x2436286890c924f 0x176a494c44b0bf9 0xa4425e492b8b4a 0x1cdc2258744925b) (w 0x3a60748094925f 0xe3a498c24b0bc5 0x25c1c049338866 0x24de482837c926b))))) (q (q (q (q (w 0x24c249cc36f0755 0x2e41ce49318b5a 0x7f430b839c9277 0x246e110891a8c2f) (w 0x1bea0d4c1a90465 0xdbc1c8493d817a 0x25063518660927f 0x250e2aa83170a9d)) (q (w 0xe0203fc1bf00fd 0x39c4454945882a 0x1a2c35340e581ca 0xdd422f83a6928f) (w 0xec424a83ac9293 0x1fd441d8380892b 0x8943f0891a9297 0x253e04b81ec929b))) (q (q (w 0x7aa4a8c58d0705 0x254e0c781e102ba 0x2556294852b1115 0xbaa4abc565099d) (w 0xb40ae495986ba 0x207441d839c92b7 0x20761b282a1076e 0xe824aec45b0fe5)) (q (w 0x185432581fd0ad2 0x197433984ce8743 0xe7430b864d0ace 0x2f422d83a08acf) (w 0x251c33743a1847a 0x185e33e86708c2b 0x199203ac07501c9 0x80c0d4464d8cfa)))) (q (q (q (w 0x7ca0d4c1ef03da 0x15e40f6465d814e 0x25c337c5c50ccb 0x19c61be838307ee) (w 0x165c2dc869b0d11 0x160c2cd85e50cfb 0x1a6e4ab839c8d13 0xe7c4a3c8050d09)) (q (w 0x255e1df82a10b2e 0xe6a41ac8350b2d 0xd944afc597128e 0x23b43fa49618772) (w 0x179441a87f092c7 0x24e61e4893892cb 0x259e011802503e5 0x165c45fc8bf0701))) (q (q (w 0x6f4021816e92d3 0x25ae28b85c282df 0x250625689410c89 0x12741508275073a) (w 0x116c4b1895c92db 0xec26e495d817a 0x251e4a3859692c7 0x20924b7c0af0721)) (q (w 0x15d42ed48258bca 0x7aa4b8c58f09c2 0x14cc2ec49738afa 0x25de2be81ee92eb) (w 0x176a4bcc36f12dd 0x17d400341bb8376 0x41403480e48beb 0x117c1d440e58202))))))) (q (q (q (q (q (q (w 0x25f60e2855292f7 0x127c276859309b9 0x26060ac81ee92ff 0xdf407fc0ff0221) (w 0x1a2c31d86070706 0xe6c32286490d46 0x16341b283b704ea 0x191624e84cc8c0f)) (q (w 0x207a324c91f03dd 0x24067468b88ca 0x1274267491f8016 0xe6a4c2c2a11307) (w 0x6ac2e448ed91da 0x262648d825a930f 0x5724c5c90d0bb5 0x7bc1c8898d850a))) (q (q (w 0xee41b28944931f 0x161c4b049918b06 0x89c10d819892c3 0x25962c189649327) (w 0x8d60c681930469 0x252a4cac49f09ad 0x9c1c8494b86ca 0x26661508398932f)) (q (w 0x2432304c61f0c11 0x266e2f085dd0a76 0x163c2998931109e 0x267605e8708909f) (w 0x17724cfc575097d 0x268648681990496 0x177e2ef856d0bc1 0x17863d382750fa9)))) (q (q (q (w 0x1fa067c1e3019d 0x14242a2407f807e 0xb1e13482c68a8b 0xb12160c2690581) (w 0x9b425042c584d2 0xb0e13482c28943 0xa4a14cc2670531 0x99c14a429384ce)) (q (w 0xebe1e783ae852b 0xa5a292c5070a49 0xf344bc429784ce 0x2006053880092f3) (w 0x7b228ac5010a29 0x98415349a38ae6 0xaae13082aa854f 0x51a154c2610551))) (q (q (w 0x140c2984147827a 0x14be281852e8a63 0x2612466c0571199 0x162c4a2498589ce) (w 0x236e0ea88da928b 0x23fa0c8c191120d 0xbf440a48ff8bce 0x203e2c4880e902b)) (q (w 0x1a483c50312a9 0x17b400345f38be6 0x62e307818a800f 0xbb2100c61b0401) (w 0x18c417645ed8c5e 0x186e31a82ec8c1f 0xc42176c63705d9 0x19441f043118c72))))) (q (q (q (q (w 0x15ae340856a87c3 0xc42100c6a30401 0x1a641f043118d32 0x15ae34c856a87c3) (w 0x62a301c61f0c05 0x1a442f6418b8d22 0x1e34980068bdb 0x182a307c6930c1d)) (q (w 0x1a0c311460b8d06 0x17ce32985f28c3f 0x5230dc6530c35 0xbdc00a46238f22) (w 0x9ae135801485ef 0x52133c2670029 0x97400a462f8e2a 0x9a6134801484bb))) (q (q (w 0x52136c26d0029 0xbf400a42f185e2 0x18c6398801485fb 0x5231ac7890029) (w 0x1dfc00a46378ef6 0x19463b180148c73 0x52329c7950029 0x1e3400a46818f32)) (q (w 0x1a463c280148d07 0x52349c74b0029 0x1b5c00a46998d76 0x4e0098300802b) (w 0xc02006c00d0601 0xbcc40a40118022 0x1a862f486a08603 0x25b2351c4e912ad)))) (q (q (q (w 0x3413546bb89ce 0x204c29c86d78022 0x11a436b471586e6 0xdc4283851d0e2a) (w 0x109c1c7881906e6 0xdcc143826a8daf 0x1c56213838f072a 0x1cc627c828505d5)) (q (w 0x7bc324802502b9 0x1d8e48f80de8e97 0x12ec0f0851b0465 0x5444bb81f303de) (w 0x11a4008477b89f6 0x6b42e2477f88c2 0x60c0d1815e8f0b 0x1e260b584f7119a))) (q (q (w 0x16b4324823303d9 0x78c0f7478d8af2 0xba23cac1510f23 0x20561ae879989fe) (w 0x25562c385850f5d 0x255e27a85330a9d 0x23c42ee81c5049d 0xd1c188496d8b4a)) (q (w 0x144420b827300d6 0x1f5c13a87a88623 0x105e0a781ee868f 0x26963d484eb0fad) (w 0x269e38084eb0df1 0x26a63d784eb0f35 0x25724d5c3b90fe9 0x16143ea495d8772)))))) (q (q (q (q (q (w 0xd4424d49ad8b06 0x99a4d8c469135f 0x26ce1ca883906e6 0x1d524dac5850ea9) (w 0x1e9a4dbc74d09d6 0x4524dcc7d509d6 0x45403b811100ea 0x146c0b4890c80eb)) (q (w 0x14cc4ab85db09b2 0x26ee27d849f0b1e 0x7844dec02903d5 0xd9c479495392a6) (w 0x246416a48f386d2 0xdf404b863c937f 0x217c3ff858d06fe 0x17140d388a28c7b))) (q (q (w 0x16942ee41a78b92 0xa40d5815c9147 0x17142bc81eb03da 0x254c0f640298b92) (w 0x1114461495383c2 0x27062bb83ac9187 0x1762223c4470919 0x23e24e1c5270882)) (q (w 0x23e62d3846f06ea 0x230c4e2c84b0919 0xdf2461c3f9088a 0x111424649c787f2) (w 0x272e2c888a29393 0xe021fcc3f9088d 0x195442f88230ff6 0x1712223c48d0cae)))) (q (q (q (w 0x9244e549cd8b52 0xff44e449cf88ee 0x8f422985d487fb 0x274615688029393) (w 0x19424e9c42f10d9 0x275600680110026 0x1f9400680110d01 0x50c254871e93af)) (q (w 0x33443949d9827a 0x85e30e8216819b 0xe3a30ec5050b69 0x11d41d449db8796) (w 0x84c2cf85b893bb 0x277e2c885e28b3f 0xdf24f0c3e30875 0x14524f1c26304be))) (q (q (w 0x279628085ed0cea 0x279e2c982b3074d 0x27a628481c111e9 0x18724f5c2211335) (w 0x9ec331461d8a02 0x193434649ed8a22 0x89411186e88d1b 0x27c6299855493df)) (q (w 0x21c24f9c49d094d 0xdbc4ed49f5844a 0x1dc442387e293b7 0xc3c25349f78fbe) (w 0x27ee423879693f3 0x13cc4fec2b309ad 0xb413349ff8a66 0x280e28f815c9403))))) (q (q (q (q (w 0x28161b783cb10cd 0x281e2c8853309bd 0x198a4eac77313a9 0x1dd2504c3050612) (w 0xc6421d4a0b8bd6 0x147c4384a0d8722 0x9a2508c22d141f 0x19ec2974a138026)) (q (w 0x285611788368cf7 0x18a6247862905a9 0x14cc1d8857b09ad 0x178a50bc4f30566) (w 0x285c26b816f0aea 0xacc2c98533140e 0x294324898e82df 0xdf2503c82d03c6))) (q (q (w 0x1fe44cd4a1786ce 0x262e3fc898a9433 0x174a50dc1d703a2 0x13cc0b74a1d9046) (w 0x13cc299894282df 0x279a50fc5331436 0x96a4f3c3cb06de 0xacc1744a21846e)) (q (w 0xa52512c4f31447 0x289e1c783910632 0x170a514c00b014a 0x27143f84a2b8b52) (w 0x23c40e289a0938b 0x1f9a516ca111396 0x170a517c70908a6 0x28c60cc88f50a3e)))) (q (q (q (w 0x202a519c26f05a1 0x114c2f38a358b36 0x28e60088a00946f 0xc6451dc00d0529) (w 0x135a51ec38f0722 0x266a51fc5d90aea 0x111430d499b849a 0x156c2554445889e)) (q (w 0x271e1b389c68957 0x275e3f2801313ad 0x75e0eb81d10331 0x142428685d90fc9) (w 0x290e1a586bc9483 0x7ba522ca110ff1 0x75c12d4a478af2 0x1fe42a085de9493))) (q (q (w 0x122a525c2211236 0x8442fc4a4d8cae 0x1ffc2534a4f8c7a 0xab415a8a1294a3) (w 0x294e05282689427 0xb9a52ac36f1059 0xba252bc3130532 0xdfa028c05106be)) (q (w 0x142c2504a5990c2 0xba401382e08943 0x296e14c82e08a17 0x218624688610701) (w 0x19124dec9bd03d9 0xddc1354a5d8a4e 0x123442585ce94bf 0x29862cd85ce9097)))))))) (q (q (q (q (q (q (q (w 0x176a531c5391215 0x10bc40d4a658a76 0x9342ed4a678a3a 0x8ac0f64a698a76) (w 0x254c5244a6b8166 0x26f450181ea94db 0x280e2b685730b86 0x129a537c5330e79)) (q (w 0x9ce2c482730a22 0xa52538c9e30ef9 0x9ec3fb4a738636 0x202442f85890a22) (w 0xca419384ca8fef 0x29d633b8530864f 0x1542527c589149d 0x143c2de45518a66))) (q (q (w 0x29e623683a694ef 0x135a53dc19f028d 0x27fa53ec53309e6 0x161c4a549ff8b22) (w 0x19f62b0867c9297 0x196453fc8bd0b2d 0xb12541c48d1503 0x2a1e2688a85866e)) (q (w 0x10fe21f82f30871 0x263a544c44d0ddd 0x1cec399898107b2 0x165c27284e90c92) (w 0x2a2e05785730ae2 0x114c39b85910e89 0x196c3474a8d889a 0x2a2c548c48d151f)))) (q (q (q (w 0x2a4e05781ec9517 0x7b2493c3c3124d 0xd944b44a95814e 0x17944ae49698772) (w 0x2a5e28b85c092bb 0x170c0d5851702b9 0x2a6e27485969533 0x2a5a54ec4270729)) (q (w 0x4e43964a9f8b4e 0x2a8e1e285969543 0x286e2c785331435 0x21a2471c21111c5) (w 0x258a434c3d1018e 0x14642ab49638072 0x15940fc84ce954b 0x20143358399073e))) (q (q (w 0x1234424839a954f 0x2aa61a587329093 0x264c12d854710e1 0x1cda555c92b0a76) (w 0x7dc2e94aad9512 0x2abe40288230736 0x1bba558c12f0d9d 0x1541354ab3824e)) (q (w 0x11341d58736956b 0x4bc3964ab78882 0x2adc1bb87369573 0x2122546c44d151a) (w 0x145c5364abb817a 0x2af61128a4510e2 0x17ac55fc7450e86 0x2af2560c7410bd2))))) (q (q (q (q (w 0x231c1fa4abd8e82 0x63c0d581f3020e 0x231e17985ab0a4a 0x18c42ec85390021) (w 0x2ac04f85730af2 0x6ac29081f303d6 0x231c3a08a6d0ff2 0x287c2924521824e)) (q (w 0x7cc39e81ab0b1e 0x9d404b84e50e66 0x22f41be83810b2e 0x195c32c856110be) (w 0x14842208927101a 0x161c1e184090e82 0x1486287873b0e86 0x29b2463ca81124d))) (q (q (w 0x138c53f4a1f8e82 0x175c493854f0cb2 0x29fe2c383c30882 0x138c2728a6f0a9d) (w 0x1cf40b1864494df 0x222c2a9816f0a4e 0x113422883410e6e 0x249c24883f90e66)) (q (w 0x19ac32d859f04ea 0x1a3c40487f7149e 0x29bc2cb86870d0a 0x95c3fc819b14fe) (w 0x49c29086ef143e 0x1cfc397870d0e82 0x1d0c2c383c30812 0x138c541416f8e76)))) (q (q (q (w 0x91c2ef89110882 0x246c11081d10a76 0xf0c204874102de 0x5be2c38aa10e72) (w 0x11344d543f98e56 0x30c228c6ef0e6e 0x26aa290c0b90182 0x8640f647f7817a)) (q (w 0x2541d5846d01f2 0x1fdc39b859106ee 0x148409386ef151a 0x29da4d5c63103c6) (w 0x15f40f984bb0422 0xfe450fc98102b2 0x1b3c204859709c6 0x1d0c39a85870786))) (q (q (w 0x1ce45608abd087e 0x2a8455c872b0e5a 0x196445e86571012 0x314064845094df) (w 0x127c4b144518172 0xfe4274873d0b1e 0x165c02a873309c6 0x29bc4d5845101be)) (q (w 0x201421f85870786 0x2af432c88bd0caa 0x2ae4367872d1582 0x2a8439c872b0e6a) (w 0x1ccc274873c9357 0xeb415a82bf14df 0xd8c22885910b2e 0x26444a286310e6e)))))) (q (q (q (q (q (w 0x26ac04b80ab013e 0x196442f8805117a 0xf0c36786570caa 0x2af43a187350b0e) (w 0x2ae439687391582 0x1cca4d5caa10e56 0x11341a5873710e6 0x49c09a86ef0d66)) (q (w 0x2aa435948738882 0x1146228887294ef 0x29da53fca8d1565 0x2ac06f813500ba) (w 0xbaa53bca7f0c62 0x1ccc0b7828909f2 0x4d406986b30696 0x18c41a08abd087e))) (q (q (w 0x12442288a770a42 0x26ac49383c30812 0x1cac5608ab90d9e 0x2a8439c87350e5a) (w 0x14860558a1e88a3 0x287e06080c31559 0x18c406280c91559 0x138c1fc8521143e)) (q (w 0x161c1e184090b2e 0x249c55e843f0e86 0x2ae436787351356 0x1ce4395872d1582) (w 0x1a1432388091542 0x29da1fcc451100a 0x249c24883f910e6 0x1cb456084091356)))) (q (q (q (w 0xf0c3958ab90d9e 0xfe639a8aa10e72 0x1d0a228c4531565 0x21ce10882251206) (w 0x240e055896701bd 0x240c318809f1121 0x249c32b880910e6 0x161c560840908a2)) (q (w 0x1fdc4bf87369207 0x13ac274873b0e7a 0x196440288bd0b2e 0xd2c22984910caa) (w 0x49c35987330dde 0x13c02a80390076 0x26ae2c383c301be 0x2aca50fc5930e79))) (q (q (w 0x161c1e18447047a 0x2b0448189ab012e 0x240e3a284510812 0x24bc4d5c3651091) (w 0x204439e4a778e6e 0x7f44de8161098e 0x165c293856309c6 0x22f443989c90ba6)) (q (w 0x19642fd88091046 0x249c32f86570caa 0x18c43778453047a 0x29dc06480c3018e) (w 0xfe43a289030172 0x1cd420483c30b0e 0x2ae4367872d1582 0xfe655087390e56))))) (q (q (q (q (w 0x131e39582250e59 0x25bc0d584b712b5 0x7cc2bc857f0b86 0xfe405784c703da) (w 0x12d40ae41ab8e56 0x246416644c7805a 0x2a8439c83bb0542 0x20e41fb896f04de)) (q (w 0x5722b1c72b07f2 0x7bc32485810962 0x1134351873c8963 0x10c39b86ef09ba) (w 0x2e406480c5008a 0x13a41a585629023 0x13c39b873d0d66 0x204406f83ab12c6))) (q (q (w 0x131c0ae82850e66 0x25bc0578aa10e72 0x1d0c2c183f90e56 0x131e39581570356) (w 0x158e40585611091 0x202c2748a1f125d 0x17ac3a2859b0d12 0x2a22408c3c70b06)) (q (w 0x1cf45458873824e 0x20442c8858f0e6e 0x17ac2c183c70e5a 0x844016898f0e66) (w 0x7b40f7864907ee 0x15c42b9896f1072 0xfe40578aa10e72 0x20460d587430e56)))) (q (q (q (w 0xa843f589c30995 0xe9c0648a848fd7 0x1bbc2208ab70bb2 0x1cdc1b78a831042) (w 0x16e42cc855f0fd6 0x1a1440488050cd6 0x13a433e85970d0e 0xb242c185eb0e7a)) (q (w 0x79c25d47eb878e 0x127c2de84b10a1e 0x166439d88090a42 0x202c27184eb0cae) (w 0x160c2f58a83091a 0x1cb2258c211078e 0x12c4481c4411496 0x2bc3a0836f12f2))) (q (q (w 0x1d0c40882110fd6 0x1ce439583f90356 0x1d0448144b19542 0xa6c26b49038e56) (w 0x20141cc8533093e 0x13ac32a85610e76 0x2a0c246880b09c6 0x1fac25887371206)) (q (w 0x6ac3a185830bd6 0x1ce41fc8811078e 0x202a258c2111542 0x12423f5c59b08a6) (w 0x1bbc09286b30696 0x16e434e865b0fd6 0x84425887450b36 0x6ac3a185830bd6))))))) (q (q (q (q (q (q (w 0x12c65508739078e 0xc6414a89e1098d 0x1d0c55087390bd6 0x2804016857d0356) (w 0x78c0f9857f12de 0x2bc0f6872d025e 0x20e439583f91022 0xfe405781ed0afe)) (q (w 0x2ae436744c78e56 0x1d0c5508739081e 0x12c426349198356 0x1d2258c9190592) (w 0x197c2b08609101e 0x11341de848d1092 0x1bbc35982370e6e 0x4d412d80b90192))) (q (q (w 0x68c06f86cf024e 0x57402a812f0336 0xa14500872d0e76 0x15fc0f1896f105a) (w 0x1cbc38681ed03e6 0xfe42f580af0e7e 0x1d0c55087390e56 0x12c439989190356)) (q (w 0x9542ee874480eb 0xef43f583e307ce 0x1cdc377843b0e5a 0x37c06480c5021a) (w 0x281c18c863100aa 0x2bc4b78839105a 0x160c55087390bd6 0x1d0c39583f91022)))) (q (q (q (w 0x12c439989190356 0x26320cdc0750422 0x2a2442444c7850e 0x15406f80b9018a) (w 0x240c16382e28fd7 0x21241778315125e 0x37c08680b90876 0xe543f58631004a)) (q (w 0x192439b83bd098e 0xdc41b9836f03de 0x1d40cd857f06c6 0x17ac48c84b10e66) (w 0xfe405781ab0e86 0x1d655087390e56 0x1cb20cdc9770979 0x1d042f485eb157e))) (q (q (w 0xfe6117866e8357 0x101c20487430d9e 0x1d41ec873507ee 0x572258caa10e72) (w 0x2aea263c1ef0c92 0x49c3778649889a 0xf6439a83650766 0x1d40d583d30e6e)) (q (w 0x1cb42588aa10e72 0x12c6395807501b6 0x19be2cb85590ba5 0x1fae32a85591439) (w 0x5ba407c8730e6d 0x7cc367843f02ae 0x246c50880db025e 0x28640c6872b0356))))) (q (q (q (q (w 0x1d041e685910e6a 0x203c03a8aa10e72 0x5be2208aa10e72 0x203e28d81570975) (w 0x1ce40b784510e89 0x103c47f416f9542 0xecc39582250e86 0x1bbc09786cf00ea)) (q (w 0x4d4359834b024e 0x2a8439c84b10e66 0x143c271889888a3 0x6ac2c185bd1506) (w 0x122c32b88090766 0x89448d8743081e 0xd2c22887450e56 0x4d412c86cf0d66))) (q (q (w 0x1ce43a08211025e 0x12c439983b31542 0x2922228c07502de 0x204612381930e82) (w 0x55c2c785331315 0x13a40f9873b0e7a 0x22f42cb80db09d6 0x6ac2c1848d0cb2)) (q (w 0x20461d988110e82 0x13ac439c5170e75 0x161443948998b2e 0x123432c88bd1132) (w 0x16942e183b30356 0x1ccc0b788110e86 0x2a8439c80750962 0x4d435941ab88a2)))) (q (q (q (w 0x22642e146b38696 0x174c3a185990ab2 0x49c377823d11fe 0x196445e86551046) (w 0x1ce435985e90912 0x12c439983b31542 0x1d14228807502de 0x12dc539416f8356)) (q (w 0x15fc2e38393005a 0x22040f981ed0af2 0x200436741ab8e6a 0x17140d585790812) (w 0x103c55841ab87ee 0x1ce40b781ab0e86 0x1cac22884b11542 0x6ae2c6890e82df))) (q (q (w 0x1cb2228c49f0975 0x2914555416f82de 0x12de1a085528963 0x20da2e3c2a1073d) (w 0x1232359c2290866 0x67c4f246cf91fa 0x132a377c4a7095a 0x18ca408c39f10b6)) (q (w 0xdbc1c6460b8c16 0x22060e8825a90e7 0x174244cc35d0aad 0x9d41bf46158c2a) (w 0xac1c743c18782 0x162c4f14903871a 0x78c500490f880e 0xe4c48cc1f303da)))))) (q (q (q (q (q (w 0x256e0598223125f 0x1d224b1c08b04b9 0x26362e2898b844a 0x258a4c7c53b0bbd) (w 0x201447b4963815a 0x2786055825c9387 0x1e4c1f483f31319 0x15cc50c879687e7)) (q (w 0xb427581ef0d12 0x8441108779081e 0x24bc1ec86d5052a 0x258c41c895b0726) (w 0x972497c7870f1e 0x5a40a7819901e6 0x19446f818703a6 0x13ac27287790f16))) (q (q (w 0x1a1c0ec859709c6 0x1df4487885f02de 0xbcc3c78787125e 0xfa41f985eb0b06) (w 0x3ce3a483f107de 0x148412e808b0f29 0x1a1c34e859709c6 0x101c42f864102de)) (q (w 0x24be2f58583121e 0x1bd24c6c44d1091 0x103c12e80ef0c92 0xf3436a82910f02) (w 0x258c41c895b0726 0x98c079892f0efa 0xfc41f483f30bd6 0x20e43be40f38e92)))) (q (q (q (w 0x1d2407983b30786 0x1e1a079c3e907e2 0x13ac025872f116a 0x98416682cf09c6) (w 0xf5c41c42cf84be 0x22d609c878287e7 0xf3c24d40f381e6 0xa1c1ca492f86ba)) (q (w 0x13ac25340b18162 0x143c28b87870b0a 0x209a4adc26504be 0x1d82413c26304c2) (w 0xabc26b40f381e6 0x281e2c7853f055f 0x25d250ec15103e5 0xf3441049758b1e))) (q (q (w 0x164c4fe4a1f86de 0x14e423485de93fb 0x209c41d89e29493 0x97241dc5870772) (w 0x1e1a4f1c013001a 0x4d435c4a4b92d6 0x1bd2167c2cf0696 0x29fe41d8a77824e)) (q (w 0x10e407c821b03d9 0x22c09c812f024e 0x3ea21cc7490126 0x1cba542c2050446) (w 0x2a2654281f3029e 0x10e412e87490156 0x1a3634684ac8873 0x2a264b18a8904b9))))) (q (q (q (q (w 0x814545c12701f1 0x2a2404981ed1002 0x256c438409392c6 0x17a42f587970f26) (w 0x113432388490ffe 0x1e043bc8827017a 0xf5c1e683d90f06 0x3da4adc3f704c6)) (q (w 0x26fa4b1c12f024e 0x164c1d649bf8696 0x2a3604987489513 0x10e63b080f30872) (w 0x1bd2550c2290b91 0x102441386d50246 0xf6c1e987830f02 0x2aa61d98685100a))) (q (q (w 0x1b52556c13907b9 0xf443c18409025e 0x1df45388aa9155a 0x2aa61d9868710be) (w 0xf343c0882714ed 0x1a1440283b31552 0x37c047896294ef 0x2ab603280de9553)) (q (w 0x29c2554c0651551 0x1e0c36a83c30812 0x2ac63be8139025e 0x1de2433c59310cd) (w 0x27ec3c94ab79552 0x27824fdc5eb0bd2 0x27ec45a49e18116 0xecc1e28ab6916b)))) (q (q (q (w 0x28743ca8a84956f 0x8141118a8a950b 0x1bd4203883a9517 0xf6c09387810f06) (w 0x165a41dcaa907a6 0x20ec3bc84eb0d1a 0x97c54581f3028a 0x24c3be8ab704ca)) (q (w 0x24e4f08a850f0e 0x7cc0f1814f04b9 0x1e4c112868d83da 0x1d244f088b50126) (w 0x10e43b080f302de 0x161c546877c8127 0x24e07987610126 0x3e2079c2850721))) (q (q (w 0xdbc3c04439840a 0x14e423c85de9077 0x27862858a5a916b 0x22641ae83cf0a3a) (w 0x169411385c29133 0x13ec49645238a46 0x2a162d28a6894b7 0x2a2e1d583350759)) (q (w 0x2a3613182610739 0xeac1d6833508fd 0xe3c18c8390956f 0x2836506838e9573) (w 0x200a55ec9630ec1 0x82c2ee4abf8572 0x4bc3b0420b841a 0xa0e14188e6841b))))))))) (q (q (q (q (q (q (q (q (w 0xe52473c1390ec1 0x1141d54ac1884a 0xaec1d44ac3874e 0x2b1e02183ac958b) (w 0x2b2614a831b0b81 0x1df2565c0530309 0x114c37a484d909a 0xdbc1e589d2959b)) (q (w 0x24ce0548932959f 0xf3441c83e912c5 0x59c4c44ad186de 0x138c0e981850ff2) (w 0x1a1c02981d90b2e 0x243c42f872f0e92 0x1d224c4c5870f1e 0x12c63c9878f0962))) (q (q (w 0x12c24c4c5911312 0x12c62c889890bd6 0x207c4c4c3ef12c5 0x12c43be836f079a) (w 0x1d22258c0c9001e 0x1e1a568c00f15a2 0x5ac0a8878b09ca 0x14c0ec8185030e)) (q (w 0x165c271872f0e92 0x1a1c42f8ab095a7 0x2b443be858715a6 0x12c625887970bd2) (w 0x1de415a89890751 0x3c25883b3078e 0x12c604987610192 0x18ea4c4c98b0ec1)))) (q (q (q (w 0x211c33887971386 0x97c13182610e92 0x26243b08587077a 0x26241f48abc9313) (w 0x1a1c5694989801e 0x243c42f87611387 0xef44c487930bd6 0xe3a487c5870f02)) (q (w 0x1d821f8c3f107d2 0xfc45544989824e 0xb3c3bc4aa987b2 0x5bc3a480af1552) (w 0x209c325862b0ec2 0x243c3be89890dea 0x24c2588781077a 0x1e1c1128a1c8127))) (q (q (w 0xb3e2c185850f26 0x24e04988e70f05 0x12c62b685771585 0x209e04b80af1099) (w 0x2e40648a8d0f01 0xd5414082e2909b 0x243e1118a1c86ab 0xe52558c1d90aad)) (q (w 0x25255ec0af050a 0x30c04f81e306ee 0x60c0e7817095a3 0x23040084ad5830e) (w 0x119424d48c1875e 0x278e00889e295af 0x28aa56cc4fb0e5d 0x1e3c4f14a2b8a2e))))) (q (q (q (q (w 0x2b6e0dc855293c7 0x118c562c0c91589 0xad41aa88c095bb 0x3ca1aac0550192) (w 0x127c25e48c186e6 0x2b8622f88c495bf 0xfd2525c4eb1495 0x177a571c4610b56)) (q (w 0x1702572c3310666 0xacc26f4ae78aee 0xdd45614ae98b26 0x2bb61bb886695d7) (w 0x25aa577c0650e95 0x29443234af18b4a 0x1e043c5839909ca 0x177c2c8858f0882))) (q (q (w 0x1fe42c285391256 0x143c28f878713c6 0x21c44b5842f083e 0x1e3c13085a5106e) (w 0x2946132825f04c6 0x2b0a579c34f0aa9 0xa141704af58882 0x2bde156834f09f2)) (q (w 0x213257cc53d0a9d 0x61406f84e3128e 0x1bd40e5816712b6 0x5244c480530332) (w 0xb3c0f9868d03c2 0x1d24057822503da 0x21363c7872f0ec2 0x89406f80c90d19)))) (q (q (q (w 0x1d843a48065015e 0x30c12e407580ea 0x1d43c049478192 0xecc1e383bd0ef2) (w 0x1d64738783109a 0x972426c3730bed 0x1e024adc05300b6 0x49c1e686f5017a)) (q (w 0x1d24057876101be 0x21344ad49898172 0x1cbc04980b91312 0x1232426c749015e) (w 0x201437a8655089a 0x17dc1de8a8d0182 0x24c56883730f02 0x262605788e70f06))) (q (q (w 0xef454684e31281 0x72c0b38781030a 0x246c4a3825d0f0e 0x7b40a2814f02a2) (w 0x99412f878f03de 0x25064ad88e70f06 0x165c271812711ad 0xef454688050d0a)) (q (w 0x239c3c1878f072e 0xb141d34a8d8b06 0x10ec17c83e315f7 0x5a42bf8afd9572) (w 0x295412c817d1236 0x251c0978a011232 0x1e041e689790192 0x1e3c4a08573151a)))))) (q (q (q (q (q (w 0x1d43c9858311ce 0x21344c4895b015e 0x1cbc1fb87610e92 0x1e0422685fc80eb) (w 0x49c1d983cd0dea 0x26244ad807501be 0x1d843a480af109a 0x1e0c13182610e5e)) (q (w 0x154a03ac3f711ce 0x74412386f595ca 0x14e43c785bf1326 0x1e041b789d0909b) (w 0xecc1e383bd0ef2 0x10bc4f1884d14a2 0x1d843cb8793083e 0x1e0c03a85e90bd6))) (q (q (w 0x29143a4407591ce 0x1e3c39781d904b6 0x1e4c2f487970ec2 0x262c47387830bd6) (w 0x1e0c2f587610f26 0x29fc3c0484d91ce 0xf8c0e987f91396 0xc7c3bc843700ca)) (q (w 0x138c3c788711496 0x1d84112872f0b2e 0x217c343884d0e92 0x97c13183f706fa) (w 0x1d43be83c30b0e 0x12324a0c8e70f06 0x1d8432b8127159a 0xfdc1be885f109a)))) (q (q (q (w 0xf0c2c3825f04c6 0x239c3c180750efa 0x9724a0c9410f2e 0x7b44de809f15a6) (w 0x21343a48761044a 0xfdc1be885f0d0e 0xf0c2c3825f04c6 0x239c3c180750efa)) (q (w 0x15e40978940909b 0x10fa426c761109a 0x1d43b0884d025e 0x5ac0c1407591ce) (w 0xdf442f89c2909b 0x2ac3be825d0786 0x97c13180af013e 0x1e0c3c985eb0b06))) (q (q (w 0x2334346494191ce 0x13943bc878b03b2 0x250450e878709d6 0x1e0c09786d5081e) (w 0x256a4a3c79311ce 0x26260a881870f2a 0x1e2c032816911bd 0x1e1c27584e50ef2)) (q (w 0x1b5420789411312 0x251c48d82230396 0x1e4c47387830f1e 0x2af23c5c76109c6) (w 0x1e2c397494187b2 0x1cbc0ed89888f17 0x18b4166834b0d72 0xf1c2cb868f15b2))))) (q (q (q (q (w 0x98405789410ef2 0x17ac2c1807504be 0xdf235cc8e70f06 0xf0c203894791a2) (w 0x17ac2c1825f04c6 0x1d824c4c8e70f06 0x7bc2bf883914ee 0x12b40a280af00ea)) (q (w 0x97c13286870ffe 0x160c2cb86b90f0e 0x1df447387830bd6 0x1ae63c9878b1312) (w 0xecc1de883b1071 0x1e2c4c4877d0d72 0x1e4c03a88e70f06 0x98441346b98e92))) (q (q (w 0x211c3cb844b04be 0x1d43a486b90ec2 0x1a323c5c8e70f06 0x1a143c582cf15a6) (w 0x8943cb88f7100a 0x1cbc3b08749108e 0x1ae403a826304c2 0x9864738783077a)) (q (w 0x9843b089fb0e91 0x98603a88e70f06 0x1694167c59114c9 0x1e5c4c982270ff2) (w 0x1e3c2f485c90ec2 0x1ae403a88e70f06 0x184a3c5c2610f02 0x1d82309c0af079a)))) (q (q (q (w 0x37c064868d044a 0x24c568872f12b6 0x9843c087490d72 0x129c287878a8d1b) (w 0x99412f84eb0b2e 0x217c343863f0c9a 0x83436a840914e2 0x184c3be83c30b0a)) (q (w 0x1d413087810e92 0x295a106c8e70f06 0x97415a826589fe 0x1de41e9868d0156) (w 0x184c397895b041a 0x24c3c3874915a2 0x24e130878100ea 0x1d43b088870e91))) (q (q (w 0x1d635c80930a2e 0xeaa049c28510e5 0x15ec25c420d86ea 0x98604f879484bb) (w 0x2a8a346c0a11181 0x169454b46b98b0e 0x1cbe03282ea8dab 0x37a3bcc4270719)) (q (w 0x11fa3bec0270056 0x27c0f7478185e6 0x2bbc06f478382a2 0xbbc1a88a628f0f) (w 0x27c05586388f17 0xeac15f8a5e8f1f 0x7aa3c9c5930752 0x21e2413c15103c2))))))) (q (q (q (q (q (q (w 0x73c0c2483b8396 0xe2c14c487382d2 0x163c26b48798056 0x23062c98a04910f) (w 0x239e299858f09bd 0x179c203859b1019 0xb40ad48f78b16 0x256e11786d282b7)) (q (w 0x26260c381b70305 0x212a4c5c8f503d2 0x17e24dec4070b36 0x2942fb45f9880e) (w 0xdd457049c386e6 0x80c0cc49e38836 0x27ee2e285c1035a 0x28162c8837514f1))) (q (q (w 0x21b2525c34b091d 0x29462bd886d884a 0x14c02d87950c5d 0x1aee1b286ba94bf) (w 0xa844c2885b073d 0x298e229848c90b7 0x9bc13a896f0e31 0x29c60a1813d095a)) (q (w 0x295220bc0b5082d 0x9d42564a558796 0x29e60a1813d14ef 0x29fe2f5844d12c1) (w 0x2a3604f80ab0c5d 0x25fa416c3d91059 0x145c3934aa38566 0x143c2ac859b13b2)))) (q (q (q (w 0x2b3628e8870957b 0x1142569c4270c25 0x1c7c39081510a2e 0x2b6627184eb09d2) (w 0x7ba570c1390e21 0x1944c54aef8afe 0x12ec38b897712e6 0x544392851715b2)) (q (w 0x2b64386498b8e3e 0xdbc1e580f295b3 0x14cc2c7892a95ff 0x138c272898a9603) (w 0x25ac0ec8a6c9317 0x2914392822504b6 0x1ca438885a50e4a 0x324061862e94db))) (q (q (w 0x1c5c4608b0394aa 0xf0c1e3871b0e32 0x7840f648c1877a 0x21cc0e98a8d0332) (w 0x7643928065119a 0x1fac2cb4b0589ea 0x2c1438b8ad91496 0x1bb4358823708a6)) (q (w 0x764093813504b6 0x17a4388870d044a 0x2b8438e88c114da 0x166455e85c28fd7) (w 0x1bb4229823d0ba6 0x29b42f48225024e 0x1a1c3ff8ae10e3a 0x2b6455ec6851046))))) (q (q (q (q (w 0x2c143864ad98e22 0x1c441128ad90e2e 0x262c39047eb8fd6 0x2ab23f5c70d0fd6) (w 0xf1c38c8717015e 0x262e38683b30786 0x1c6438f80af1439 0x2b6638685870b0a)) (q (w 0x1c6c38c8b030e2d 0xef41e183c71316 0x2af456c898b8b2e 0x1c7453685e90fd6) (w 0x1fae388822515c2 0x7cc0f6814911f5 0xc3416648fb8e4a 0x29b618d8292861b))) (q (q (w 0x5042c583650ad5 0x5a40be4abd8286 0x53c0f9891b04b2 0x1c94061862f00b6) (w 0x2b6615f8a8d0e22 0x23bc3c184eb0e3d 0x1ac4317834b03c6 0x110409a804b00b6)) (q (w 0x1c742f583ab01be 0x1c9c3888a8d0272 0x1a1c35c46b18fd6 0x1e0e13a84eb149e) (w 0x297c0c181691235 0x1c7c2788a1d02a2 0xf3438c84070f06 0x17ac4608ad90d62)))) (q (q (q (w 0x1c9c39281390e3a 0xa6c38885930fd6 0xafc54682b30e2e 0x146414946b18e1a) (w 0x54429084bb097a 0x101c38f84f1093e 0x1c9c2c1871914f2 0x20243ff82c90fd6)) (q (w 0x243c38f48ef8d0e 0x2ae453883e30876 0x23bc05783cd0c26 0x1c443f587270b06) (w 0x121434387ff0e1a 0x1c7c278852091df 0x18bc38c8a79080e 0xe9c06480c3079a))) (q (q (w 0x1c9c2c188ef0762 0x164c358870d0fd6 0x148634388090ffe 0x110423287f30e51) (w 0xf4443483a70dda 0x1c72434c7eb0e4e 0x1ac42c988690a42 0x1c72290c6851046)) (q (w 0x1c9c2f588698272 0x21a2477c7110fd6 0x160c2908597078e 0x23bc38887eb0e4e) (w 0x243e5468a5e8a43 0x25fc0a8818702d6 0x138c275871f03b2 0x1ac4388870d0a42)))))) (q (q (q (q (q (w 0x11cc189800c8a43 0x165c39484e308da 0x196441188bd0fe6 0x1c7449388c10caa) (w 0x4bc38c81390d9a 0x1bb4317805d14aa 0x31c06480c30882 0x1c5c1e98867074e)) (q (w 0x160c39286b10a42 0x1c442c987eb0e4e 0xce4008452191de 0x32402a83a90626) (w 0x70448d81ed151a 0x164c39284d709ba 0xdd42bd857f0e22 0x13cc15983d30a42))) (q (q (w 0x7bc0a8870c8627 0x1a1c42f8945012e 0xf143c1871f0d72 0x1c4440086cd082a) (w 0x2a32317c7eb0e4e 0x5440bf81ef02d6 0x18bc271870d03b2 0x1c5c1e287830e3e)) (q (w 0x1c6436684150626 0x15fc1b1836f1002 0x1fac39388ef0a42 0x209c0cc43138e22) (w 0x5a428d85219236 0x127c0a8817f0976 0x13ac38f870d03b2 0x18be388872509c6)))) (q (q (q (w 0x146c0bf81690a41 0x12ec388872503b2 0x1486278849f02a2 0x19458288731235) (w 0x1ac627a87110e4a 0x29c38c89910d99 0x1fac3938097015e 0x1c9448d88fa8d9b)) (q (w 0x153a376c70d0e22 0x276428786ed0a6e 0x18bc3f587270b06 0x148427a871103b2) (w 0x217c3ff86cd0e1a 0x18bc47785970d0e 0x1fac3938583077e 0x2442189c3130e36))) (q (q (w 0x1ac438b45218a66 0x209a189c70d0626 0x14c487462f8432 0x18bc41d84fb030e) (w 0x1c34388872502a2 0x160c2f5898a8d63 0x1c7c27287eb0e4e 0x21a418987210d62)) (q (w 0xd9c2b546cd8e22 0xa9c310860f0b3a 0xe5c4bc871904ea 0x1c8c38980050282) (w 0x12b413789d90a22 0x160c09e86870ffe 0x133419587eb0e4e 0x1b34342866b099e))))) (q (q (q (q (w 0x1ac438f84e50286 0x1609f83130e42 0x166c2ce883f0a61 0x144439187130312) (w 0x160c34387ff13b2 0x133419587eb0e4e 0x1b34342866b099e 0x1ac438f84e50286)) (q (w 0x62609f83130e42 0xd8c38c83d912dd 0x1c5c0c4856b157a 0x9bc002871b0542) (w 0x1ffc33584ad099e 0x139436686870d0a 0xc4c39086b10e3e 0x4fc3f587270b06))) (q (q (w 0x160a1813d0282 0x4f60ec84f50309 0x2bca002c0050e1d 0x14ec4c9413f8a72) (w 0x50e0618aec8283 0xa4a0c4c65b124d 0xd6c2ab42a7805a 0x8a445343138a3a)) (q (w 0x15ae18c88788a23 0x24a310c0af0f1d 0xf6434640938796 0x1ac61ea8a508d1b) (w 0x260a0a1c3d30285 0x13d443946cd89ca 0x1c361e58af68ddb 0x1c52180c41f0601)))) (q (q (q (w 0x16943c6470f87aa 0xd561e983548e23 0x1aea389c2fb0f15 0x243c443b7876e) (w 0x1c5605789b28d77 0x27b2331c58d0cc5 0x163450447178b16 0x1c6e2c188d08e33)) (q (w 0x2a0a33ec55d0cf9 0xf143c1471d8b06 0x11f417c84808e3f 0x136c2b784de88fb) (w 0x136e1b98a288903 0x1aea1dbc58d076d 0x104438b44df80ae 0x1c5e18387188d77))) (q (q (w 0x252a38cc58712d1 0x164451647218772 0x1c962f5871c8e47 0x1c9e173802b14ad) (w 0xfe2394c0131471 0x22821fcc4330166 0x1722219c5a70846 0x12d414a431b8636)) (q (w 0x2bc4b78ab9005a 0x1d2c029826a896b 0x132a3a5c57f004a 0x1f5a3c1c49d0542) (w 0x17223c4c7c50bd2 0x126a3c5c51f045a 0x1ae23c6c35d07aa 0x15942ad83c5117e)))))))) (q (q (q (q (q (q (q (w 0xd2c31e89168ab7 0x26941e187a9068e 0x1f5c1d4829b056a 0x12d430387b68f1f) (w 0x14c46f8acb0f52 0x1bac3eb815d0d02 0x4e43e7844d025e 0x1d8a3f5c1270e16)) (q (w 0x1f0c05e87eb004a 0xb9a3b1c1270e16 0x53c3a247eb89e6 0x30c340480183e6) (w 0x94c12d483f8192 0x6340c788698346 0x1a02439c05302ba 0x37c439c8731122))) (q (q (w 0x7cc0938801107e 0x21a60c688689003 0x21ce0f9812710e5 0x20ec12d82370ec5) (w 0x247c021886902ba 0x1f942bf81e1019e 0x37c093880103e6 0x21ca3b1c1ed03c6)) (q (w 0x12423b1c76312ce 0x662400c597151e 0x96c0ab831512fa 0x169c0eb81eb086e) (w 0x25ac28b8a2b0af2 0x1f0a0abc225110a 0x36c220844d0f1e 0x55c1a3886b01a2)))) (q (q (q (w 0x2ac05788890d02 0x12143f28097013e 0x1ddc2f587e7044a 0xf341a387b682af) (w 0x113414d87c3059a 0x196c340848b0092 0x1d14333814f0c5a 0x37406a81c30952)) (q (w 0x1d8c2f8825b093a 0x28c40eb850f0fae 0x78c0f085c312d6 0x7cc0f681450af2) (w 0x89416487e502ae 0xd2c2f587e70eee 0x4bc27a86c90fba 0x1c2c1e38acb026a))) (q (q (w 0x59c41d825b0482 0x1f940f081490332 0x55e0f1814f0d02 0x294a3b1c2a10739) (w 0xb641c7478f816a 0xec216cc78f0726 0x3ea3c7c59106ea 0x263a07dc11f0242)) (q (w 0x21a6110891b0ff2 0x11f609385db08f9 0x2bc30983cd15f9 0x1f3c1d0884090e7) (w 0xa844c285e30c2e 0x1f1c43987b908fa 0x5840b481c1037a 0x1e7c48d883b02fa))))) (q (q (q (q (w 0x15cc02d87cb0f8a 0x88c11281e10af2 0x20b4057814f03e6 0x2bf223ec4170afe) (w 0x247c0be891b02d2 0x2834093825905fe 0x16c004890301be 0x7cc11182250ae6)) (q (w 0x15fc41680af029e 0xc840374841882e 0x28da190c387005e 0x1f0c4d68387881e) (w 0x21ce36e87c10dfa 0x26143eb83a10e01 0xb34316862b0ce6 0x16241c343a18542))) (q (q (w 0x1ea43d086f9070f 0x1c0a339c7a70db2 0x1f6c3ee87d1070e 0x21cc33983a10dc6) (w 0x7042ed85530682 0xe1e271816102d2 0x17941d0c34b1001 0x16242ed89d7081e)) (q (w 0x1f4c3d286e70d8a 0x253428482fb05fe 0xa3429283871236 0xc841c9826f0522) (w 0x9640be818709c6 0x16c09a812704aa 0x88410885790ae6 0x53c0f98223044a)))) (q (q (q (w 0x105c2bf882d015e 0x5f2190c3cd0766 0x246c41d83878382 0xc8423e48798a12) (w 0x53c4bb884114b6 0xe4a190c0af0012 0xbf4133847d8876 0x7640be42f185e2)) (q (w 0x222614a83929083 0x2246229844d0f85 0x224437e844b0e15 0x1a8c37686e29123) (w 0x88c37386dd1236 0x22fe20787249143 0x230635185e90fcd 0x246c4a688bf0dcd))) (q (q (w 0x61c448816709c6 0x95412c85db02fa 0xbc40298879024e 0x7bc2b985790afe) (w 0xc84057826102a2 0x86411283cd0766 0xd842a948bf8446 0x246c17a82fb0a0e)) (q (w 0x4d412c817d02ce 0x78c178805310f2 0xc8405781ef0afe 0x88c10c822507b2) (w 0x1f9412a85da90f3 0x103c1c986890ae2 0x1b9c14a843b09d6 0xbfc3e987a50fc2)))))) (q (q (q (q (q (w 0x2bc286850905ea 0x89410883d90766 0x2f445047d38446 0x17ac392840f0d96) (w 0x23043ed48a18446 0x8944d688a1133a 0x10427088a19122 0x176c0e488730ce6)) (q (w 0x59c11182250422 0xcdc16048c189c6 0x23040e3804909a2 0x15ec13581671596) (w 0x122268c5710aee 0x23060e3853d0582 0x11ec17983e31111 0x21cc450867291a3))) (q (q (w 0x72403c88d10bbe 0x88c11282111182 0x2b2c37684e302ce 0xecc26882f102ce) (w 0x88c11283cd07b2 0xc843e9883b1236 0x95409388bf0432 0x222203cc0af01aa)) (q (w 0x270c07c82f307d2 0x49c03c84d186e6 0x8641ec8321015e 0x1e645f80d50446) (w 0x19ce057874b05e1 0x1e223ec29508f9 0x2aec380407981ba 0x165c2ae85850f76)))) (q (q (q (w 0x1d2e2468659117a 0xbfc28385c308f9 0x2874190812f05ea 0x2bc0f6857f0af2) (w 0x11f23e9c07907b2 0xb0423ec2ef05f2 0x55a160c2f10092 0x17a43c487a90b0a)) (q (w 0x226c1fb88910e96 0x61437684e30582 0x35406e87f90386 0x49c12d85f1025e) (w 0x5240ec87d30332 0x15e42bf81e303c2 0x1e450e81ed03e6 0xf641d98321015e))) (q (q (w 0x12743e34079879a 0x143c3ff86ed0952 0x1f341cf85c30c8e 0x12422d89650536) (w 0x8dc3fc81c30f9e 0x59c3e285850f96 0x116c11e88d482af 0x3540ab42c1817a)) (q (w 0x49c37f80bd04b6 0x1a4441d819900a6 0x7840a2814909d6 0x7cc3e2857903c6) (w 0xc840578a1d03da 0xf643cf87cb0766 0x55e03c83cd0f72 0x1f4e22d823d12c9))))) (q (q (q (q (w 0x17741b8854308f5 0x2342439c5810bb6 0x15ec439447d88fa 0x8944f5847d0aee) (w 0x177a439c91b0446 0x15c42c7847d1182 0x59c3e987cf10e6 0x13440f384eb0d22)) (q (w 0xc8405788790f8a 0x1ee41ec879f0766 0x1f3448d8223079a 0x1bfc3e58219044a) (w 0x3540ab825500f2 0x59c0be447d81ba 0x9840a8869109a3 0x246c19080dd08fa))) (q (q (w 0x1f2c0ab82191076 0x209203cc12700f2 0x1f3a0abc583047a 0xf8c3dc815710d2) (w 0x2aa43e68a0d15a2 0x136c1fb8211044a 0xdcc130871503da 0x1f2c057800f03c6)) (q (w 0x1e409386ff025e 0x96441e41578642 0x11f63e5891b04aa 0x15fc46b88df0969) (w 0x11f438ac1ed03e6 0x10c01e81270f96 0x2bc02980df0192 0xc840ab869100f2)))) (q (q (q (w 0x10c3e58714807b 0x14c06f81270192 0x55c3488079015e 0x237c3cf447d8642) (w 0x61427187d3077e 0x11f411282590f9a 0x49c37f803d0f9e 0x37c06487b90086)) (q (w 0x1a4403c80af00a6 0x19ca01ec32102ae 0x89419081851596 0x136a0abc1510446) (w 0x5440c2815700ca 0x24420abc07904b2 0x66223ec1990382 0xbfc029883b09a2))) (q (q (w 0x15fc0f18a0d05e2 0x88411282190446 0xc8405781f303de 0x9ac17844d180f2) (w 0x283417f847c85e3 0x89410c82f106e6 0x5cc0a481510642 0x37c021812f02ee)) (q (w 0x1e405784d102ea 0x24644bc80ce82ef 0x49c021817703da 0x1e4057817501be) (w 0x14c46f40cf89a2 0xe44133829502eb 0x7b42bf81e31572 0x54403c8321015e))))))) (q (q (q (q (q (w 0x22420bbc0cf09a2 0x15dc2b884410bba 0x19ce1de895e88fb 0x1e7420783c70e49) (w 0x1f9a38ac6dd0f82 0x17a42f587e110e6 0xd8c23e87150ce6 0x32446f84b50ae2)) (q (w 0x79c111803d0642 0x138c0a88225135a 0x37c05c8255024e 0x33c0bb815702f6) (w 0xf603c80af09a2 0xf417888df09b5 0x894111815702f6 0x13440a880cf02ee))) (q (q (w 0xf6057832100f2 0xea203cc3c90ef1 0xea2067c043008e 0x25220abc0370076) (w 0xaa20bbc5930566 0x15ec1c941e78c4a 0x123c183848c85e3 0x39600280e48643)) (q (w 0x1a23ec005120d 0x144794007800a 0x134600285f4896b 0x17ca2f7c0050bdd) (w 0x1430845f3800a 0xe1600283848beb 0x222a0c5c0050315 0xf8c23f4005800a)))) (q (q (q (w 0x18962f786788c23 0x1b1a33cc0ad04d1 0x1a42363c7a70696 0x1f2c009800d0022) (w 0x14741ab854c8e2b 0x209626882ec8ef3 0x10da18dc3190635 0x20f62e185c90b4e)) (q (w 0x5fa0a0c1411255 0x1202434c185004a 0x55c42c48738c32 0x137242cc0c9019e) (w 0x13762c9816b057e 0x21e622484430c65 0x29020d7c1af00dd 0x222600689d70b22))) (q (q (w 0xa1c05683d90729 0x22860ec87409117 0x136245fc03b0585 0x187c15448c189da) (w 0x14342e142a98c66 0x17ac38c48d18a0e 0x1fc422b847c91af 0x28431144578ba2)) (q (w 0x1f844a688d08ba3 0x163c2ed47e1832a 0x79e26881e691a3 0x23be2cd85e50b69) (w 0xa4a1c2c3850cf5 0x10407d467b8056 0x9a2022c00f008a 0x49c38340fb8142))))) (q (q (q (q (w 0x30c05080de91e7 0x2286450877291f7 0x22e015808b04d1 0x240a03cc36f00f1) (w 0x1742483c42706de 0x68425445d1815a 0x18c174419d833a 0x2fc34d406387a6)) (q (w 0x31c1d4469b854a 0x245e2b981ea921f 0x12324a2c047158d 0x16da4a4c407076a) (w 0x14242a745b78b36 0x11f24a5c8a10a0e 0x101c38f495f87f6 0x12b453d84a692cf))) (q (q (w 0x113c29485ce92d3 0x9d41ff8a168a53 0x19d60c5867492fb 0x1dca4bfc5910bb5) (w 0x20523e5c7cb0272 0xd2c362498380ca 0x5f427a81708d8b 0x2f453f498b830e)) (q (w 0xf43d981270e0e 0x1d6c3b987e10e82 0x1a6a4c8c7cb090a 0x2b406f469b82ca) (w 0x142425b848e9367 0x141e3e588a10a0e 0x141a3f0c5eb0fc1 0x141e2cb868f0cb6)))) (q (q (q (w 0x141a450c3d31559 0xf43d985870786 0x3e456845078e82 0x174093812f0c46) (w 0xbfc0cb80df00aa 0x1f843e549d987a6 0x1f2c24285070fc3 0x57a283c75b0ee6)) (q (w 0x9d442e49eb89f6 0x27b62bf83b090bb 0x1f2c09a86c51001 0x142428689de8d8b) (w 0x141c22089910f7e 0x1f9422988f28a13 0x142628387cb0a12 0x94a286c12f0ee5))) (q (q (w 0xd8c09380db103e 0x65c0ca80970702 0x141c22089910f7e 0x1a1c284885f0812) (w 0x1f2c1e185870b2e 0x1dcc28686e70fc2 0x276436287a48a13 0x26443df87e10a12)) (w 0x10243b983c30b0e 0x1d6c3e5850d0dce 0xa13 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,262470492037476332793191841836),(3,1769950938648330244),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(20,9335079442970970595496),(30,1008923427472842921),(34,67103426665348848495616135),(40,8560262138234951311495),(49,8560257638483816398993),(58,67),(60,1139534415213011140),(63,113260906135695),(69,896324638145159302),(73,1031445275377049801),(81,7969952819276588228755),(88,8117540287063193264261),(102,8191327264457543114887),(103,999917878961823879),(114,3166850113202627131669033295454382120826470417),(116,63475173286816934754680979),(118,9224371956933029240979),(121,8449581680390569533588),(125,959376132037197956),(127,708130115659372098959154790421),(131,102265185853589),(158,1040437628137422984),(159,1148545462221480112),(160,77078356160948071067795645),(161,127008023060627),(163,160531650748420),(171,999917878961578119),(173,887308094182588581),(183,168),(186,905329639316308103),(187,8523409192380991725769),(196,15827882929327721586717),(197,1751958533056086060),(200,8781695134059420057773),(205,8560320682280187363476),(206,107598678058756990325727277),(211,9335106464568734785710),(212,76169411045732989051043988),(213,102762421323925919114084425),(215,1067465272343003277),(221,9408965512751396298927),(233,8560158544446727987336),(235,128655813984433),(243,252563344724350999821138575364),(256,124826092160020613624643610),(261,1148553159809392795),(262,9076798003793396162710),(267,1747430194417074204),(277,1053946228801650845),(282,1135011022027219100),(288,1053948428495978655),(290,13208364209916567396422),(302,1062977070777917636),(304,125906229469331),(306,564565947730717414970379796612),(307,108311694327940),(308,109411205955716),(309,116008275722372),(310,124804368744580),(313,107599010100150317097787465),(321,8560262140434175819909),(329,954875284611965060),(330,1026932878649892996),(331,1026937276696404133),(332,1026937276964839556),(339,954875284611965093),(340,2150187984958800258232302042628102),(341,12027736550504854511622),(343,74357719601440902302261449),(352,115465033922674080715825183),(353,963883583378350214),(354,1035941177416278150),(355,1035945575865442438),(359,1148555358362910895),(364,66498779337646440900370566),(374,15053020595190753755202),(376,1022438075987951764),(379,113809252466820),(382,120406322233476),(384,1139531116745236680),(390,812121612837113087063264665670),(392,126035128835749417312296977),(393,1139538264174731440),(397,139101979844796),(400,12987084341976450662477),(403,13208337187768711651407),(419,9371972920119111884869),(426,8634107674520226177159),(447,12544200349672429617172),(450,33551602663459632861003820),(451,8818336396986193051784),(464,316947712743185841699125010449),(468,999917878962077846),(471,1013428127551529110),(475,31133566489239492302766102),(480,102762421346446116274118676),(496,126035018123768025208995866),(504,986407079945396372),(505,1013430876733325493),(508,139102516584605),(510,106390195064580722116984861),(523,959366238378991749),(534,1139548159779184797),(537,139102919237789),(540,981888633220071579),(543,1135030266232471708),(546,122408425186410819356295234),(547,21270224085809726762340898206812454932),(552,1062977070912282788),(555,4259616578595242576901113608716007245974175775),(563,8302007728899599098006),(574,314470321470415540720478142508),(576,1071984270166769830),(586,9076811512392852226198),(592,15436906723),(597,107598714970261185723138084),(600,1130525566757953671),(602,262468981064678267941168398340),(603,130857722839121),(611,8412530547011919970436),(616,1842008532686258180),(621,8412688192242479177875),(622,8560329705974398263431),(623,8523422693281852891271),(643,15771435102),(644,129202683445333),(645,8560262142083443769477),(648,139101979811997),(650,1639378441399271468),(656,631425590996300850455075225772),(657,1148557008569901229),(658,1135037413527748780),(660,115457138711704185628008527),(663,1648378493358686254),(664,1648386740299874350),(674,1144045712428351662),(680,9408902454662783434928),(685,38689463596342411526742036),(689,21270183520990519459000050312444084246),(691,2109625641027444646751467171266582),(693,125359158239381),(719,114852675792886372512522269),(731,114852675801898521180602428),(739,103366958029716727928528918),(744,129206911672454),(751,140203706269886),(752,9298185943824139460677),(758,14352044320389790793794),(759,1787965337157812228),(760,106115489980583),(761,1823994134176776196),(762,1819512527466643500),(763,7748447747163028619411),(764,8458081755156015568616188358983740),(765,3547447),(766,316941969976585270539126980678),(769,3547421),(771,2048756128993477216217928327995414),(772,3547423),(773,10810269458237556883522),(775,14499618272979467206722),(776,9371954918371362455710),(777,120960709206197),(778,13245338775502938030142),(779,3481959),(780,8634116660276118233255),(781,14942340130748496445506),(782,14020102025498824892508),(783,3252551),(784,99515802632276),(785,129202415255684),(786,1652857348336697348),(788,2596405950115504683263794637996040),(789,3481929),(790,3514697),(791,1031430430090764457),(792,92368775725188),(793,14610298737421724516418),(794,1026900988382969956),(795,900800198816596040),(796,954843394345042004),(798,8458230324885248585012813404741700),(800,3514709),(802,13208364209916567396390),(804,38689205310397983312461855),(806,3481957),(808,105562915258500),(809,1134987379439861884),(813,3514721),(814,103366241058973),(817,1032474637598514425730978979908),(818,138001327235220),(821,3383655),(823,945899833764012802368588152894),(824,6896645719727638112269359454502980),(825,316947712743185842798569603094),(826,1643872141999194156),(828,959376132037296262),(829,954875284611965077),(830,38690238382111505666170940),(831,15237560107816880586802),(832,1143994578694602878),(833,1035908187637710950),(836,4686036001856426803260),(837,9408852906269715611798),(838,125908377215123),(840,1008886589873487968),(841,98965845491844),(843,1139538264443338916),(844,657604719426961424),(845,108211478896886720471162887),(848,4685909891720206073878),(849,38689906336215678711308310),(856,1022440824767094985),(857,1148557007496159389),(860,1693423835615502409),(861,126035128849273411341033549),(867,9298059812248247607377),(870,1612345298226036774),(871,316951037953272569682679496766),(874,140204712960220),(875,9408979012007151444116),(886,127005338443912),(887,484582695882368074248633490742018696577090),(890,9408911464059450671280),(891,711649014467035166),(902,1031442526463713481),(903,9335065928324669931654),(904,9408969986663605567636),(905,9408974512256620175567),(906,1008926177124515936),(907,126034354072504369630814285),(908,4722834907814265790484),(909,1535797850066976856),(910,38690238382114254847967320),(911,54708616267050324733894729),(912,3468402264857574031380),(913,77078356106898279945904287),(914,4612154446121257369688),(915,574473094970082794893888102536),(916,8634058124478226407589),(919,8560262142083443753129),(920,8449581680390435315848),(933,4624919275726687709106046033952856),(945,103366958002694580072947734),(956,1139541563179376841),(957,76170776109298042581254292),(958,118760477474949),(959,9408893443614701092999),(960,9371954918370355814558),(961,108202919607636520111628361),(962,1139548160584810669),(963,68916741616796748334940308),(964,1144039664711114852),(965,139102986346669),(966,1013431976714739913),(967,9408839397120100843670),(968,99516809379987),(969,8523395679932774531204),(970,1031423831812767891),(972,7969930299079226892424),(997,1925216),(1001,4686036001856158359583),(1012,116561655111769),(1013,8523368650087532626056),(1014,123159665180761),(1015,123159665344601),(1016,14093889002893778599998),(1017,14093889002893778599967),(1018,12617996333166656921622),(1019,1540282755446382623),(1020,1148546560793501868),(1021,14093889002891698135102),(1022,69823140833611887920095368),(1023,3416421),(1024,38689906340720927941787728),(1025,9408812373322977894598),(1026,3383639),(1027,1720444885033295903),(1028,3416445),(1029,2596457951153752739106110466359356),(1030,2596457951153752788647355769127000),(1031,1044961022799421613),(1032,2231322579063310946033274303594518),(1033,140203706269907),(1034,8302007721203017785480),(1035,12617996333166656643094),(1036,9335115471769868869780),(1037,140204713017564),(1038,287233222348656069942127542292),(1039,9408839395470833500310),(1040,1148536666665402527),(1041,3383679),(1042,262470492037476332790507159556),(1043,1031427681311695017),(1044,12617964806319058239519),(1045,7969952822025367224453),(1046,959382182841196677),(1047,130304208502884),(1048,1067469668241670228),(1049,119309091897416),(1050,1724949033812557912),(1051,140204712886460),(1052,990910679573217461),(1053,1053948428160475305),(1054,76473265962750964663812252),(1055,1144032512986611838),(1056,869287647956467848),(1057,12952797214),(1058,1013431976714764489),(1059,1148557007965921461),(1060,316941969976585270539126980630),(1061,316951037953331118127237005400),(1062,8560329674634894049415),(1063,9408893446913168605343),(1064,119303454769224),(1065,786462),(1066,15101067294),(1067,1843230),(1068,8191327264457542975623),(1069,255046176938117856474140295190),(1070,881448370657337257603008897060),(1071,3416405),(1072,2596435660676447550409189578391572),(1073,119309897203784),(1074,13023824702788267032646),(1075,8523368657784919367830),(1076,1044931881915957381),(1077,29319919527918515213860884),(1078,8302007727800893153481),(1079,119309897302088),(1080,140204713017532),(1081,589330189420618157237992784041),(1082,106113475526684),(1083,9999908892),(1084,119687567288493311217205314),(1085,7822288786995836600404),(1086,7969952819276588228756),(1087,1139548159443697773),(1088,106115624304815),(1089,109961162686536),(1090,139103590645948),(1091,9408911461862038323398),(1092,67103426737415239834312830),(1093,120960574890117),(1094,140203773083820),(1095,1148557009240989885),(1096,1144031963700273247),(1097,117110606307475),(1098,106115624304809),(1099,968384434159108228),(1100,5132024102819174754963721633185968),(1101,1139548159443738805),(1102,8560185559446818193543),(1103,631425893227580086235621040293),(1104,968384432145875092),(1105,1148557009710989502),(1106,139102986543292),(1107,139101979771037),(1108,1843380),(1109,1474656),(1110,15101231188),(1111,14227865684),(1112,14362083414),(1113,1044941227764777096),(1114,140201625632927),(1115,1286240),(1116,10536878110),(1117,139102986403949),(1118,3449209),(1119,963883583378350217),(1120,9076870067985376362662),(1121,38690312137562053356986430),(1122,9335052421375286984858),(1123,316947712743185842798636736541),(1124,9335065933273479381197),(1125,8560329678483520290951),(1126,1040442026653720711),(1127,1071984268623323333),(1128,1148555359906750654),(1129,1139538263033618601),(1130,7748727258272121426105486132363286),(1131,37782769222624240525287444),(1132,1071984266475577509),(1133,1071967223843987592),(1134,1044941227764793480),(1135,905329639316308104),(1136,9076816019291618558130),(1137,114856107175521057925709940),(1138,9076816018191502762162),(1139,1148545463832068262),(1140,8560262144832491298952),(1141,3449175),(1142,14130629347210840129558),(1143,14020097521899197530204),(1144,1148557009711120606),(1146,1139539361270243502),(1147,38388006945224996063739989),(1148,1139531116677685405),(1149,972895731307405448),(1150,13023977846618423279678),(1151,38388006895682650980876319),(1152,9335160511064878760114),(1153,990910679573217413),(1154,1026930679088848965),(1155,9335065929974877429893),(1156,130857454665901),(1157,76171108339870595209101516),(1158,140204578291884),(1159,999917878962077855),(1160,76171108339870595208839340),(1161,1026930678283542597),(1162,1026930671908069381),(1163,135802303979684),(1164,887312492832915590),(1165,1053948428361834670),(1166,1071986469257322701),(1167,117658348609669),(1168,9335097462319832473764),(1169,841834289141892124979080306756),(1170,841834289141892124979079913492),(1171,12987084341976450637853),(1172,316951037030912844700194586694),(1173,1148557009711120574),(1174,8560320698775009263749),(1175,1013431976714756297),(1176,9408947493956987871391),(1177,1139529467276443805),(1178,102764192319445585512538194),(1179,6896583826352857130471322857152594),(1180,9076811516241478590614),(1181,12618253038345417015366),(1182,954849988260298775),(1183,972895731307806868),(1184,1031445275242733749),(1185,130857454641328),(1186,9076770979996205637767),(1187,316947712743163321501763649604),(1188,106390195055573523063562325),(1189,1925352),(1190,869298644079460476),(1191,103366241173525),(1192,102762421305909871135719444),(1193,1026924081684324520),(1194,15302557813),(1195,1148547662855143593),(1196,8560302678878136598664),(1197,1139516271526060060),(1198,572025877991956511),(1199,21104030009139818081447655068085469228),(1200,4722834908913777418262),(1201,119859720708242),(1202,4686036001856561020990),(1203,54708616267050325069439049),(1204,881501563836135678651706933252),(1205,139105000005820),(1206,77078356160941473930887326),(1207,972894631594852533),(1208,9408911461310067622054),(1209,124807187701924),(1210,140204511650014),(1211,124806717800596),(1212,118211795779765),(1213,8302021240249378193558),(1214,841837009926021082789779775561),(1215,1148555359906619582),(1216,1031423832416747653),(1217,1013428676904665257),(1218,13208332683068834390054),(1219,1139531664621674661),(1220,1044931332160127112),(1221,6494037633200664150150),(1222,316941969902780279295687516182),(1223,140202632265903),(1224,15771435095),(1225,1139539361538744494),(1226,9076870068535266418886),(1227,7969952822021810364549),(1228,103366958029716727928602697),(1229,9408947485157740609695),(1230,1134993975838171159),(1231,1130533264211607716),(1232,77078097852481245260644511),(1233,135802303979668),(1234,1144039663100477545),(1235,1026930676807311390),(1236,1026937276695650388),(1237,316941969976585270539127005206),(1238,16913301621),(1239,1013431976714764495),(1240,1148541614803321039),(1241,972894627567829125),(1242,15302295669),(1243,125357748813929),(1244,1135032463845720169),(1245,9408879935012627415209),(1246,316951038064011582569494282325),(1247,2596405950115430896283651173130248),(1248,9261373529272213880982),(1249,959366236768223379),(1250,316951038063953034124936806462),(1251,102762974748767778006278212),(1252,14093889002892771991583),(1253,1148557008100319422),(1254,139102986404027),(1255,1148557007630377119),(1256,9408812373322977894601),(1257,9335025395928628043977),(1258,119860593524928),(1259,1144034165945630846),(1261,990910129817329812),(1262,7969961827575153287318),(1264,574473094970082798742581878982),(1265,1139534415481462938),(1266,37480722203628425615786028),(1267,1040453574143418569),(1268,1139542110049312935),(1269,8596993480850920480900),(1270,9076798001593164652694),(1271,869298644079050780),(1272,1148545463832150192),(1273,107598678076773038438522948),(1274,1148557009039663285),(1275,990891432280555627),(1276,881448370657337264750505599044),(1277,9335178529861501706414),(1278,8781695141208057897161),(1279,1148544913740849353),(1280,108312969494662),(1281,9335165015761937146024),(1282,1148538315999994054),(1283,9408884439714182586569),(1285,138551351058529),(1286,623989487689483388551901184148),(1287,140204712624301),(1288,140204712566957),(1289,70730204196258027646017668),(1290,1148557007965823133),(1292,9408947491757964665004),(1293,1148546563343655089),(1294,1031427680908943508),(1295,140202162692255),(1296,106115489988671),(1297,70126220906306276918108296),(1298,8523368657784785150088),(1299,68916741670855888258367620),(1301,139103590383803),(1303,9372080983420290474079),(1304,9335178529859219923118),(1305,99139185693987378546917384),(1306,2596462903820604245338181943885884),(1307,314474553190431071833998983199),(1309,70730573144651400432124101),(1310,4746648413806832134428326526255252),(1311,77078097870501145153880262),(1313,7822068058931142991945),(1314,9408979016953410085045),(1315,138000857333908),(1316,140202833731774),(1317,106390194929471083826978833),(1318,15348127970173423124560),(1322,968391031363379333),(1323,574473094970082794893887996036),(1324,13023815695588877959188),(1326,13208945174268498190374),(1328,14093889002893778731102),(1329,106390195064580722184093727),(1330,1148555360443285679),(1331,140204712829133),(1332,1148555360443162783),(1333,8634035592734449189021),(1334,1067469673342738564),(1335,126457260343401),(1337,1067478469435760772),(1338,1765480330611507246),(1339,881448370657337264749968695332),(1342,9408947490108965724358),(1344,1589841044991443032),(1345,38689906340720928076038232),(1346,1148557009710604447),(1347,1076488417469587590),(1348,8523368657784919343254),(1349,9076770979996205965462),(1351,3088737),(1352,13909421545661928276056),(1353,117110606307506),(1354,103366241173661),(1355,139105000005852),(1356,9335178504569244393604),(1357,13872528067960473583689),(1358,9335065929974743072916),(1359,139103590645979),(1360,1139540462862344349),(1361,1040457422434017446),(1362,1044961021591658672),(1363,124825428261900238447108166),(1365,9408979023553231331518),(1366,972888031773245588),(1367,1022577162761974260759985315922),(1368,1062977069368484009),(1369,12953387038),(1370,950370032092782724),(1371,5152341173534742346508954449985686),(1372,972894631594926228),(1375,9408879927867479834831),(1376,8302007727800557535380),(1377,9076798002144061571207),(1378,999917878962151559),(1380,76473782489603824818888836),(1381,1044931881915957383),(1382,140204712763580),(1383,1139528917520589001),(1384,118209647952019),(1385,1139534415213011125),(1386,8560325171035266678918),(1387,9408852908468806017232),(1389,1071986467646464175),(1390,1013428677844263047),(1391,1044962122512498852),(1393,9408852908469007302810),(1394,140201759989950),(1395,139104060408019),(1396,8781695141207319584934),(1397,9076798003793396162695),(1399,116010624778388),(1400,140204712960188),(1402,9076770979996205375583),(1404,1062977069301235887),(1405,4990042282019735149658621567631494),(1407,1031442526463664276),(1408,140204712976574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720288,get4 s2720288 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720288 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec2e888a10589 0x11409382508a1b 0x1f9422987070a1a 0xea41d5881f0b26) (w 0x14243d9836f079a 0xbfc0cb81950e82 0x11044c887bf0f96 0x110444440458a0e)) (q (w 0xbec06480c30c46 0x1c1c22982ff05ea 0x11406387cb0a0e 0x252a022c9910f7e) (w 0xdf2022c04509c6 0x256a0cac27b13f2 0x17945304197844a 0x107421589d484a3))) (q (q (w 0xbee1ae82e085eb 0x13e42ab42ff89e6 0xa74412441d8a2e 0x4bc374427784ee) (w 0x10ae2f28774853b 0x13b4299849f110d 0x1d4c42387cc8a0f 0x27dc3ac45098f9e)) (q (w 0x1dd436a876c8a1b 0x1d5436a875c8ba3 0x25340f946238ebe 0x9c415182768d8b) (w 0xa8e09486ca84ef 0x2342373c0bb0739 0x14cc46047078a66 0x12e23a0c58f093e)))) (q (q (q (w 0x1504478475b8aea 0x12e23b9c8f50b1e 0x1dcc3b747a589da 0x1dce0228847106e) (w 0x86010827703cd 0x1fe20f3c49f0f49 0x1140cc47a5808a 0x90602282408333)) (q (w 0x24423d9c045113d 0x11411547bf808a 0x1f2e022891a8457 0x213a3f0c0451215) (w 0x1144c947e5808a 0x213e02288f48ff3 0x32444c0451341 0x1140d3400d808a))) (q (q (w 0x460228010834f 0x1dfa009c0450025 0x114391477f808a 0x227e0228a308e47) (w 0x2862460c0451479 0x11451d48d1808a 0x23d60228a6a91e7 0x75a485c0451555)) (q (w 0x11452241d7808a 0x246e0228a1a9223 0xd524a5c0451425 0x1144fd4355808a) (w 0x20ee022883a92b7 0x1482394c0450e51 0x1144394521808a 0x1866022861890e7))))) (q (q (q (q (w 0x1872022c0450281 0x251a0a0c7df0bd6 0x18762c384070bd6 0x251e09781390dbd) (w 0x1a4a46bc40711ad 0x4bc36f4991801a 0x62c10b49938ed6 0x85e284876a8317)) (q (w 0x3400980110d05 0x13d42998a3e8a13 0x14ec3e549a18b1e 0x1efc52e870293b3) (w 0x237c0e9852102c2 0x49c37c806509fe 0x259c342866b03b2 0xee42c385eb0b2e))) (q (q (w 0x49c38449df8946 0x210c55989df13ef 0x27e609386f093bf 0x2fc1ce49df93be) (w 0x26417285ef0536 0x48440086d30682 0x1cb4032807506ca 0x161c2cb8685100a)) (q (w 0x1cb427f86f30772 0x9f413d890510f2 0x282c30e88d704de 0x1d425183b906ca) (w 0x1e0c3b740bf8eea 0x1daa43cc5270a66 0x277c37980bf0252 0x1c2c0938776817f)))) (q (q (q (w 0x14ec0b840bf817e 0x74c46f87bf0a42 0x134403284ff0062 0x1aec0d582ed0f3e) (w 0x76403a84a310be 0x13464ec825a85db 0x13fc0e987a50f7e 0x1f1a290c1d900ca)) (q (w 0x14843cf87631342 0x191c3b1c39d0536 0x26c04c80bd05da 0x128c1b28139128e) (w 0x1f32176c3b902de 0x1d8a176c2ed0272 0x18ec4028139017a 0xd941dc85870702))) (q (q (w 0xbb6251816f05da 0x255a3b1c44d1155 0xbb43b149a18a1e 0x113422c84550882) (w 0x4e43e742ed817e 0x2fc22682ed0ec7 0x19427f895885db 0x1d94437826f13b3)) (q (w 0x277e3b581ab06fa 0x205406f829b1275 0x6a249dc3db00ca 0x21e42ef85d90ae6) (w 0x2014335893b0eca 0xd9438889df0c76 0x1dac39683b90b0e 0x25642b5849a90f3)))))) (q (q (q (q (q (w 0x239a49dc4ff06ba 0xa6c3b784f502d6 0x1d9405e8829103a 0x194431d88051276) (w 0x2ac06d80d90702 0x22dc43c8097013e 0x128c1dc858706ca 0x1ddc3a3876b0e5a)) (q (w 0x110405f844d05da 0x54427d819a817f 0x8842b988d08337 0xbb60a88a1d03de) (w 0x207600980111321 0x1c0430e826f0335 0xee41b2844d0e12 0x4e417687c49053))) (q (q (w 0xbb4093882885db 0x27e2414c0970882 0x14c0b84879889a 0x146c0c3817f12ae) (w 0x1d5427d87a5029a 0x22aa473c24703b2 0x2fc0b7882910f2 0x9bc0cd875e9053)) (q (w 0x25c1dc83650c3a 0x20a43f387630fae 0x27da30ec16f017e 0x61a414c44d11ae) (w 0x13ec176815101b2 0x22ac09c87c503b2 0x1d8a176c4411052 0x187417687e711ae)))) (q (q (q (w 0x1762176c0bf02de 0x8ac2b985790a76 0x54450e877b03de 0x15bc2a384ba8c3b) (w 0x209c10185dd0bbe 0x59c0ea8199121a 0x19440298183030e 0x9840a8861d0156)) (q (w 0x1db43bb874709f6 0x110405f82ed0e5a 0x1ecc0f0883a817f 0xbb611281f303da) (w 0x187611289111129 0x11340b787b393f2 0x4c3184829817e 0x18744554631801a))) (q (q (w 0x20a605f882902de 0x224243ac12710e9 0x20a43b18397024e 0x20a653488888ec7) (w 0x213c43cc24d131d 0x20a42b981ed11af 0x1ddc49dc5a51422 0x12a24c8c0970e8e)) (q (w 0x143c0a2876d093a 0x1694438891712d6 0x1f94414876f11ae 0x18fc32687471422) (w 0x161c1b289910702 0x1bcc3bb85a50772 0x20a612681988fcb 0x2fc220844d0fc9))))) (q (q (q (q (w 0x7844b649178ec6 0x65441249918ae6 0x159c42f87ff02ca 0x177c1ce82370c8e) (w 0xa6417185430536 0x106c214849913aa 0x1d944378065108a 0x163c3b7849d076e)) (q (w 0x87c427876d12da 0x7b40a28151029e 0x115405e899103de 0xdec09486f308b2) (w 0x11041dc858706ca 0xa66396876b0ec2 0x26440a48a851111 0x150e0f681f30ae6))) (q (q (w 0x1b4c04d80990531 0x25c3b585a5085a 0x241425742998e8e 0xa6c3b6856b05c6) (w 0x7ac1ce814502a2 0x12643798991017a 0x161c1b2812901b6 0x143c2d285c50772)) (q (w 0x27c328805310e2 0x150e39685430156 0x1bcc035845901c9 0x4dc09481050d6e) (w 0x84442781b10ec2 0x110421686d30a86 0x190c301876b0b4a 0x18fc326863b100a)))) (q (q (q (w 0x1ddc48b82990702 0xee42c380bf0ec6 0x2fe3b1874706ca 0x15e40f0888d0bc5) (w 0x10b627f82e48533 0x260a2a1c4f115bd 0x145c260456787b6 0xf6c4ec476389f6)) (q (w 0x245e24e84ac911b 0x15cc4c8824d1145 0x54450e81ef109e 0x22e415186de849b) (w 0x1c2409086e88547 0x211c50a86d29173 0x11341fb88b91307 0x22e605f8409080e))) (q (q (w 0xa8a46bc8d7106d 0x235c37f42a39172 0x105442b84410f9a 0x22e405f83f70546) (w 0x76c27f81848547 0x264c20a821690af 0x85e45c80bf07ee 0x276609c81310da5)) (q (w 0x5442a149f7882a 0x85c4fb80be93f7 0x28260dc8ae493ef 0xedc3b2886f1089) (w 0x9340f7876d028a 0x28240be424d8ee6 0x2b8c0b3831713aa 0x36c08386510936))))))) (q (q (q (q (q (q (w 0x27c05581e901b2 0x213c4b68571049a 0x20dc4c885c1043e 0x41e09c87750b4a) (w 0x43c05f83f70882 0x85c4fb816f017a 0x1d1a10bc8b90546 0x1d4c226824d93f2)) (q (w 0x85e10b88a9042e 0xa8e0e781d50331 0x1bca0c0c4ff0302 0x1baa18bc8750242) (w 0xe5c44884090242 0x1dda05fc217017e 0x85c05f87cf0272 0x85e0a88762817f))) (q (q (w 0x10b21dbc4ff05cd 0xa6c165876500ca 0x2a0a165c34104de 0x11ea216c3b90b0e) (w 0xce6451892b0672 0x17823b9c42313a9 0x17ac3ae819b0a42 0x1354163486f84de)) (q (w 0xb9426ac555008e 0x19427f813f11be 0x1ad41a0834b0e9a 0xbb40ec81350916) (w 0x19541be826f10de 0x191c402809710be 0xd941cb87f50e42 0x21be21683b90b0e)))) (q (q (q (w 0x1ecc2f581271339 0x1ece216886f017a 0x211c437c12f0da1 0xfdc2038409053a) (w 0x1ece0b780bf0f66 0xdf41cc82cb0911 0x1a3c42f88050cb6 0xd942cb86870d0a)) (q (w 0x4fa451c3b90b0e 0x229c0f089d50546 0x1b4c0cb8433152a 0x149c122443389fe) (w 0x2c044ea876f0ef2 0x24ec08d847908e2 0x215c09f84d48237 0xb9408d813b03b6))) (q (q (w 0x121424583410596 0x194137819b0eda 0x241421980fd09fe 0x19541be826f0336) (w 0x25c3a3885f0c2e 0x1c84323864b100a 0x161c1b283970fea 0x46e4518a0b0772)) (q (w 0x275209fc3170da5 0x1f94165c47108f2 0x2f44518a0b0de6 0x5bc3d980bf0236) (w 0xa8c29d85528237 0x170c18a821f109e 0x46c2d2851d0b82 0x2fc0b788a31416))))) (q (q (q (q (w 0x46e3d987470f66 0x10243ba89830e8d 0x1ecc08d83f7080e 0x10ce4ef876c8237) (w 0x14843e282750f3d 0x4e4176826f0336 0x9bc0cd843288f3 0xdf423c843386fa)) (q (w 0x1c84323809710be 0xee42c383650fea 0x135642a876a88f3 0x11e4290c0bd10a5) (w 0x1f3420a894688f3 0x185e09c83f7108e 0x192e2c785411255 0x11842e0851d13a9))) (q (q (w 0x1dd408385a508d2 0xfdc09489d9082a 0x46c23c86170ed6 0x73c0be4107817e) (w 0x1ece42781e902ce 0x1dac08380bd10a9 0x46c0b784790c2e 0x41e08d88ab017e)) (q (w 0x155208dc59d07c1 0x1d921f0c35d09fe 0x4431844798ace 0x26c1a488248b3b) (w 0x1dc03980e701c6 0x45408887210916 0x1b2438582370812 0x4d4093825b0dd6)))) (q (q (q (w 0x195411281d9025e 0x193c40287e70c12 0xee44b087f50bd6 0x1ddc3a28797017e) (w 0x17ac2164073820e 0x49c38540bf880e 0x1ddc3e78073017a 0x1ddc09c81070ebe)) (q (w 0x9f44124073820e 0x9f60448692820f 0x9dc33f84c90551 0xd419580bb03f6) (w 0xe0c1cc85cf04be 0xffc42f88051046 0x258434386850822 0x166c4b285970e32))) (q (q (w 0xee42c383650bca 0x199444d40bb80e6 0x116c42141fb844a 0x61a12fc0730896) (w 0x54431784fd1076 0x9bc10b890484ef 0x112c12f84d4842f 0x1fda12fc07308b6)) (q (w 0x1a1443a82a9900a 0x17a421685970812 0x1f4a1a4c3b90b0e 0x5840ba43998772) (w 0x181c0fe86910f3e 0x1f140ee81e30bf6 0x28740f6864f029e 0x2f43fb823d03e6)))))) (q (q (q (q (q (w 0x210c1cc87cd044a 0x5d609c8349128e 0x1f1403b80e3020d 0x19c444281150222) (w 0x104c200860910be 0x1c84327864707ee 0x89405e87f7047a 0x1b0434887cd0062)) (q (w 0x2ec1a489471086 0x5d404b809f0156 0x161c1b28139026a 0x1d40b780730772) (w 0x14c0be40bb84be 0xe64379410782ce 0x1cc05f876b0252 0x4fa05fc0bb04be))) (q (q (w 0x10b44b08409017a 0x10ca09fc76b0bd2 0x191c42f85c507ee 0x121409486f30fee) (w 0xd940f68579027e 0x10b209fc3b90b0e 0x85a0bac5e90812 0xe0a0eec26f111a)) (q (w 0x217c11e843301fe 0x1fd432786470c12 0x7741dc858706ca 0x4a437980bd0ed6) (w 0x4fc0cb81750ed6 0xaa431d40ff80e6 0x161c1b281dd0ce2 0x1dac42987b30772)))) (q (q (q (w 0x364369865102ea 0x3fc053809f0156 0x5bc03980bf0eea 0x1b4205dc0bb04be) (w 0x1d1c455812f02ea 0x5f44f58184817f 0x97c05d80be81ff 0x6d4297407380e6)) (q (w 0x13ec28b875a8177 0x22343b240bf952e 0x1d9409786d8827f 0x7761a0848e82eb) (w 0x1dc210bc3070599 0x1c1422587c9025a 0x201441182c10b9e 0x140c28285970d0a))) (q (q (w 0x1dc409c87c8825b 0x161c09685e904bf 0x1f22096c0730772 0x105420386e50266) (w 0x4ce28285010b6a 0x1f7c1fb893505d9 0x20243b881330a1a 0xd942cb868710be)) (q (w 0x1d6439f83b90b0e 0x4ce039812d0fc6 0x97e03985eb04bd 0x97c3ef861d0ee1) (w 0x1f8c3ac873f0266 0x62a039c073025a 0x213c0d4412d8342 0x534490413383da))))) (q (q (q (q (w 0x97e29b84d88317 0x612154c4ff1311 0x177a176c1cf02ce 0x7aa183c1d909a2) (w 0x14f42a9417382e6 0xe0e117865c8693 0xe6628b84fb0975 0x22721ffc9210331)) (q (w 0x1006032856709fe 0x1c9a208c4f71099 0xffa209c4f7056e 0x6dc427882712e6) (w 0x13f41ffc183030e 0x194a216c15100ca 0x12ea219c05b00a6 0x8ac0f9445b94da))) (q (q (w 0x49c37c44c9814e 0x1356093870289a3 0x29b21ffc15107fd 0xae25e84bb0056) (w 0x14162b7857303de 0x662208c0570821 0x7b40f981e10292 0x1d1a297c22b0a1b)) (q (w 0x8a43a3456f83b2 0x54c14942298da2 0x185e4cd88888c0f 0xe6402d805304d9) (w 0x54413084fb07fe 0x18c648f877c87ff 0x197628c82810981 0x10da332c49f0731)))) (q (q (q (w 0x25cc015467f87c6 0x54427d86e5943a 0x106c214881c8e33 0xbac19782c68e7f) (w 0xa24260475b85ce 0x19123cbc4fd02a6 0x6dc0b846158c2a 0x1ece1ab85568c8b)) (q (w 0x19423efc51f0331 0x1dca3f2c0c1018a 0x23b44e44773886a 0x1e923fac44b017a) (w 0x1e9448545238a46 0x292c35b4827844e 0x214e28f87a4909b 0x170c12d851f0481))) (q (q (w 0x2c04429887090ab 0xa4c113831a90af 0x12e425d802d02b6 0x56e24f851709da) (w 0x14cc58088530a9d 0x1940e948899236 0xa4e18d8292913b 0xd3c2ab431b82b2)) (q (w 0x169c0eb82810e52 0x1ce2394c4bb0972 0x20ec0c248a38272 0x28ac2ba8728914f) (w 0x1d12394c51712d6 0x136245cc4e31112 0xcac01045418a82 0x208c2ea88c30ce2)))))))) (q (q (q (q (q (q (q (w 0x195401a808710be 0x123449488610cae 0xd9422585e91092 0x8dc45180218b0e) (w 0xa40eb83f704b6 0x1d32014c72b12a6 0x1ca425d84b90636 0xdec014849f0a2e)) (q (w 0xa603984e300ea 0xa601482250e55 0x17a401ac4090c91 0x4bc37886d11156) (w 0x52043c365024e 0x27c06d80d90826 0x10240fd81750156 0x561bd802107ee))) (q (q (w 0x784348809f03d9 0x1bb40c38253029e 0x543cf8065119a 0x8dc09c8127025e) (w 0x138c03a808704b6 0xa40ec85cb00e6 0x540a88664802b 0x5fa00ac029010e)) (q (w 0x62c043c83b0c32 0x104e24f862f02a2 0x18643a68065114d 0x1996113821b044a) (w 0x1cc2718029002a 0x7645108020802b 0x1cf409c87c70812 0x1d5c09782250dc6)))) (q (q (q (w 0x1cf200ac075002a 0x7844a740299172 0x102405e81990e42 0x1f3c0e986ed089a) (w 0x1bac385813900ca 0x222409787a90ebe 0x1d5a371c4e3024e 0x612390c7dd0c3a)) (q (w 0x1994371473d80ca 0x138c00a80290e42 0x89418d401580e6 0x145c0ad84bb0972) (w 0x138c537873b093e 0x54c14984b88053 0x56e24f83990a2e 0x1b8411b84090041))) (q (q (w 0x4e4097825b0f8a 0xdec0ec815b0eaa 0x2692010c4e300ea 0x84271888902b6) (w 0xccc1b0402186f6 0x153c09c8135062a 0x76428b88850aae 0xa427180210fa2)) (q (w 0x861bd82c909d6 0x21cc1978acb0585 0x7643fc85370aaa 0xe5c10d82270c32) (w 0xa401082250eae 0xdec00a82c909d6 0x150a00ac07309c6 0x1fd2010c28902a6))))) (q (q (q (q (w 0x1f8c09c87c90bd2 0x49c38285031112 0x1cc27187d906ca 0x1ca439d4015802a) (w 0x1ca438040298e66 0xc542ab42938df2 0xc6e28b8885107a 0x1b843e287890069)) (q (w 0x4bc09c82930636 0x138c1b2837b03b2 0xd62e5812700e6 0xc6c3eb891111cd) (w 0x764097825b0272 0x138c014803506f6 0x5403984e500e6 0x229c0e0854e8053))) (q (q (w 0x41403580e4806b 0x1fe441d803481cb 0x1d34395882f00ca 0xa4112821b0b62) (w 0x5403984e509c6 0xa427480728053 0x1e943254015802a 0x1ca2014c7f9044e)) (q (w 0xd7420e403589f2 0x153c29b87f88637 0x1d5c41781d902b6 0x28ac0eb415b936e) (w 0x150e0a886e4883b 0x1502325c0150e8d 0x15062c781990c32 0x15240d3856b0ff9)))) (q (q (q (w 0xadc0b588cd0902 0x1434055809f0ca2 0x128c39680650dda 0x192c27184e50ede) (w 0x5403984eb0eca 0x155416d86ec834f 0x8b429b81cf10e6 0x138c0d3884f043e)) (q (w 0x13ac3b2872d0c96 0x5403984e50ede 0x27a416f8180834f 0x73c3b2854f0aae) (w 0x1dbc427821f09d2 0x12ec2ba849f12d6 0x145c39681510ec6 0x1cc27181a70eda))) (q (q (w 0x1cb200ac64b002a 0x14d41574181885a 0x8b60db854e834f 0x8b2157c34f1039) (w 0x92c414422d8382 0x11462768450885b 0x5da0d7c323035d 0x11b43c74177879e)) (q (w 0x15ae1e489068647 0x197218bc0fd062d 0xf4c42c461989f2 0x19761e688fa8c97) (w 0x69a332c58311dd 0x98c25a41a789e6 0x12d623b872284c7 0x17e2371c58d12f9)))))) (q (q (q (q (q (w 0x15cc14c45f98b16 0x104e27884128533 0x26f218dc31b1131 0x17ac4b346e58bce) (w 0x6562c681948e43 0x2542273c4e70f05 0x16a43ef472384ea 0x1552394c5c50b92)) (q (w 0xe62399c34f0a7a 0x154174439982a2 0x1d8e427850c8e77 0x9a200ac3b90029) (w 0x6442a04783856e 0x3c41fa41918546 0x1f5c27287dc81e3 0x1d5427287568a83))) (q (q (w 0x19437687628f1f 0x213c4e681988fbb 0x13ac27287a28fbf 0x1e8427487d08fc7) (w 0x22fc43947e38fc6 0x1fd60c985370dda 0x28ca074c37301d1 0x10bc2ce47fd8536)) (q (w 0x1e1440d4829883e 0x6e40cc47858b4a 0x127c0a9892c905f 0x147457389d29077) (w 0xa60148856907b 0xa2c008801304cd 0x9ac1c948578522 0x4400688f30026)))) (q (q (q (w 0x77632a81dc8727 0xbce17782f308f5 0x216620f842f1039 0xaf4270833d0091) (w 0x13e412e80f2857b 0xe32079c517050a 0x96a12ec41f06e2 0x177a19ec87110a6)) (q (w 0x20a42388837111e 0x92445a8a670b3a 0x16fc25b848a8b3b 0x1bd423d44b787ee) (w 0x11ee2ef841f0b7e 0x29cc0af80d90551 0x206c1c68903071e 0x14ec2b8847b0daa))) (q (q (w 0x95411387f9008a 0x237a022c1d9067a 0x17a43bb46d580ca 0x9e613c86248deb) (w 0x182403881f50229 0xe7c0b0864f0392 0x1c605e82a110b6 0x14ec23d86231066)) (q (w 0x1e940eb8199089a 0x89c10d86f10eae 0x121400a85b1044a 0x1caa014c3970052) (w 0x3dc005815d0d8a 0x75c19c8573041e 0xcf43d281d903a2 0x16944b583970b62))))) (q (q (q (q (w 0xe2424288710a3e 0x1acc0148837083e 0x116022872a8053 0x121402240f7844a) (w 0x18745014045872e 0x25ac3d28339008a 0x147c41b841f0b4a 0xe5c24280f710e2)) (q (w 0x17a41de80298052 0x1d14242803c808b 0x17a402280f78ebe 0x15c44318838808b) (w 0xe5c495847b00e2 0x1cb40e7853b002a 0x129a038c84f0de6 0x38c287853104f2))) (q (q (w 0x454088881b065a 0x19543308609096e 0x204455381650c9e 0x1134150885b073e) (w 0x1cf2088c49d017a 0x6f4088876509fe 0x1cb40e78071046e 0x1d84242858509ca)) (q (w 0x1bcc1fc86d3089a 0x1d1c427853b0362 0x11ec0e7872c80e3 0x1d92088c53b072e) (w 0x195427c88050b8e 0x4440dc84b70a9e 0x1c43b685d10a2e 0x2f422684850b62)))) (q (q (q (w 0x1d1c427853b0de6 0x1bb403287f480e3 0x1cb427a8873066a 0x14ec038876f12ea) (w 0x28441cb821f109e 0x268a038c7470b4a 0xa845534111815e 0x12a427f86610eca)) (q (w 0x7cc0e781450aaa 0x23c419880af0a1a 0x139424e872d0222 0x1db42c288710a1e) (w 0x275429c85a512d6 0x299c3a38837083e 0x15542be81728223 0x1cb427a88870902))) (q (q (w 0x1dbc4ba83350662 0x107c4ea85390222 0x299c2d28071106e 0x1c63798747089a) (w 0x17a41de80450dea 0x6642388878808b 0x894113821b103a 0x1672088c249116a)) (q (w 0x20dc20f881d0c3a 0x92453388b50222 0x5760a481ea8223 0x225442a82410af2) (w 0x1d140b9c22503b2 0x1142f481110ebe 0x275412588b483eb 0x235c43c841f113e))))))) (q (q (q (q (q (q (w 0x1bd42d28a670596 0x11602281f50e8e 0x63e0c6818f049d 0x2a5c05f85a710ad) (w 0x7d61df879e817f 0x1ca210dc46112e9 0xdac4cc42278ff2 0xf402287528493)) (q (w 0xd3c174424b82de 0x114125876a84f3 0xa8c57c8198808b 0x145c2ba85a90316) (w 0x4e4022418b89f6 0x206428e83928497 0x1dfc07d42a38602 0x81457140fb8dae))) (q (q (w 0x1e1440e823106e2 0x1d7c0988a67106e 0xd6c24d4231884e 0x2bc151432d8906) (w 0xfca151c42707ae 0x14ec4eb833986e2 0xa8c27f83e10626 0x109c3c587df039e)) (q (w 0xcb44ea42318462 0x109c1eb81290602 0x9a2196c5cb072e 0xdc41c780a10802) (w 0x159c445848302be 0x234c19ec3d50252 0xcb41ae84ff0f1a 0xcb62e58427072e)))) (q (q (q (w 0xce44ea43898546 0x73c1c484ff0626 0x8c4196878b0fbe 0x105c14a4231884e) (w 0xfcc0578a9d0afe 0x159a196c42707ae 0x1d1a19cc78d066a 0xce411882ef065a)) (q (w 0x11412584270462 0x62c05f423182de 0x109c11880bf952e 0x126a022c16f008a) (w 0x5439a418b869a 0x18743a74231808a 0x17a43db87670462 0x1143d68045002a))) (q (q (w 0x1144564231802a 0x1f7a022c231002a 0x44401442318f16 0x4461de81f48053) (w 0x7d61a2840d0921 0x23f2125c3d90e75 0xce612d848d046e 0x173a0cbc1970451)) (q (w 0x1fec4cc40bb8176 0x155429b82268453 0x123c246834107ee 0xef401480f6844f) (w 0x1c6038877681ef 0x1cba1a2c4ff030d 0x2ac43b28863050a 0xbaa1a6c4fb0a2e))))) (q (q (q (q (w 0xa141ec806509fa 0xb0407b80708713 0x15742cb86851046 0x11408780bd0736) (w 0xf44fc4071877a 0x1bcc09286b681ef 0xf43b6410f81ee 0xe6e4da85850727)) (q (w 0x1c4247834b021d 0x1a1434788050cb6 0x1214022839b0b2e 0x2ac2087c16f077a) (w 0x1c43a3880503ba 0x11427d851707fe 0x776087816f077a 0x7741ff80f70e8d))) (q (q (w 0x43e087816f090a 0x77640288230451 0x222c05787e501bd 0x218c379874700ca) (w 0xfdc03880f70eca 0x1a3c402865b091a 0x121402280150d0a 0x1c6087816f077a)) (q (w 0x8a63a6803d0ec9 0xd0414d8865091d 0x19427e838905ce 0xe6c114828507b2) (w 0x11403885970aba 0x43c0b783bd090a 0x43e1ec8aac80e3 0xe6e1c6826f0ddd)))) (q (q (q (w 0x24ea1cfc0b90ce5 0x1d1c3bb86f3015e 0x11040b7848501ee 0x1c6038844d0896) (w 0xfe628184e70fb1 0x261430781b314e9 0x1b9a0d9c3f909ce 0x1342ff800706da)) (q (w 0x1a6c16682d30036 0xb92003c0750542 0xa200dc4fd050a 0xd32014c5cb077a) (w 0x2f4350878f0682 0x130c0b78015047a 0x237a026c07109d2 0x145c3fc8065045a))) (q (q (w 0x13438082930df2 0x1394271816f024e 0xa43af807109d2 0x194412e8010809b) (w 0xa14056834f06ae 0x1d94079834d0d1a 0x5402688630eda 0x1c427484e502de)) (q (w 0x11416080f6809b 0x1d7c0b783bd090a 0x89c32a88051046 0x76409388910eae) (w 0x138c1de8045072e 0xb9a079c16f00e2 0x19434682850f06 0x3ca07bc83b07b2)))))) (q (q (q (q (q (w 0x1db2014c04d0052 0xa43a3404d89d6 0x3ce1ff83928053 0x1c4272816f090a) (w 0xf43b742278052 0x8a405787dc84bb 0x121407984eb04ba 0x89c014807102de)) (q (w 0x1dbc272876c8053 0x1db4275876480e3 0x1dbc274876481e7 0x1d5c274874c844f) (w 0x92c15884828453 0x4a438786d706e2 0xd741ea80af07e6 0x20f212ec4270f1a))) (q (q (w 0xb82149c3d5084e 0x1d4a169c2eb0076 0xa6014876b007a 0xa962fa82a50be5) (w 0xa8a014c02902dd 0x4e43a3832d05de 0xcd407d833c8547 0x159c445825d11a6)) (q (w 0x13fc1ae82930f1a 0x109c1cb83d70546 0x3207dc02902de 0x2fa12ec34f06ae) (w 0x3ec0b78029084e 0x136402382c28053 0x261c3ef40bf89ae 0x64c11840fb909e)))) (q (q (q (w 0xa8e02986908527 0xb962f783030c65 0xcb62d182390ba5 0x26ca19eca0504b9) (w 0xf241d3434d80ba 0x13fc0b7436d86de 0xfe629a89948727 0x75a206c50b04cd)) (q (w 0x185220bc25b041e 0x3d20b1c23b02c6 0x45c04782050212 0x8ee1ae8300822f) (w 0xb12180c41b1089 0x45c07a83a9001e 0x1d1a08bc5c5040a 0x83404780f50526))) (q (q (w 0x4a44f181170b26 0x169c17c81310272 0x4e43b483010836 0x8ec3b3408f802a) (w 0x23c20d849b0272 0x1d3c00a8750811f 0xa400a863881eb 0x62e231818a822f)) (q (w 0xbfa11dc3370aa5 0x3428482671296 0xc061e780110026 0x164c1d3857b09c1) (w 0x11ee2c888f088e3 0x23a241c35b1039 0x161c3a7408f88be 0x12de2b689c08953))))) (q (q (q (q (w 0x142628e84e78b82 0x14c62dd85590b79 0xea41d683eb08fd 0x14fc15c888687d7) (w 0x47419d807c88ff 0x141c0238740823b 0x14fe28785308677 0x15662b9857f074d)) (q (w 0xa8a2aec0730ed1 0xa43d642a380b6 0x1f2c286459d802a 0x11cc236881c8a1b) (w 0xb844a2840c8b47 0xacc2c9814307a6 0x1d4401480f4881b 0x114628b845081eb))) (q (q (w 0xb3210bc30b042d 0x249214fc327053e 0xec2193c5870786 0x177c2bb8539058a) (w 0xb122d4c5910bba 0x19f41c045bb865e 0x171e52c84888b7b 0x16f22e8c4651271)) (q (w 0x22ec25345bd8b0e 0x119a2f7c56507ee 0x2b0a233c3d1018e 0x64444345f588be) (w 0x13d42ba85ab0b5a 0x8ca0c8c9750a66 0x91e101818d048e 0x1c7a2ffc0ad0721)))) (q (q (q (w 0x101c3f34615882a 0x21741be4623802a 0x18962c6885f0ffe 0x8321fcc2b907f1) (w 0xcd442b464f88de 0xdbc3c983ad07c6 0x108400643358b26 0x17ac40046738862)) (q (w 0x160c20783a08d37 0x4e401e875e8d43 0x1ace3a287770f6e 0x75a350c5eb0d41) (w 0x181c0f346d792a6 0xacc17f445188a2 0x181e14385fe85ff 0xe3a373c421071d))) (q (q (w 0xeb2052c373014a 0x112c51a46ef8186 0xab4006470f8bce 0xc5440e47299296) (w 0x57a39dc3e30662 0xa2c560473d831a 0x32406186928517 0x1d1609387468e83)) (q (w 0x1bc23bfc1c50331 0x10d42844783818e 0x23e41d48475103a 0x11d61a88482886b) (w 0x155c2aa81ad0efd 0x4d435a44838406 0x1dfe11e89f88a13 0x101c2c5836510c1))))))))) (q (q (q (q (q (q (q (q (w 0x1e4e1ab8aa48f0b 0x7460e887f90839 0x160220ec3c70d41 0x22404683ab07da) (w 0xcd404885808113 0x2241c7839107ce 0x22624f859306de 0x79a046c59307f1)) (q (w 0xcd642b81e78a32 0x1a4c044808d103a 0x127c39584dd1076 0xea2044c4e30452) (w 0x1cec02f805704fa 0x61a13ec2e105ce 0xbf40a987970a96 0xd5c16d881d0d1a))) (q (q (w 0x24c13e82b50e1a 0x1cac1c4828515fe 0x2892044c4e30112 0x222c3a0427d80ca) (w 0x219c13e873b05b7 0x26dc3c7872b13ce 0x2261e6836f0112 0x1a4c15f87410759)) (q (w 0x168c40f427d8b26 0x281457582c48713 0xfe620e86b487db 0x17ac3af847b0eb9) (w 0x15ac3a044dd8bd2 0xf141d487530e9e 0x146607a83b3078e 0x8a44db85931329)))) (q (q (q (w 0xd04400454b89c6 0x1d3428c870d87ee 0x1d4c26e834f0a96 0x1cec19783330932) (w 0xdbc2ff451981ea 0x14644da84a90522 0x3d439d83a90e82 0x12643a9454b865e)) (q (w 0x12a41e6854a8bff 0x1c3228cc0f50a32 0x21643a783c30952 0x152e28c873f0ea6) (w 0x1f432581710da9 0x273c395813506c2 0x1d7c3a3853b0a66 0x3d439d85e909ba))) (q (q (w 0x146439f8753062a 0xacc0a9878e89bb 0xf4c1d583a70e82 0x5c428b822c82a7) (w 0x33c0a985930f1e 0x76403286d5030e 0x3d41e984e30e56 0x20741f2873b0e8e)) (q (w 0x13742a58519062a 0x145c228872a82a7 0x152c0a98229136e 0x146442c831509ba) (w 0x141c19d82c282a7 0xb0e11489b7045b 0x10fc19dc12f0e8d 0x11d2228c49902a6))))) (q (q (q (q (w 0x146622884dd8832 0x23fc3a381230de1 0x10ec19785070ebe 0xc541fb8341103a) (w 0x1d4c1de81530eba 0x114404487510a32 0x1bc2091c9b70452 0x174c11e87470256)) (q (w 0x112c24486551046 0xb0c1b0875f0b36 0xfdc1a0812305f2 0x54c3ae85eb062a) (w 0x1d4428c8753077a 0x19e2091c4510112 0xe441db812b8142 0xb241bd883300ca))) (q (q (w 0x23fc3af42c386e2 0x3042c086f10b1e 0xe2c500810f0122 0x76403281870586) (w 0xfdc1f383710e8e 0x57a048c753077a 0x237c0c384d311b6 0x254060813b03b2)) (q (w 0xa1c16f838b04ce 0x2442be83e906e2 0xd7c21080f709be 0x2243a885190246) (w 0x54c3ae84e308a2 0x3dc26f82c30682 0x1cac228812309c6 0x1b5402383b68123)))) (q (q (q (w 0xdec41980650586 0x1d1c39582850592 0x48c22880910f1e 0x24618a8123055e) (w 0x24404ac5830e19 0x1d7424c87530bd6 0x279c3a740f782a6 0xf1c1e187510e9a)) (q (w 0x12643a980f7077a 0xc5415740f78e76 0x28405682fc8247 0xdbc15a82d70722) (w 0x181c3a041238246 0x1d3c1b781230752 0xf1c1e187510e9a 0x17fc1d9873b077a))) (q (q (w 0xabe34d87528247 0xfdc2c1834106ba 0x48c04881530eba 0x54c04a875c8587) (w 0x2562ff81230122 0x28141f285f50b75 0x1d7c24b84750b22 0x2542f585e50ea6)) (q (w 0xb0c07b81530eba 0x3de4098802812b 0xfdc1a084dd055d 0x48c0a9875d0b06) (w 0x2543a880730e9e 0xcbc07b40918122 0x1c6c2de40958666 0x114c3c183a881ef)))))) (q (q (q (q (q (w 0x23640af41238882 0x76417681870a8a 0x11bc1af872b0276 0xb74349881d08be) (w 0x2a4050827f05be 0xcc42c8838f071a 0xb6c43383a9075a 0xdbc04880931116)) (q (w 0x1943cc80938796 0x57e09a874682a7 0x1a3c32d8a4b0d6a 0x54c3a683c70b2e) (w 0x26d404483a3074a 0xca41fb839a855f 0x224247848d0642 0x1d543a483cd06de))) (q (q (w 0xb0e3ae80f5136a 0x279428a852d0ce9 0xb5e25384ad033e 0x12243a780790ea5) (w 0x3d4185830504f6 0x1cba13dc26f0eba 0xd0416ec72b09fe 0x1d7407a83d3091e)) (q (w 0x1fcc2cb868f0cb6 0x1cac2b783e085bf 0x149c48982df0ea6 0x9bc251823d0baa) (w 0x1e4161875285bf 0x174c2d0855f0baa 0x1fcc3ae80f5047a 0x1a3c32d86870ffe)))) (q (q (q (w 0xb0e27f872a80f3 0x9bc03c82df0e9d 0x1d2416b84a30b2e 0x157c2ea832d0eb2) (w 0x1ffc11e85d30b42 0x1e63f985970d0e 0x12243a984270b81 0x129c2878309061e)) (q (w 0x1e40ca827b0e9e 0x157c2cc875d0ff6 0x1ffc42f823d0ba6 0x165c347865b0d0e) (w 0x3ac36840798fe6 0x114c20483f50de2 0x17a424784910882 0x168c4ba40eb8786))) (q (q (w 0x2804459874684f7 0xf4c032814305ce 0x1cac26f80f50566 0x169c2cb8a9709c6) (w 0xb7e3fc803485af 0x1694299877904f5 0x3aa13dc0f509c6 0xdd42d3868f0cb6)) (q (w 0x24412e83c305ae 0xba452b87530682 0x138c1e9856700ca 0x1cac04484a90e9e) (w 0x9ec3af80f50566 0x2072075c5950f1e 0x155c3998091153e 0x74412ec2df0f26))))) (q (q (q (q (w 0x1d1c075851709c6 0x32e065869281d7 0x1d1a13dc1d10e8d 0x145c27c827b04ba) (w 0x9ee50082e684bb 0x80216bc05d1569 0x28434941df83be 0xb7e44589db0403)) (q (w 0x1e02176c8591205 0x1cfc24d42fd85de 0x3d43a9835d079e 0x22e04588c4860b) (w 0x3d41e182df0e9d 0xe34045872885bf 0xad43a7836f159e 0x21643a7408b81ea))) (q (q (w 0xad415683c305be 0x22c4ed430b81ea 0x12343a783f70796 0x208c03c408b924e) (w 0xc2c2f485970d0a 0x9743aa89b501d6 0x22ac22087450de2 0x13fc5588746861f)) (q (w 0x168c395851d06ae 0x3d4187875f0643 0x169c21185c4861f 0x3f40cb85110e52) (w 0x22a0cbc74701ea 0x149c23d875f08a6 0x1a3c335865b048a 0x1d5407585970d0a)))) (q (q (q (w 0x1d5c14d825d136a 0xc3c182830b0566 0x1d1437880f5055a 0x2ac2045c1970da2) (w 0x1724048872b09fe 0x164446888270a3e 0x1d1c04585e90ebe 0x3d4156830f060a)) (q (w 0x22c2b3816e8117 0xb5c17141978ea6 0xe9c40e83770632 0x3d42c8808b140a) (w 0x256c07a83d30122 0x3d423d89cb038a 0x1d7c190875f0b4a 0xf4c091430581ea))) (q (q (w 0xea406680ca8247 0x54c39540cb88de 0xb7c161824a819b 0xf0c3a788590126) (w 0x92e0cb808b01ea 0x1a1441180790ea9 0x65c2f4824b0b2e 0xc1412e89b501d6)) (q (w 0x1bc406380f480f3 0x249c36842c380f2 0x3d4161843505bf 0x165c347865b0116) (w 0x3ac0cb85e90496 0x1bc4182825d136a 0xdbc17642c380f2 0xb0e07a82c30e9e))))))) (q (q (q (q (q (q (w 0x2b3c28882df0e9d 0x1bc416180cb103a 0x1d1c04580f500f2 0x92c2cb868f0cb6) (w 0x26d407581970bd2 0x3d41e9830504ba 0x22c0cb83050246 0x54c4f0407981ea)) (q (w 0xbbc045872b09fe 0x1e412e83d3069e 0x11cc23d407981ea 0x9c4491408b8a72) (w 0x236276808c8197 0x1b44075caa10e8d 0xd0c24483f70812 0xf1c3a489e5089e))) (q (q (w 0x16c42f480790e9a 0x18340a341238a1e 0xb3400f80330be6 0x1c5c1b4837f05aa) (w 0x67c0918195080a 0x1ffc3a48a77094e 0x271c347865b0c5a 0x17a42cb868710be)) (q (w 0x1e43a683c709d6 0x121c05d85d28067 0x27400182ab059a 0x183c300861f0cee) (w 0xb32001c5ed0c66 0x113c1a185cf0656 0x6415582d0813b 0x18cc001861f0002)))) (q (q (q (w 0x6ac3918409013a 0x157c2b2849d0196 0x1d2448989c70066 0x217c07a83970eb2) (w 0x18b434288230d0e 0x13ac2f485970d1e 0x1d341e389b50eaa 0xff44f2400180f2)) (q (w 0x27cc14f84ad033e 0x9f41818757093a 0x28443b826f052a 0x21641c7838d1206) (w 0x43a7836f079a 0x1ffc335862d0cb6 0x165c34386850d1e 0x13ac3a483c70bd2))) (q (q (w 0x3d43aa80790e9a 0xe45585b1136a 0x272a00cc8270e8d 0x3d423d853b12b6) (w 0x164400c40338b4a 0x168c28e85c901ea 0x1d7c07a80198066 0x22f435c40338006)) (q (w 0xf1c275848d0cb2 0x7642eb8552813b 0x1d1c413872b112a 0x3d42c885a30a3a) (w 0xe9a05dc0910ebe 0x2342065c3b101aa 0x16443a38827141e 0xcc05d875f01ea))))) (q (q (q (q (w 0x189434340038006 0x51435c87551226 0x5f43a684e309f6 0xce0ec88df030a) (w 0x12a41e684b712d5 0x196445e8597136a 0x1e41148043008e 0x33c1e6874e8177)) (q (w 0x292c24884410812 0x1fe43a6834b0176 0x8a420e40bb80f2 0x22454141238e9a) (w 0x228432580b70882 0x1d742c1840f0246 0x3c09a86b50176 0xfc0b581670012))) (q (q (w 0x2ee45580fd0086 0x1fe42d2896b0005 0x17a43ae875f0116 0x22ac0b380bb0bd6) (w 0x7f411b88948177 0x197c40585fb0422 0x263424685690ac2 0x1d742c185eb081e)) (q (w 0x1d4407a844d017a 0x2ee45581610176 0x251400d85eb055d 0xdbc04984410eba) (w 0x1d343a780cf00f2 0xef41e383c30ea2 0x49c37880bb0766 0x21bc455804700a6)))) (q (q (q (w 0x24e27188dc8037 0xf1c07a86a10eb9 0x2ec46f874c8177 0x215c56440bb872e) (w 0x11cc2368859071a 0x1d7440f85a506de 0xeb413e82b50246 0x164406f80b706de)) (q (w 0x14c004800f0192 0x1ad4455886f01fa 0x24c05d4153826a 0x14c0a98751032b) (w 0x1ad4455886f0036 0x26d45404153826a 0x1d340a683c71496 0x76446f80ff02fa))) (q (q (w 0x32406f80b70112 0x17a422981950ea2 0x2400781530ebe 0x21bc07e801b00a6) (w 0x1bc409a86b51156 0x22c3af40b7824e 0xe2f4800301fb 0x8a420e88010eba)) (q (w 0x3fc09e817d029a 0x10243a6834b03b2 0xf341e9874f0952 0x24c1d980bb0ea2) (w 0x22ac09a86b5016e 0x24029801b10de 0x24e2c888d08037 0x16440498827141d)))))) (q (q (q (q (q (w 0x2ee41385c4816f 0x33207fc2bf1511 0x3363a683cb056a 0x265a09ec0650e55) (w 0x16c395414d815a 0x110424641538e82 0x196c403875f103e 0x165c342868f1046)) (q (w 0x2241b785830bd6 0x22f4337419587ee 0x123432a86591046 0x1d7c22985e9047a) (w 0x6543ae842f0712 0xfdc04483cd06de 0xf1c09e874c832b 0x4f60a9824d032a))) (q (q (w 0x17434980a113b6 0xe3a066c74d019a 0xdbc34980a1027a 0x17a43144195879a) (w 0x16441c6875f04de 0xeb4220834b027a 0x13c01d81570d6a 0x22402583cd06de)) (q (w 0x652027c0cd078e 0xf341b7804f029a 0x22aa027c1531156 0x1b443a3813507f2) (w 0x3f2066c0890676 0x114c3af40fd8bd2 0x1a3c32d848d0116 0xf1c4da80fd0b2e)))) (q (q (q (w 0x1d4c1fb88590522 0x1d742b589030722 0x2b41e6836f019a 0x22406386f10e82) (w 0xa1c04882dc8113 0x1d04044874d05b6 0x6c3494089879a 0x37c3958747015a)) (q (w 0x22402783cd0cba 0x2262c185b6809f 0x17744ad81c511e1 0x29c36c40cd8b4a) (w 0xacc13d40fd8e9a 0x165a09ec3d30286 0x5363d7895509ca 0x54e10181a5105d))) (q (q (w 0x165a0cac4c30365 0xde4470419789d6 0x6ce1bc88e4834b 0x12fa0e2c3751201) (w 0xd32125c159051e 0x99c3f5425d87b2 0x7fc096427b84d2 0x13640b4822a825b)) (q (w 0xac2828a1d0ef6 0x9f627a849f02a2 0x17420c8c1910e59 0xb141d6428f8b22) (w 0x1994184830c8557 0x18b43438809042e 0x17942c185970d1e 0x4760e1811c842f))))) (q (q (q (q (w 0x21b20aec22102b9 0xf3c0c542af87aa 0xb0e1bb86ee8317 0x25216ac3cf05fd) (w 0x1794044409588e6 0x54e0a984828113 0xe12096c5010259 0xed43c242db8a06)) (q (w 0xb7e13a862485bb 0xbb63d384e90fb5 0xac29b852f0ef5 0x9ea17fc49f04fa) (w 0x10040b840218042 0x1c0c2728700860b 0x1f6c27287d48617 0xc3e1ae89f0861b))) (q (q (w 0x1d9427482ff0edd 0x8217fc15109c6 0x60c0db83050822 0xbfc03283db030e) (w 0x86271826102a2 0x18ec40285210739 0x4c4369841506fa 0x4fc23c826f0536)) (q (w 0x1d1c010876d09d6 0x1cc1bd84850eea 0xee41b28587002a 0x21a010c13902de) (w 0x127c40781510c5e 0x4fe14081e6810f 0x1f820f3c5ab0435 0x6dc26c421b919e)))) (q (q (q (w 0x6de2c78575121a 0x116a130c351067d 0xbfe24f89fb02a2 0x12ec0138547030d) (w 0x27ec0a882ff04fa 0xc02013c087093e 0xb5404681770502 0x543d741778986)) (q (w 0x1d9c010876884fb 0x6d419482da8503 0x2594128848908fa 0x107435f42518bd6) (w 0xb563dc879d0dba 0x1c7c20e87190d85 0x21041b1894485ff 0x1f1442f81510702))) (q (q (w 0x1a442cb871f0d0e 0xe8435643018b16 0xbfe2c5830105fe 0xc9c493836315e9) (w 0x1a1c347885f0cb6 0x3f431b879f0b2e 0x2bc055809705fe 0x1cc16a858b013e)) (q (w 0x15fc0ae40fd814e 0x1e940a4817d128a 0x17ac34881d9112a 0x1cc16a859101fa) (w 0x4e404f80a70156 0x3f606d80d9026a 0x74c16ac7a51129 0xf143cf41d389c6)))))))) (q (q (q (q (q (q (w 0x2bc0e980fd0fd2 0x12f207ec0d90272 0x7ca0e9c4ef0512 0x267c4b542ff8156) (w 0x119456143018a2e 0xa43d843058b22 0x118c4d74321802a 0x1d0c0148734864f)) (q (w 0xb8418c89e08653 0xcc609c8774865b 0x1c244ce84091319 0xd9409781270dd2) (w 0x843e685e9076a 0xc32199c7e70eea 0x194c0c3816b02a2 0x1d74055809f0866))) (q (q (w 0x27c3ae433f89c6 0xcfc56588690ca6 0x1dd219fc07309c6 0x1e9219fc33f03b2) (w 0x7644ab89bb0a36 0x1554299830c869b 0x122c13783410336 0x19540ec875d06fa)) (q (w 0x1fdc323880510be 0x1c24374844d0812 0xcfc3ba8127025e 0x843e683b506ca) (w 0xccc03984e30b0e 0x102414e419b8e86 0x18e1598062853b 0xc3606480c30ca5)))) (q (q (q (w 0xcce1b8841907e5 0x1dd219fc3310f99 0xcfc242816f007a 0x26e401382ec86d3) (w 0x1c9a013c36909c6 0xad4032815109fe 0x1f041e9809f0ca6 0x2ac1b487b50336)) (q (w 0x61c2a489fc85db 0xde627f8ad50a16 0x13fc1bc82b315a9 0x324186814f12ee) (w 0x66c3e083d31142 0xde603283690f6a 0xd041378a0b0b8d 0xb9c1e1840903b2))) (q (q (w 0x13fc3e6818705d2 0x1ba404b8065102a 0xad41d48441014e 0xc341e9809f0ca6) (w 0x1ed40cd87c10156 0xbb61bc82ed06d2 0x1ed40cd897f0f81 0x9543ba437986d2)) (q (w 0x9641c3438586f2 0xe142198775129a 0x3e21c2c1f3148e 0x207c102810907de) (w 0x20841c280c30bee 0xda43da819b0f82 0x10ca084caef03e6 0x27ba1c2c0df0f22))))) (q (q (q (q (w 0x1dd42f48a2f118e 0xe1406383310f9a 0x9c2c3819b0f82 0x1ed417687a7078a) (w 0x4243f381f306d2 0xcc62f486b88213 0xda43da85870b2d 0x49c5178926870b)) (q (w 0xe261b487b513de 0x9641c4838706f1 0x291c3ba894d04aa 0x14ec1bc438783e6) (w 0x17a44a682550fce 0x22f41c243799416 0x3741bc83870cb2 0x291c08483d10f9a))) (q (q (w 0x9c0cd87c103e6 0x1ed417687a7078a 0x1024400410986d2 0x4d409786c70dd2) (w 0x1dd43d383c50b0e 0xda43da82ed004e 0x11b421c889486f3 0x4bc3f380930f4a)) (q (w 0xde450585e9024e 0xddc18685f70292 0x1f04084814f0ca6 0xcfc1b487b50336) (w 0x1dd414e82de8213 0xe1c0a281510faa 0x9c343868f0cb6 0x1f3417687a7078a)))) (q (q (q (w 0x32402980df07a2 0x1ed40cd87c10212 0xf14013838506d2 0xda43da82ed0f4e) (w 0x110416f8a4c853b 0x5240a880930faa 0xc360cd87c1028a 0x102418681070d89)) (q (w 0x1f9c0ec86c70dd2 0x282c2f48135025e 0x37c1e887cd053a 0xf1408480c900a6) (w 0x1ed40cd87c1004e 0x42617687a706d2 0x33c2f0844110d5 0xc340c3817d09f6))) (q (q (w 0x4d40ec87e70d8e 0x10241bc8a0b0bd2 0x1ba404b819b0f82 0x27c3298433014e) (w 0x9c08480db0156 0x1ed417687a7078a 0x9e0b7833f06d2 0xf4406183770d15)) (q (w 0x2a6c5478a4a8213 0x13d427f87bd0f3a 0x144c0ce8088853b 0x1232044c8090ffe) (w 0xef4347865b07f6 0x13c3a8419d8896 0xbb61e183bd0e9e 0x168a05dc5a50175)))))) (q (q (q (q (q (w 0x209c05b8871063e 0x2ee2c880bb0b22 0xc3613f888d02dd 0x1f82146c28d0729) (w 0x114c367433f866e 0x1ca4141869286d3 0x8341bb82d7056a 0x452141c3ab0752)) (q (w 0x4b42dc40818102 0x17942cd85830cca 0x161c1e28a9a822b 0xde61a1848e825b) (w 0x16d2141c4ff0505 0xc2620584890612 0x43e087825d0401 0x1bc435a84531495))) (q (q (w 0x17a41768127026a 0x23ac40b81fc8403 0x7f635586a70bf6 0x49c3788807047a) (w 0x1b5408781610172 0xbb43a381d9119a 0x1d4422580790eba 0x2e63958753009e)) (q (w 0x5c414382850e79 0x6c36a81870eb6 0xb2441984ff03b2 0x2e4087c06506f6) (w 0x2e602787470e56 0x1bc412ec23d06d1 0x17a41768747024e 0x2e43a784070b36)))) (q (q (q (w 0x2e603c875d0ea6 0x8021c2c77f0e8d 0x165c34782018cb6 0x1d343a985e905da) (w 0x1d1c02784a90172 0x27e42cd8368870f 0xe143a985e905da 0x56c3ae43698e8e)) (q (w 0x138c27584e906d2 0x1d343958747070e 0x1d720adc04f0172 0x101c20486d101d6) (w 0x1d4c0ad83f70e9e 0x145c00040eb809e 0x1d3c07584070eba 0x6027875302b6))) (q (q (w 0x17a43f882010d51 0x1d743a687470896 0x2e4000875101ea 0x1b42000c3850ea6) (w 0x1d4c20780b98676 0x3ae1cb80f50eba 0x15843ab89a11019 0x2f4226898d0d46)) (q (w 0x1cac17681d913f2 0x17ac2c180010ebe 0x1d4c1cb80f50eba 0x43a0adc74701d6) (w 0x20343a7850f12ae 0x7644c6856106ca 0x43af872b05da 0x3d43ae85eb0b06))))) (q (q (q (w 0x56c3a680eb072e 0x1d4c126844d017a 0xbb454840eb8e8e 0x1e43ae84070bd6) (w 0x1d44027874f0ea6 0x8d40b840f581d6 0x764097803304b6 0x1d7c3ab84e511ce)) (q (w 0x165c3a784070002 0x3ac3a8804f0952 0x17ac17687470036 0xce395875d0ea6) (w 0xcc09e891b030d 0x165c27187470036 0x1943ae85eb01ea 0x1cac3a982ed00f2))) (w 0x13c25480010ebe 0x19c0eb0ea2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033860223),(1,9335079440221654229089),(2,262470492037476332793191841836),(3,59489890207579535826675440385354440720),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,16979255381),(12,1148557007966101684),(13,106114953060487),(16,15100207189),(19,16912916604),(20,16980287575),(21,70126147164364328548991125),(25,123158792667230),(26,1139536613296578748),(30,1008923427472842921),(34,16979599447),(38,125357211328585),(39,14430150836),(40,8560262138234951311495),(49,8560329699926614810769),(56,126459139588201),(57,6980034645),(58,67),(63,113260906135695),(64,708130115216650241189655748617),(67,8560329707622189408425),(68,1032480380770988406907712847917),(69,140204712845519),(70,127008962699471),(71,1139534415481471191),(72,14832771252),(73,1148539965200146604),(74,1148536666665394383),(78,38689352906871869996179529),(81,7969952819276588228755),(82,990910679572979859),(88,8117540287063193264261),(91,1148557008100319425),(92,1474588),(93,1148557007630377140),(95,609138438975003871660595593416),(101,1108007568553951430),(102,1148557009710989532),(103,999917878961823879),(114,386578382959305066761281567924922548912145),(116,64381867651527906635710611),(117,15033860183),(118,9224371956933029240979),(120,75566055071195379099197599),(121,125357748912233),(123,316950432826257454417406558228),(125,1139531664151920805),(126,42373199325466605139054858120855257173),(127,8523368657784918950023),(131,792729753027379335),(132,140202833797267),(136,123158724812887),(138,114852638899385029007622172),(139,1139490979067232343),(141,126035128804232467466305562),(142,122608365469839),(145,69520614136187320279474193),(149,117111344242822),(150,1693423835548393545),(153,58035486812987758201766036),(158,70126220901794977823129734),(159,127008962617545),(160,14020660466904212447324),(161,127008023060627),(163,160531650748420),(166,113647439713906250637574228),(169,127557309030589),(171,999917878961578119),(174,869294245831614633),(175,1474705),(177,316951037953331121976131756079),(183,168),(185,1139516820744904863),(186,13422362652),(187,1040457423105220809),(192,1139536613296570549),(196,15827882929327721586717),(197,1013430876867518665),(199,105565935476894),(200,140203236507840),(202,59485508650031222213458178638443257922),(203,13872528067960339365961),(204,12483674284),(205,138546787311701),(206,113945981437187548024365143),(210,9076816019291618295955),(211,1108012517094449353),(212,76169411045732989051043988),(213,102762421323925919114084425),(215,130302598054029),(217,9076816018189959184531),(219,77078282337941882249027756),(221,9408965512751396298927),(226,9335160511064878801074),(232,139103590424753),(233,8523427210626784854149),(235,12953534641),(238,8376952117345392167870998744997950),(239,15237560078127516311578),(243,140203236532443),(250,106390194929467784553898013),(253,1139531664957284500),(254,115758115612351200999292950),(261,1148553159809392795),(262,9076798003793396162710),(267,38388006927205648610959430),(269,9298230997419579539653),(275,126457260540009),(276,126457260441705),(277,103915996954781),(278,9408879935014238273736),(280,139102986346670),(285,1062963875161890992),(288,106115691282591),(290,13208364209916567396422),(291,9408974489714014150812),(292,103366958029718377263194185),(293,8707894651364148945029),(296,285878490688016074790236585803547614053239820609077292),(302,38690312250155342844592159),(303,9076843046387410395302),(304,8781663611061588770958),(305,32039670540121858879045636),(306,564565947730717414970379796612),(307,108311694327940),(308,109411205955716),(309,116008275722372),(310,124804368744580),(313,107599010100150317097787465),(315,8449514115399096279176),(316,8560262141533687955592),(317,69823435981488475943780484),(318,1139536064278200407),(320,123709421158592),(321,609133602681357531444975837334),(325,8449622214436684669076),(326,8117540287063461625989),(327,1148541614467752086),(329,139102986395829),(330,1026932878649892996),(331,1026937276696404133),(332,9408839381174900383916),(334,38718106231353279440561832339358531601),(335,7261914758208941001894139792007236),(337,1008899235062554720),(338,17614360247762339142214889415664353284),(339,954875284611965093),(340,905319743711641736),(341,4990042280206309504228332823298182),(343,1013427028241260745),(350,609136323133350497794323972231),(352,115465033922674080715825183),(353,1108004270018969747),(354,1035941177416278150),(355,1035945575865442438),(357,1148540514217754783),(359,1148555358362910895),(361,8560262142083443753095),(362,1148524020469432489),(363,116011966808201),(364,66498779337646440900370566),(365,4095636594410358423596),(366,38690238350587407719112724),(367,1032473428561973812063675949092),(370,507587455961990950705516560388),(374,12080390233),(376,1022438075987951764),(377,1008928926440464542),(378,1013431426019229853),(379,113809252466820),(381,8560302678878136615108),(382,1144037465621373086),(383,103366241058949),(384,1139536612960993444),(386,9408852906269715611783),(387,9408839382824771821737),(388,63145469524914422841368397206182887501),(389,1035953269224841246),(390,123709353992393),(391,9408884439714115428528),(392,126035128835749417312296977),(393,1139538264174731440),(395,1286174),(397,626467785877943291241995747504),(400,139103656788055),(401,1148538315932745878),(403,1013430876934693071),(404,92367298945108),(406,574473095154568256077478568134),(408,13872523557763373768777),(409,123709756711093),(410,8523427206229543993549),(412,32071438927110166088548059519975653464),(414,77076990962261284754079877),(415,76170886951906917381406919),(418,905320293467455624),(419,9371972920119111884869),(420,1062963875161702575),(422,1148544913941995689),(426,1031448024156020871),(438,9076811516241478590662),(444,106390194929471083827028041),(447,12544200349672429617172),(449,139100368961693),(457,1908937),(460,1139536614974202025),(463,373896581770525563947611512914),(464,316947712743185841699125010449),(468,999917878962077846),(471,1013428127551529110),(480,102762421346446116274118676),(501,5152341173534668555024111376777366),(502,5172623584951930333818784113606856),(504,986407079945396372),(510,106390195064580722116984861),(511,139103590326441),(518,70126220901799928511668391),(521,9335092958717990576297),(523,9224241336049080877210),(526,4612154446119847567377),(533,138551351058559),(534,140200551743647),(543,1135030266232471708),(546,122408425186410819356295234),(547,21270224085809726762340898206812454932),(555,4259616578595242576901113608716007245974175775),(563,123709488152735),(568,71939609662750368669941926),(574,314470321470415540720478142508),(575,9408884439714182652111),(576,1071984270166769830),(586,9076811512392852226198),(592,15436906723),(596,14228553845),(597,107598714970261185723138084),(600,1130525566757953671),(602,1148557007630278815),(603,1130522268155822230),(611,8412530547011919970436),(612,99517480599709),(616,109964115378206),(618,126456790040606),(621,8412688192242479177875),(627,76473265944738765915865238),(642,74659729681894429093699748),(644,12953485328),(645,8560262142083443769477),(646,869294245563146388),(657,1148557008569901247),(658,1135037413527748780),(660,115457138711704185628008527),(664,14020102025498287898684),(671,14020592919508079575100),(672,1144040764491153513),(673,70126147101307335890870441),(674,1144045712428351662),(680,9408902454662783434928),(684,999917878962077875),(685,38689463596342411526742036),(686,117660629925973),(689,21270183520990519459000050312444084246),(718,139103254085719),(719,114852675792886372512522269),(724,631418941461494533986939224198),(751,140203706269886),(759,7221164273383666708286885067382852),(760,106115489980583),(764,1032480683002357733374919475260),(766,316941969976585270539126980678),(769,3547421),(772,3547423),(773,10810269458237556883522),(776,9371954918371362455710),(777,120960709206197),(778,54708616267050324264034333),(779,1148553159809269919),(780,125907840344228),(781,14942340130748496445506),(782,1148557006153883817),(784,99515802632276),(785,9371513496330056687701),(789,3481929),(790,3514697),(792,972895180477939845),(794,1026900988382969956),(795,900800198816596040),(796,954843394345042004),(798,8458230324885248585012813404741700),(800,3514709),(802,126455716831366),(804,38689205310397983312461855),(806,3481957),(807,9076784491345179041942),(808,105562915258500),(813,3514721),(817,1032474637598514425730978979908),(821,3383655),(824,6896645719727638112269359454502980),(825,995412629462950021),(829,954875284611965077),(830,38690238382111505666170940),(831,8265145769249046364316),(832,1143994578694602878),(833,1035908187637710950),(836,4686036001856426803260),(838,125908377215123),(840,1008886589873487968),(843,1139538264443338916),(844,657604719426961424),(849,38689906336215678711308310),(856,1022440824767094985),(857,17046683732),(860,1693423835615502409),(861,126035128849273411341033549),(870,1612345298226036774),(871,316951037953272569682679496766),(874,110513871986854),(875,8412584595705879208104),(881,102763306808175503287689289),(882,38388006954232195318480981),(883,8080646798916378140820),(886,127005338443912),(890,139650862686305),(891,711649014467035166),(899,140204511649982),(903,314474553190431071833999204412),(904,9408969986663605567636),(905,9408974512256620175567),(906,1008926177124515936),(909,1535797850066976856),(910,38690238382114254847967320),(911,54708616267050324733894729),(912,6678284360168126455881),(914,4612154446121257369688),(915,574473094970082794893888102536),(916,981902929958609095),(920,8449581680390435315848),(928,118209580818564),(933,4624919275726687709106046033952856),(945,1139510223205376148),(953,1139532215585603741),(958,118760477474949),(963,68916741616796748334940308),(964,1144039664711114852),(965,139102986346669),(966,1013431976714739913),(970,1031423831812767891),(978,140200686117036),(985,1062977069167222960),(991,9298230997419579277484),(997,106115557138606),(1001,4686036001856158359583),(1009,126459139653737),(1012,116561655111769),(1014,123159665180761),(1015,123159665344601),(1017,14093889002893778599967),(1022,99139259899807235830259720),(1023,3416421),(1024,38689906340720927941787728),(1026,3383639),(1027,1720444885033295903),(1028,3416445),(1031,1044961022799421613),(1032,2231322579063310946033274303594518),(1033,140203706269907),(1039,9408839395470833500310),(1040,1148536666665402527),(1041,3383679),(1042,262470492037476332790507159556),(1043,1148557009710751933),(1045,7969952822025367224453),(1046,959382182841196677),(1048,1067469668241670228),(1050,1724949033812557912),(1051,140204712886460),(1052,990910679573217461),(1055,1144032512986611838),(1056,869287647956467848),(1057,12952797214),(1059,1148557007965921461),(1060,316941969976585270539126980630),(1061,316951037953331118127237005400),(1062,871567821409488023042646540361),(1063,139100905971886),(1064,119303454769224),(1071,3416405),(1073,119309897203784),(1080,140204713017532),(1082,12952256540),(1083,9999908892),(1085,7822288786995836600404),(1086,7969952819276588228756),(1087,1139548159443697773),(1088,106115624304815),(1089,109961162686536),(1090,139103590645948),(1093,120960574890117),(1096,1144031963700273247),(1097,117110606307475),(1098,106115624304809),(1099,968384434159108228),(1101,1139548159443738805),(1102,8560194579841353621673),(1103,1139548157161939118),(1104,968384432145875092),(1106,139102986543292),(1108,1843380),(1110,15101231188),(1111,14227865684),(1112,14362083414),(1113,1044941227764777096),(1115,1286240),(1118,3449209),(1120,564566552341255224669725327508),(1123,316947712743185842798636736541),(1124,9335065933273479381197),(1125,8560329678483520290951),(1126,1040442026653720711),(1130,7748727258272121426105486132363286),(1135,905329639316308104),(1137,114856107175521057925709940),(1140,8560262144832491298952),(1146,959366238379032733),(1147,38388006945224996063739989),(1154,1026930679088848965),(1156,130857454665901),(1158,140204578291884),(1159,999917878962077855),(1160,1148557006153965749),(1162,1026930671908069381),(1163,107598678058758090038738980),(1164,887312492832915590),(1166,1071986469257322701),(1167,117658348609669),(1171,12987084341976450637853),(1172,316951037030912844700194586694),(1175,1013431976714756297),(1176,9408947493956987871391),(1177,1139529467276443805),(1179,6896583826352857130471322857152594),(1182,954849988260298775),(1183,972895731307806868),(1184,1031445275242733749),(1185,130857454641328),(1187,12952797212),(1188,106390195055573523063562325),(1194,15302557813),(1196,8560302678878136598664),(1198,572025877991956511),(1199,21104030009139818081447655068085469228),(1201,119859720708242),(1202,4686036001856561020990),(1204,881501563836135678651706933252),(1205,139105000005820),(1206,77078356160941473930887326),(1207,972894631594852533),(1208,9408911461310067622054),(1209,124807187701924),(1210,140204511650014),(1211,124806717800596),(1212,118211795779765),(1213,8302021240249378193558),(1216,1031423832416747653),(1218,13208332683068834390054),(1221,6494037633200664150150),(1223,140202632265903),(1224,77078356052838589461323934),(1225,15033171996),(1233,135802303979668),(1234,1144039663100477545),(1235,1026930676807311390),(1236,1026937276695650388),(1237,316941969976585270539127005206),(1238,16913301621),(1240,1148541614803321039),(1243,125357748813929),(1247,2596405950115430896283651173130248),(1249,959366236768223379),(1250,316951038063953034124936806462),(1253,1148557008100319422),(1256,9408812373322977894601),(1258,119860593524928),(1260,1843228),(1262,7969961827575153287318),(1267,1040453574143418569),(1270,9076798001593164652694),(1272,1148545463832150192),(1273,107598678076773038438522948),(1274,1148557009039663285),(1279,1148544913740849353),(1280,108312969494662),(1282,1148538315999994054),(1283,9408884439714182586569),(1286,623989487689483388551901184148),(1288,140204712566957),(1294,1031427680908943508),(1295,140202162692255),(1297,70126220906306276918108296),(1299,68916741670855888258367620),(1307,314474553190431071833998983199),(1313,7822068058931142991945),(1315,138000857333908),(1316,140202833731774),(1317,106390194929471083826978833),(1322,968391031363379333),(1323,574473094970082794893887996036),(1328,14093889002893778731102),(1329,106390195064580722184093727),(1330,1148555360443285679),(1331,140204712829133),(1335,126457260343401),(1337,1067478469435760772),(1342,9408947490108965724358),(1347,1076488417469587590),(1349,9076770979996205965462),(1353,117110606307506),(1355,139105000005852),(1356,9335178504569244393604),(1361,1040457422434017446),(1367,1022577162761974260759985315922),(1371,5152341173534742346508954449985686),(1372,972894631594926228),(1375,9408879927867479834831),(1377,9076798002144061571207),(1378,999917878962151559),(1382,140204712763580),(1384,118209647952019),(1385,1139534415213011125),(1387,9408852908468806017232),(1389,1071986467646464175),(1390,1013428677844263047),(1394,140201759989950),(1396,8781695141207319584934),(1399,116010624778388),(1400,140204712960188),(1405,4990042282019735149658621567631494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720288 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26dc114834d0e8d 0xcc000875f0e56 0x1d34525850880f3 0x165c347865b0066) (w 0x12a43a982ed00f2 0x1d1c0758751009e 0x1d1c05d875c8067 0x1d7c3a980330bd6)) (q (w 0xce07587510002 0x164439583d30505 0x43af80eb0ea2 0x27c203cc0330882) (w 0x200205dc1d909ea 0x8a43ae85230006 0xd2c05d81230b52 0x1104176815f0d6a))) (q (q (w 0x2e420484a90066 0x3ac3a8804f0e9e 0x1d1c395801b0ea6 0x1e43a680010ebe) (w 0x26dc1a682288007 0x643ae85eb1002 0x1e400183410122 0x43af872b05da)) (q (w 0x1d3c05c84090952 0x1d4c0758751009e 0x52c4c540038e8e 0x634001874100b6) (w 0x1d1c00d81d90126 0x1d44000875f0e56 0x22a4019844101d6 0x1ee40c486dc8003)))) (q (q (q (w 0x8940e886d68007 0x6f4286401983b2 0x1e7404b806511be 0x17a41e1809d088e) (w 0x1eac3dd84090b1a 0x224439b803d07fe 0x8dc48881270f86 0x1ee4097825b0dba)) (q (w 0x6e11281390032 0xce3e188911389 0x7cc06c834501f9 0x17ac01987a50292) (w 0x103c11b81d90786 0x1b7400d80271162 0x4e401e87ab025e 0x14fa019c895024e))) (q (q (w 0xa74001854f0d3a 0x1f0c183853b0882 0x17ac3d587ef146e 0x1bf401e86bf081e) (w 0x4e409a88b104aa 0x1b7410881d9024e 0xcc3e585830446 0x2001c01b004e)) (q (w 0x211c000401b8f96 0x4e43dc85e90f86 0x1f0c4fa80008067 0x13e09c87b90bd2) (w 0x16fc3d288950e6d 0x1f0c019804f0a3e 0xce09c87b90bd2 0xcc3e085eb1161))))) (q (q (q (q (w 0x89400040338ed2 0x1142f587b4809f 0x246014802680f3 0x27624f84ed101d) (w 0x9f205cc4090f69 0xcd44ea40bb8052 0x3d61df859681d7 0x3fa07ec4250519)) (q (w 0x1c44000410f8192 0x1f040cd87b48247 0x56e20383808297 0xb720afc1bd02e1) (w 0x225a0b8c5e70896 0x3b62d5846d01da 0x6262c8846d0419 0x24fa0c6c2b105c1))) (q (q (w 0x243410741d19232 0x2282100c1990f4a 0x231a106c09f0186 0x19413b420f8786) (w 0x8d618f85248453 0x93627982b30a15 0x52a13ec89f0001 0x83a048c7c10122)) (q (w 0xc24128414b8b0e 0x67440488230cb6 0x84c34386850d1e 0xef43448597042a) (w 0x103c2cd85830bd2 0x5560aa82fe833b 0x946203840f0db5 0xbda141c4ff1139)))) (q (q (q (w 0xc843de40238046 0xa762ce87b8851b 0x4a16ec40b12bd 0x28dc01341b38366) (w 0x56a112c211044a 0x66c2c58365076a 0x6b4292415b802a 0xbb61ad89d4835b)) (q (w 0x27720e8c1d10001 0xdc437342ff818e 0x7b60f680008613 0x9aa190c2110bf1) (w 0x15fc263426b801a 0x543b44335944e 0x44135433b8ece 0x6ce0f281b284d7))) (q (q (w 0xbbc24d81310879 0x101c1be41e585f2 0x3c21a0c365076a 0x2078c37508de) (w 0x2a443e42238446 0xbfe15682fe8153 0xca21a2c4f315d1 0x13cc187432980e6)) (q (w 0x2ce0598000861f 0x176a1a6c35b1191 0x25a21b4c53b15b6 0x11dc30b437d8c16) (w 0x29e0538000870b 0xe1e17c846d07d9 0x3f20f1c1e30001 0xca2056c3d7015a)))))) (q (q (q (q (q (w 0x3d425489550826 0x3d601480450b62 0x3f61cb81390539 0x1bec35e844d1495) (w 0xa40228127026a 0x3d407e868f0cb6 0x235207ac3bf00e6 0x201411b8241127a)) (q (w 0x4e43f740fd9046 0x1b540b487628483 0xa3446680010c42 0x9040ec8045029a) (w 0x1e6a146c397002a 0x1ebc4aa828d032e 0x904022800107fe 0x1bea146c397002a))) (q (q (w 0x18740b987b70582 0x150a160c015008a 0x524000432989e2 0x7ae0f580008293) (w 0x20f7c1ef0001 0x88400042198432 0x2be05780008443 0x20f8c1f10001)) (q (w 0x27c00041f383e6 0x2ae0558000813f 0x205ac0b50001 0x784000414f829e) (w 0x87610e800083c3 0x210fc21f0001 0x564000415182a2 0x7a60f4800082b3)))) (q (q (q (w 0x2117c22f0001 0x8ac00043899072 0xe464b780008457 0x21cdc9790001) (w 0x6a4000439d8ce2 0xe8e42780008353 0x21d2c9810001 0x25dc00043ab92e6)) (q (w 0xede31e80008763 0x21edc7950001 0x12d400043e19422 0xf9e26d800087cb) (w 0x21f4c8f50001 0x287400043ed9282 0xfe648c800087e7 0x21fdc89b0001))) (q (q (w 0x2b4c000440195a2 0x102e3108000880b 0x2208c7870001 0x295400044139386) (w 0x10ce41680008847 0x221ac6130001 0x1e2c00044399346 0xb6616c8000888f)) (q (w 0x201ec03d0001 0x1c84000444f8e3e 0xc1e183800088a3 0x222dc9910001) (w 0x9dc00042998532 0x4ce099800084ef 0x20fdc1fb0001 0x1324000445f8c3a))))) (q (q (q (q (w 0x11d6282800088df 0x21c1c3830001 0x60400043ff87fe 0xe661cc80008303) (w 0x20b9c1730001 0x57400044799526 0x3ee07d800082bb 0x2149c2930001)) (q (w 0x29400042318462 0x11ee4498000814b 0x2043c0870001 0x203c000424b8496) (w 0xcce19980008907 0x2013c0270001 0x2bbc0004487948e 0x123e30a80008913))) (q (q (w 0x2001c0030001 0x55400040918122 0x6600c800082ab 0x2106c20d0001) (w 0x8a400042838506 0x89611280008453 0x204ec09d0001 0xb040004335866a)) (q (w 0x619480008583 0x74a194c3d1070d 0x105407b41d3893e 0xe001873681ef) (w 0x12462f2883514c1 0x7c224bc3cf1445 0x12f210ec1e1043a 0x9640e444998762)))) (q (q (q (w 0x64e0c98233048e 0x27420e4c477121d 0xaba123c36f0796 0x25ec00842af86de) (w 0x32415a83cf075e 0x222c050838d04ce 0xe3c157836f079e 0x115a050c36f079e)) (q (w 0x30c1d742af8b36 0x28421284190026 0xb8c0ab8022875f 0x20ac17b40238716) (w 0x2b14156836f0046 0xebc05083cf08c6 0xe4c170402386ba 0x44006826904ce))) (q (q (w 0x10941d7835d0046 0x8e1e780a10832 0x28620d84290e51 0xb020abc87b04b5) (w 0x292c32a88051046 0x55a133c44d008a 0xa0c12d868501fa 0x1134133879b051a)) (q (w 0x49c09a86fb0d7a 0x4e43d68045009e 0x3f63d581d90482 0x25ac4188955032d) (w 0x65a0abc5b10b86 0xe6439a42678b0a 0x55c2ba82670f5e 0x19409e818682af))))))) (q (q (q (q (q (q (w 0x138c00c80fd119a 0x5342cb87b102de 0x55c3cd803512aa 0xfdc07d413d809e) (w 0x61c229848d0be2 0x22bc36a86fb0f6e 0x5cc22f84ff00ca 0x196c027816f0032)) (q (w 0x1ba07dc13d0d1e 0x4d411081af0496 0x7cc01783b1025e 0x4f60ac805d0512) (w 0x16442d5846d0bb1 0x15e433d81f0829b 0x25ac01a83010632 0x66a01ac04f110a))) (q (q (w 0x10644ea4157802a 0x15640f7419b884a 0x7c62b981ee835f 0x92e394827913a9) (w 0x3a213cc373144d 0x78c0f640e983c6 0xa3600187688507 0x1a3416b83d90e61)) (q (w 0xc541a7826a8583 0x1a341b882c107da 0xa1614283d90722 0x632160c42b0eed) (w 0xb4a0c6c011069e 0x1f3a0c6c18d06ae 0x1f9a169c7cd0bca 0xb4e16985e90bd6)))) (q (q (q (w 0x9ae1b9837104d5 0x229216bc44b0339 0x13c0f642e18852 0x7ca17bc1e305c7) (w 0x53c08b4301829e 0x102c0f681f303c6 0x17bc1ce4015802a 0x1ffc42f8275076e)) (q (w 0x149c28e8552822f 0xdc61df826686af 0x1ba21b9c2110755 0x64205cc2510172) (w 0xbe421b438b88ca 0x1dc08942f985de 0xf40b7407788ba 0x1e7a1ccc1390227))) (q (q (w 0x176c169848f0552 0x9c39c817d0382 0x13c00d825904aa 0xb40f9848703e2) (w 0x1f1405589470f5a 0x11740b28824805b 0x1fcc36680e301ce 0x19ac41187c70206)) (q (w 0x1a7c34a82b30c06 0xa6c24785b90f3e 0xc0c17e81af0bca 0x9c03784150b36) (w 0x844027822100ce 0x5c03a81f3005e 0x4bc09386ff0f92 0x172c2c68947026a))))) (q (q (q (q (w 0x53c39c40178156 0xb43d687c5002e 0xb60a7816e802f 0x121c00d8255059d) (w 0x5c3e7802d03e6 0x61c0b740178156 0x1f3c34484e300cf 0x9c20a83c514ca)) (q (w 0x13c00d825904aa 0x15cc2bc81f30422 0x4f41d281590f3e 0x1eb40558947002e) (w 0x5c151816e802f 0x7042ed400b8016 0x16c0e5817d090e 0x6c3d28739029e))) (q (q (w 0x5e2c880ab0442 0x2ac00b83010e71 0x38e180816e802f 0x264a09ec0ab009e) (w 0x7cc0ac87c5091e 0x72c0c341658156 0x5bc271815900b6 0x105424786890f8a)) (q (w 0x844111801b0dbe 0x4f401382d302ca 0xecc42880170f9e 0xe6400187ad0016) (w 0x21c31a400b8272 0x13a4275868302de 0x88c0f9401789c6 0x1a40ef8004810f)))) (q (q (q (w 0x180c03b810300d6 0x16e434f86950c12 0x1f3c169859b047a 0x6c41ef83ef0126) (w 0x88410c801b01f2 0x1607087c90422 0x7b2034c14902dd 0x251c3608415000a)) (q (w 0x22dc0938843026a 0x10043d680750b0e 0x27c0f182e3004e 0xc1cc81390d22) (w 0x113c3e240058016 0x15ec0d3808d0f3e 0x164c07f82bf07d6 0x992005c5e50b96))) (q (q (w 0x1e7c02a816f04ee 0x1fcc35388bd025a 0x210c00483a90882 0x105400587c70bca) (w 0x3243d68127128e 0x85441182ae80ab 0x85c342823d0426 0xf1409684e90d12)) (q (w 0x15414d82b50f3e 0x10542f2800b0f8e 0x210c09380c900ea 0x12c2005c7ad128e) (w 0x156442896b0c22 0x4b42e681f90101 0x133c035c2d1059a 0x189c33686870996)))))) (q (q (q (q (q (w 0x45c24e82750c0a 0xa6c15d80550f8a 0x13a41e285cb0b0e 0xbf433f83fa80ab) (w 0x1f1a03bc3a9096e 0x8dc03b82bf00aa 0x172c3d6801904b6 0x1da02ac79f009e)) (q (w 0x2c0138055056a 0x49c45b80c90b96 0x2e09a86c11086 0x15600d825514c9) (w 0x105c3d2815d02dd 0x12dc1d6857f00aa 0x1f3c0c489630b22 0x15600780c90016))) (q (q (w 0x7ac0d188810401 0x7840eb40818af2 0x20612d8081082e 0x88400d853b0325) (w 0x5f2046c8b7009e 0x1e9412b816f0292 0x11c020808d0102 0x6244b180550076)) (q (w 0x324007800b0f9e 0x2e1cc8003000a 0x1a1c366806b0489 0x1ffc304866b0c5a) (w 0x1f3c33486610cce 0x1f143d28275122e 0x161c0b783f30292 0x32a007c145046e)))) (q (q (q (w 0x7ec2bf82f90c22 0x1a1c09682d305c6 0x1e9413a89170ffe 0x161c1f981490f8a) (w 0x10e409388b70f5a 0x5bc12a81f3028a 0x210c3d6800f0536 0x9540f981350d82)) (q (w 0x1f42bd82bc801f 0x12408e81c30196 0x5ba01dc2bf0192 0x1f1c01d804182d6) (w 0x10e409a8127001e 0x43e2400f84aa 0x13a427587c702de 0xe6412a800f0003))) (q (q (w 0xc1e983b3000a 0x2c06e80db10a2 0xee44a816e801f 0xb9202ac4870bb5) (w 0x1c54371809b0132 0x11cc301864101ca 0x19a4333829f08da 0x245c313866d131e)) (q (w 0x1f1413a849d05be 0x5bc0838151028a 0x6c420a86890f9e 0x13c00d8259004e) (w 0x1f1c274803b0422 0x161c3e4803100ea 0x4d436089471086 0x71c4b887ce8077))))) (q (q (q (q (w 0x5b420a80490d12 0x844027801b004e 0x15f40f6406b928e 0x13840e3807c8103) (w 0x2040208049057a 0x12609a812700d6 0x40b786ed0035 0xec2c982bf0092)) (q (w 0x214406d80dd001e 0x32400583b307a6 0xc00283990f5a 0x160ec816e8003) (w 0x2005c15102dd 0x201c3db40018272 0x29c043400f8df6 0x27c0f181ee8077))) (q (q (w 0x1ae11081548093 0x17ac09a8a431001 0x1024531407d8b06 0x1e243eb86e10e02) (w 0x1be2043c3c3090a 0x27c17b408d94c6 0x38622087248133 0x9dc0a7889714ad)) (q (w 0xf4c03284ff1166 0x1bb43f140e5841a 0x24c128801b01c2 0x5240a8812f05aa) (w 0x3943f4845f004e 0x33a07fc485007a 0x9540af81f301b6 0x196c2468441060e)))) (q (q (q (w 0x13d412885970d1e 0x22cc01d817d09c6 0x160c2f581d901fe 0x3943f4845f004e) (w 0x12140b7803d0006 0x101c1d040cf8002 0x18dc31c8699002e 0x3fe3f485830bd6)) (q (w 0xb1412185ad0e0d 0xb0c0c48a8b01f2 0xddc200812f01ba 0x14c03080ff0186) (w 0x9c0938591019e 0x121401e80e508be 0x33e001816f0002 0x22cc12884e301c1))) (q (q (w 0x53c02d812f0126 0x3943f480cf00d6 0xf4001845f004e 0x1ae000848502de) (w 0x1f5c3db81ab0f51 0x1a2438d80cf8cfa 0x84427184fb04a2 0x53c18088b30076)) (q (w 0x121401e87e90156 0x1a24067403b8bd6 0x167c10a847c819f 0x1f441b38271099a) (w 0xdfc2ad86e10fae 0x202442f844f0702 0x165c342866b0d0e 0x17ac03a807d0b06)))))))) (q (q (q (q (q (q (q (w 0x245413140e184a2 0x166c35d85290062 0x1e8c31b838106fe 0x38444187a90f42) (w 0x8440f98097013e 0x20244118141019e 0x165c343868510be 0x5f427a84fb02c2)) (q (w 0x16c43f481d91166 0x39401d85830bd6 0xf4128806b0006 0xc6000848502de) (w 0x21a01dc08d0f51 0xec00785eb089e 0x1a3c411865b024e 0x17ac3f485970d0a))) (q (q (w 0xc40a882510b06 0xc242803d01ca 0x3e000816f00d6 0x166c093825d134d) (w 0x138c0c38151134a 0x7640358251001e 0xf400180e50fd2 0x42f5848502de)) (q (w 0xb7c35e400f825e 0x65c40086870696 0x232c3f1403189d6 0xee229820f09c6) (w 0x1b843eb86350e02 0x18da043c9550f5e 0x1ea40ba86f90076 0x1fa404380310f36)))) (q (q (q (w 0x10e44f6403b92aa 0xa6c03b80db05c6 0x195c24582cd0882 0x1b2408b834b0c4e) (w 0x1ea44d2883f068e 0xec2f487890f6e 0x26402780e50fd2 0x25540b981d9025e)) (q (w 0x4d4242803d07fe 0xee0a78145004e 0x15b42bb85a7156d 0x7ec1fd80db01a2) (w 0x15e40f0827c810f 0xec0be81eb037a 0x5cc12d808707ee 0xc0078027009e))) (q (q (w 0x7640358001090a 0x9a403b400f82de 0x114c19c403b8132 0x10743574077844a) (w 0x1dc4d386f90d96 0x1b2203bc5830b36 0x1ea44d28347137e 0x1de3f480770f6e)) (q (w 0xb4c03b83db01fd 0x34c06e803b004e 0x764097812701b2 0x12c242803d01ca) (w 0xc030805b00a6 0x3c035816f0002 0xee0b98086801f 0xfdc01d812f0171))))) (q (q (q (q (w 0x5bc01e8003001e 0x60358001090a 0xe3cd84090db1 0xaaa007c09f0505) (w 0x37c012805d0912 0x55a004c0ab0012 0xa9416d403b8682 0x6840ff832b036a)) (q (w 0x1b3c42585fd0e1e 0xd942c5840711ee 0x176225859b076a 0x1ae2c583b50e1d) (w 0x7b202ec09b00b9 0x52416a40778af2 0x96a046c16f010f 0x1a43d281990376))) (q (q (w 0x10e40f6807703c2 0x113437d409983e6 0x25744d3409b8f5a 0x1f4a067c073134a) (w 0x33c35986fb1352 0x34e1f9816e819f 0x247c0698a27019d 0x49c04c839701aa)) (q (w 0x3562bf80010222 0x35406f811307b9 0x1e6a06ac001072e 0xa44aa80bb0062) (w 0xfdc0228397053a 0x9c0ab85c512d6 0x7cc0a2807701aa 0x7b40008111026a)))) (q (q (q (w 0x33c01e83348063 0x444093809901a6 0x3740f980250002 0x14c00a40bb8062) (w 0x9405d80271532 0x1dc0f980010062 0x166c2f386ce802b 0x5bc01e87ac804b)) (q (w 0x43e786ff12ba 0x8f405e81fc8063 0x9205dc6fb100e 0x17443a40cf880e) (w 0xc2c46686f7010a 0x179c03a870500e6 0xb6a02ec00102e2 0x6840ff832b098a))) (q (q (w 0x24a402e823f0e96 0x33c47b86e500d6 0x58405d8365080e 0xc0436a81d9007a) (w 0x41cb889107e6 0x5409380310bce 0x26aa01ec16f0132 0x1c2c31182d3017a)) (q (w 0xc4448803d0d66 0x2640938001072e 0x44c3f7403d8b62 0xf60008397007a) (w 0x2a6421987ef01f5 0x78412985f10daa 0x114171825b0afe 0xf401381570032)))))) (q (q (q (q (q (w 0x41cb8015024e 0x4e404c81f300ee 0xd84114816e802b 0x1efc4a1855515ca) (w 0x6c3d281350a76 0x4e400a804f0442 0xf600a821903ae 0xbcc572839306c1)) (q (w 0x12cc0f8805480bb 0xbcc02e85530a4a 0x1e9409a853b131e 0x88400083970036) (w 0xf409c8015009e 0x5410c81d7024e 0x1c3c08982508037 0x9c2c182230422))) (q (q (w 0xf600083bd009e 0x1c2c20780bd0ac5 0x22441de803d0dd6 0x88c1088001072e) (w 0x13c16980270b06 0x6c02780270062 0x5600a8139024e 0x9c05c84e50e39)) (q (w 0x1ebc120809b00f2 0x41cb87ad01fa 0x8a409c80af014e 0x6e0b78015024e) (w 0x234185895d0a81 0x49c00d815700e6 0x427f88b303d2 0x8a403284c3002a)))) (q (q (q (w 0x7a4043401b82de 0x5bc0b080531082 0xdc4342866b130a 0x409c87ad00f2) (w 0x2bc205801b1106 0x20c44384031802a 0x540578027009e 0xf4207807c807b)) (q (w 0x1eb41dd88770062 0x13a405780010272 0xc600a801b1106 0x8dc52581dd0ca9) (w 0x6409a825b0d7a 0x112c0ce8027009e 0x1e427480310f6e 0x220c1dd887700ea))) (q (q (w 0x5405787ad0036 0x22ca00cc0010272 0x1f8c537805302a2 0x431b807309c6) (w 0x130c00a809f0156 0x1cc27480190036 0x1f4200cc0010032 0x22cc0c2815102d6)) (q (w 0x5bc029801903b2 0x27c05584eb002e 0x135200bc4e3002a 0x1f1c12885eb0c92) (w 0x6400a80af014e 0x841dc836502ae 0x5ac36a401b8002 0x6e00d803182de))))) (q (q (q (q (w 0x134201ec05302dd 0x1e7c00185eb0c92 0x5405780a70036 0x5c1dc815706ca) (w 0x1bda001c0010042 0x9442f58649024e 0x841dc80030d22 0x27c05780a70156)) (q (w 0x40ab8365002a 0x1af2001c00100e6 0x4e43d6841d026a 0x220c00b80f5004e) (w 0x643d8800110ee 0xc40018015015e 0x2bc001840b0f62 0xa52000c019002a))) (q (q (w 0x60c0b740038c62 0x10bc20f8010802b 0xf4c0a1827a802f 0x11fc2ba89748033) (w 0xf4c17f401b88e6 0x13e2d780f08063 0x55a029c591070d 0x164419440559292)) (q (w 0x1ae2c8838480bb 0xc6a039c5830921 0x14ac0b140798046 0x2162c2808880fb) (w 0x5ba043c1d502dd 0x13f40b7408989f6 0x26627a816e811b 0x5ba04dc4f702dd)))) (q (q (q (w 0x73c0b740b983b6 0x33e0e6816e8177 0x5ba069c17902dd 0x1940b7406180c2) (w 0x16e02d816e80cb 0x5ba02cc05902dd 0x59c0b7405780ae 0x3660b4816e81ab)) (q (w 0x5ba02fc05f02dd 0x5fc0b740db82f6 0x3860be816e81bb 0x1942072c18502dd) (w 0x19417340f18002 0x163c53e40f587a6 0x14cc13484d681f3 0x163c04c868104da))) (q (q (w 0xf5417d40fb8d02 0x125a07ec713058e 0x21c03340ff86ba 0x21c05d81988207) (w 0x1941c982e8810f 0x2c633980b0820f 0x2c4502842101d9 0x30407840ed848e)) (q (w 0x10424040c1818a 0xc7404140c5856e 0x2e407282eb00fe 0x4ec1ac82ef0726) (w 0x20e05c806680ff 0x7b2088c0010ed5 0x38a089c38f11c6 0xddc44b41178156))))))) (q (q (q (q (q (q (w 0x78c00581ee823b 0x191400a412787ce 0x124078412f80ce 0x36e01e805b01b6) (w 0x8ea02cc0590105 0x16444134135865e 0xe8c18a8368827b 0x169428e8acd0b82)) (q (w 0x80c57884a08283 0x272c22d896d0b02 0x5320a1c37508da 0x5041d189d50a76) (w 0x52609e808b0b22 0x30c191414f95e2 0x30c40f4151858a 0xddc236815107a6))) (q (q (w 0x5044ea41518986 0x546045859102a2 0x5344ea851d1239 0x5443b785330132) (w 0x5020a8c0f10116 0x3bc12741558b22 0x272c1fa853b0416 0x5544ea846d029a)) (q (w 0x22c2c885a502a2 0x32a077c0f106ee 0x2a1c2c8825b0bae 0x142a985570726) (w 0xddc28e85c9062a 0x32e077813d01e2 0x4c05bc46d016d 0x22c07880ef0196)))) (q (q (q (w 0x714049845a8197 0xf840a0800d08da 0x22c2c884a107ca 0x11401980cb029e) (w 0x5340aa800c8127 0x22c06580930a66 0x42049c0450066 0x22c299814d02aa)) (q (w 0x55405b80108197 0x11401980930116 0x272c104896c816f 0x1ac008867f038a) (w 0x22c2c8851f0a3a 0x334236801080d7 0x22c2c88a67002e 0x21c43b9806a802f))) (q (q (w 0x2dc00b8149106e 0x53c04980cb0942 0x5e02280330116 0x44400b85eb004d) (w 0xe4c29980c4802f 0x664034806680d7 0x155201cc0d50072 0x1dda049c539012a)) (q (w 0x17a400b80958002 0x36412f40178222 0xe4c3d940b78132 0x4400980f0818b) (w 0x10a420d800d801a 0x1a5c18982a68023 0x81c2ba80870972 0x22428b8885152e))))) (q (q (q (q (w 0x11c40df807a8027 0xf4409b8ac508ce 0x1ee23182b904c2 0x3142a680bb0a89) (w 0x4406640c58726 0x32e23285910116 0x3be00b80450066 0xc92009c013002d)) (q (w 0x38414b802d00da 0xc4c2a980db0382 0x147411884470176 0x22dc19389d506b6) (w 0x4e409b808f0026 0x114019848507a2 0x21c2a94013802e 0x45c007865080db))) (q (q (w 0xe8c29e806c81b7 0x2b1406d85bf043e 0x441a8846307a2 0x5c02280330026) (w 0x1ea009c0170272 0x30c328407b8a6a 0x3fc12684e7006e 0x14741ae84f30566)) (q (w 0xf3c047818b13aa 0x23c4ea851d018a 0x11401983cf0316 0x3bc00b801306ba) (w 0x41a01bc0170272 0x28400b835d079e 0x5c02280330026 0x1140198405006e)))) (q (q (q (w 0x26c41764013802e 0xde1e8805d15ae 0x11600982c1002e 0x1302062c35103c9) (w 0xdf2070c0890016 0x414080801d01ce 0xa7c48b89f30b66 0x180c335862b0c9a)) (q (w 0xdfc321863b0c7e 0x6a200ec49d0b16 0x17741b4824f03c2 0x1db400e80970246) (w 0x164423280e1120a 0x1dd43b287710ec2 0x2bea00ec1290de6 0x3be2c88465060a))) (q (q (w 0xd6c18c831f0039 0x276417a89d50606 0x11941e8805d018a 0x1141fb82c1002e) (w 0x13a43b383c50026 0x4ba00ec7650ede 0x19415a89591402 0xd741e78393020e)) (q (w 0xb0400e80458212 0x5c14080170026 0xa4411a8134803b 0x63c127893f0372) (w 0xc1408480d101e2 0x292408c89b106de 0x17642d683c9051e 0x11942c8836d066e)))))) (q (q (q (q (q (w 0xdbc1e4802301de 0x7400982c1002e 0xd6c19989d481a3 0xf5c16089b10936) (w 0x7ca080c013002e 0x2bc044800b02a6 0xc1c84105803a 0x14e40948813020a)) (q (w 0x66c21283511492 0x5c1eb82c10202 0xe0688013003a 0x4061eb80af0515) (w 0xda429381330bb5 0xe5405e8a731022 0x2bc2b885770afe 0x4043b6849d0712))) (q (q (w 0x2754056835b0262 0x11a423086f30336 0x13a4001844108d6 0x1d943b783bf0542) (w 0x4c160801707ae 0xe0688033003a 0x1e340cd83930e25 0xc00e82850582)) (q (w 0x3f2019c0170026 0xe4c14283d5031a 0x11a423089d504fe 0x7406880030066) (w 0xe00982c1002e 0x86c2bd83d70719 0xe2c140401d817e 0xb0400180170067)))) (q (q (q (w 0x24240db40ad8026 0xb0205fc53313e2 0x34600980030322 0x163c29980990039) (w 0x1194056819b045a 0x34423489d506b6 0x5c160800303ce 0x34c26c401d8026)) (q (w 0xf5410d86b105d6 0x11a414080eb13aa 0xc3c05f85d908ca 0x163c00e835d09e6) (w 0xb0400181e70a66 0x3ba001c013002e 0xf241b685df066e 0xa009c46506de))) (q (q (w 0xe406e40038002 0x761a8800c802f 0x26400289f11286 0x3c201cc53303ce) (w 0x1fa408840ad80b6 0x34e2ae876681a3 0xf940a081430019 0x3762c885a50116)) (q (w 0x12640f9826f0641 0x19a075c0890016 0x87405d8017015a 0x12404480a708de) (w 0x37406940ad8016 0x3763b2876f09d2 0x25c015837301ed 0x2c05680eb0da6))))) (q (q (q (q (w 0x344228876d0112 0x1dbc096868709d2 0x1dd43b287670006 0x24da068c76b01ba) (w 0xc6418f836301c2 0x4c4062843d01de 0x17401b83f70196 0xa04232858707a2)) (q (w 0x1a1c42f83c501a2 0x1d9c001876f025a 0x44201bc0010eca 0xb4078405d8786) (w 0x324061812f018b 0x34603481028197 0x72441080090239 0xf4c2c88031018e))) (q (q (w 0x29c03f824a8013 0x32c00480df0312 0xdc1c9806507a6 0xda03fc0d30013) (w 0x34c03f8045808a 0x26022800880ff 0x47c14c820503d5 0x10c216803f010e)) (q (w 0xb2c068801500ce 0x19243798065025e 0x2c30c83650006 0x1dac3ba8071080e) (w 0xdc02e833b0ed2 0xa04004807f09c6 0x4ba004c7670012 0x2201bc015008e)))) (q (q (q (w 0xa2400c40098002 0xacc04d806501ea 0x6201fcaa30082 0x1941e9840d067a) (w 0x14cc1a2806b0132 0x664ff857b0566 0x2fc23f835b0019 0x79c23289750aea)) (q (w 0x53400d800c808b 0x534006401b8a66 0x7ba023c08b0282 0x2dc015819903c2) (w 0x26424f809d0016 0x14cc023802680ff 0x11443b640478b1e 0x11c00c876500fe))) (q (q (w 0x39200cc0090b1e 0x11e04c80bb01b2 0x1da200cc0190ed5 0x3ea04dc01902ae) (w 0x2dc50381990366 0x274005813f03a6 0x2642c785cb093e 0x1fc026406b80d6)) (q (w 0x24c4379404d8eca 0x17f204ec441089a 0x84404080f90536 0x56c25280970a62) (w 0x101c42f88090076 0x14cc04e876d06ca 0x195c02a403b8b1e 0x11c0cc809d0076))))))))) (q (q (q (q (q (q (q (w 0x14cc2c7806501a2 0x34c026806b0132 0x163c001809b0ed2 0x6402e85870012) (w 0x250c00d40198222 0x1600285330132 0x2200cc0010031 0x6401c80190066)) (q (w 0x43b340098012 0x1db2004c0090033 0xd7c031401b8002 0xe620f800c8067) (w 0x1644533808b019a 0x10ec08681d08077 0x2bc0298ac30632 0x16441e6839b086a))) (q (q (w 0x136004803b06de 0x3b444b80a30e51 0x14e12383cb0162 0xb640f181a51419) (w 0x128444b812b00a6 0xa142118ac3074e 0xec1b785910796 0x4ea026c009009a)) (q (w 0x3c4500830900b2 0x2afc55c8127001a 0xf34087839b015e 0x279c002809906de) (w 0x22002c04d0012 0x63a002c005143e 0x4d404482350272 0x17642d680870126)))) (q (q (q (w 0x4c29c89b10232 0x8c01d836f01de 0x16441b683c9051e 0x4c04c80448027) (w 0x2ae2002c009000a 0x4e1b783cd015e 0x3201dc0990aa1 0x14239846d0026)) (q (w 0x19447440058012 0xc9c00640458726 0x1dd2026c34d011e 0x14e3b3876b080e) (w 0x15621884210019 0x1e202cc64f0019 0xf3c04783130e52 0x1ae050832c80c7))) (q (q (w 0xf4c1a782ad020d 0x2061e88adc80f3 0x46a045c4250019 0x3c2049c45501ce) (w 0x3c202bc05f00ae 0x11240ca405f84f2 0xf1c08840978886 0x12043fe82f08137)) (q (w 0x109c026409d89b2 0xd6c00e40a18792 0x11141bc861a803b 0xe2051c1f507fa) (w 0xa44564039885e 0x2c614e88b10042 0x22a05bc0090f6d 0xa143c687130832))))) (q (q (q (q (w 0x19407f408b8726 0xc402c40bf8132 0x1a5a018c3d3018e 0x2bc00580890762) (w 0x120c1194059804e 0x7bc0f08089015a 0x400583b103e6 0x16602c85b1015e)) (q (w 0x24e1b584030125 0x4ea00bc0bb002d 0x340288087009e 0x186401b8067025e) (w 0x2c03c803f00ca 0xfe1e980ad0112 0x13e078805b025d 0x4056843f007d))) (q (q (w 0xd40c0403f80b2 0x121401f800b00b2 0xf404186b6806b 0x89c369804f083a) (w 0x405680490eca 0x224005847500fe 0x13a01fc02700b2 0x1241d1821f002e)) (q (w 0x1fc01f86970756 0x2c02c803508ea 0x249a00bc28d0112 0x2b43698aaf0caa) (w 0x112c1b283bd0006 0x55c00487770b36 0x5c02c80010ece 0xd602c8018802f)))) (q (q (q (w 0x1240468355009d 0x15ec24a403f8016 0x16401f84750056 0xf400a8043006e) (w 0xa040058049009e 0x21c0f081ef0222 0x124027803d00ce 0x130c00b80590002)) (q (w 0x442005c0890016 0x16403f4015802e 0x2c3b781770b26 0x8414680150002) (w 0x1bca005c035002a 0x7840cc40158272 0x14f41a9806c802f 0xe8c10f85bf0276))) (q (q (w 0xdbc03c8a27022e 0x2c21a8039015e 0x289c08681168057 0xf34057836f00f2) (w 0xd6005843500aa 0x44c21188970ab1 0x1a9404d88090eca 0x10042c2880704ba)) (q (w 0xfc41f1876d0de6 0x9c2cd8035141a 0x2bc1b785cb0dea 0x2c21a83f7079a) (w 0xd4499802a806b 0x1dac3b4836f079a 0xce27980328057 0x1042015c02b0ecd)))))) (q (q (q (q (q (w 0x1df451380310ae6 0xe6c00983cd018e 0xc6005836f015e 0x1bc0168287005d) (w 0x34409081250182 0x1941c9804501be 0x1da2017c0af07b2 0x12ba018c7670062)) (q (w 0xc401540358956 0x2d401681ee8057 0x2ac44b87268063 0xe4c03280df013e) (w 0xd201cc00b07a6 0x1dc0a283f710fe 0x29c1178383076e 0x14c51b40358ffe))) (q (q (w 0x45c1c18211004e 0x32406180f1005a 0x19409080df0de6 0xfe053876b07a6) (w 0x11443438035004d 0x3cc3b289050662 0x16343b5837b007e 0xac005805d0eda)) (q (w 0xcc063813a806b 0xce00580710072 0xea404f80ab112d 0x114c37980c701be) (w 0x194019814b0882 0xc3b5837b07a6 0x28c30640338da6 0xf0400f819f028e)))) (q (q (q (w 0x217c16f86630cb6 0x241419886870d1e 0x1db401980f30eca 0x102402e80030ee2) (w 0xd4005876b0da6 0x7e3b4802b00ea 0x11ec05780e301e1 0x7e000801e8057)) (q (w 0x3c2019c00b0ed9 0xe24052826b0562 0xf64022888b020e 0xfe014801e806b) (w 0xfc00f83970675 0xcfc006403f804e 0x21416e81148087 0x1f434382391012))) (q (q (w 0x165c4b282d700e6 0x112c1cb87ed00e2 0x130c03a801f0bd2 0x2c2c4859b093a) (w 0xfa2019c033007e 0x26402380d1002e 0x1f4c07486f2802f 0x17c07880f301ae)) (q (w 0x5c02d803d00ca 0x1bca022c00b015e 0xb5c12e80f3005e 0x1dbc02286d3081e) (w 0x2c2cd8075077a 0x2122022c01f0bd2 0xef4225802503ee 0x7c3b3805306ca))))) (q (q (q (q (w 0xfc2f480450b62 0xa43ba401f8066 0xce2bf8a26804b 0x39200fc001003d) (w 0x7c088403f819e 0xe4c035892e803f 0x2c05083cf06ba 0x118c0088292808b)) (q (w 0x1160318045010e 0xad401b80c30189 0x41c1c980650072 0x8e1e8802306ba) (w 0x3c200dc00b0035 0x45c007800d0102 0x3e1e8808f05c2 0xc4c3f1807b0019))) (q (q (w 0x23c1d180bb00c6 0x2c1e884e3001e 0x8e05f8022806f 0x442df83510691) (w 0xe4c02240118746 0x116098801e8073 0x342ea835b06ad 0x208c02683270882)) (q (w 0x1ae405d86850022 0x3c04788ad0746 0x8f43b283d1080a 0x9c00a80390272) (w 0x4d2007c003003e 0x6b40f08559010e 0x230408b803108c6 0x2bc1998013144e)))) (q (q (q (w 0x1d94247876706de 0x41e880230da6 0x4600585b10006 0x6c022801f001e) (w 0x3e146801f0252 0x7c01b8011004d 0x3c00d801f0262 0x2c4048400f851a)) (q (w 0x1bca008c397090a 0x436940138002 0x6e0148026802b 0xccc1868043020d) (w 0x2c1ea839306ba 0x7c00d85b10047 0x4c1df87d28037 0x4094876501e6))) (q (q (w 0x4400d800b003e 0x7c0108019003e 0x45c019400f801e 0xfe2008c00b08f2) (w 0x41c175810d0562 0xc24006834f006a 0x2cc1ec80a900ca 0x25c12440138726)) (q (w 0x27200cc343032a 0x48408586f9134e 0x8ac06b841301b2 0xf4015805f01e2) (w 0x14cc00b804b00b6 0x163c00480af0132 0x54c008401b8016 0x14cc00e80230bb6))))))) (q (q (q (q (w 0x2bc2c780290132 0xfa008c33307ae 0xb40cc80f101aa 0x760f081e300d2) (w 0x1c200fc00f0129 0x1d2c05c835f0076 0x1134207813b0a4a 0x34437986d311d2)) (q (w 0x194017801310c6 0xa40028003090a 0x2c3b28393077a 0x3c05b801f004a) (w 0x7c002828d0002 0x184226884c8027 0xc16480170036 0x2f418b4017878e))) (q (q (w 0x127413980970d46 0x26b400180170ede 0x1db4002828d0052 0x2c00782c901e6) (w 0x1ffc146802500ea 0x18b4342866b0d0e 0x1db4133868f0cb6 0x7c0028003078e)) (q (w 0x9cc00c40178016 0x1e007849d000e 0x19f42098441073d 0x6a410882050bc6) (w 0xb400e80db01e2 0x39403381990082 0x2642c7853301a2 0x48c003876f008e)))) (q (q (q (w 0xf1c00180af00c2 0x141468029135a 0x103c16480f30eda 0x2c35b80b90da6) (w 0x18b400b86d3083a 0x1a3c3ff88050cd6 0x3cc13386870d0a 0xb2403a876d004a)) (q (w 0x1414683c70006 0x4c000800b003e 0x23a2003c00f016e 0x124c00680a500ae) (w 0x22c1c9846908c2 0x43b5876507aa 0x141468029000e 0x3600780b7003e))) (q (q (w 0x1dbc0ca84590d45 0x4418880bd0126 0x5409186b70de6 0x2bc09b81310252) (w 0xdc434386850cd6 0x1d43b5876d004a 0xa3401489ad0006 0x2c007801f000a)) (w 0x1c05b800d0002 0xdec0044001801e 0x1f0002 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h60 h76 h80 h81 h91 h120 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u26 := (R u60 (R u28 (R u27 Z1398 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1401 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1403 27) 28) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720288 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1470,Z2336,Z3412⟩,⟨Z360,Z1750,Z2433,Z3835⟩,⟨(R Z694 u16 16),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37),Z3973⟩,⟨Z1038,Z2140,(R (R u121 Z2945 121) u122 122),Z4083⟩⟩,⟨⟨(R u1 Z44 1),Z1537,Z2362,Z3644⟩,⟨(R u76 Z489 76),Z1773,(R Z2537 u81 81),Z3880⟩,⟨(R u80 (R u76 Z804 76) 80),(R u101 Z1940 101),(R u120 Z2795 120),Z4003⟩,⟨(R u21 Z1085 21),(R Z2196 u59 59),(R u57 Z3117 57),Z4106⟩⟩,⟨⟨(R u65 Z127 65),Z1582,Z2382,Z3713⟩,⟨(R u76 Z539 76),Z1812,(R Z2593 u122 122),Z3909⟩,⟨(R u21 (R u1 Z847 1) 21),Z2011,Z2850,(R Z4029 u20 20)⟩,⟨(R u85 Z1168 85),Z2234,(R (R Z3205 u122 122) u128 128),Z4131⟩⟩,⟨⟨(R u76 Z184 76),(R u37 (R u1 Z1672 1) 37),Z2411,Z3775⟩,⟨Z618,Z1865,Z2646,Z3953⟩,⟨Z936,Z2059,(R u57 Z2924 57),(R Z4065 u32 32)⟩,⟨(R u121 Z1268 121),Z2299,(R Z3262 u128 128),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1484 85),Z2342,Z3467⟩,⟨(R u65 Z434 65),Z1754,Z2456,Z3860⟩,⟨(R u80 Z700 80),(R u37 Z1908 37),(R u101 (R u85 Z2742 85) 101),Z3979⟩,⟨(R u21 Z1049 21),Z2156,(R u57 Z2951 57),Z4088⟩⟩,⟨⟨(R u65 Z69 65),Z1542,Z2369,Z3654⟩,⟨(R u76 Z498 76),Z1788,Z2563,Z3885⟩,⟨(R u80 (R u76 Z810 76) 80),(R u37 Z1961 37),Z2823,Z4015⟩,⟨(R u85 Z1107 85),Z2218,(R u121 Z3138 121),Z4113⟩⟩,⟨⟨Z139,Z1589,Z2387,Z3719⟩,⟨(R u76 Z547 76),Z1818,Z2606,Z3917⟩,⟨Z920,Z2026,(R u120 Z2895 120),(R Z4036 u26 26)⟩,⟨Z1180,Z2250,(R (R Z3210 u122 122) u128 128),Z4135⟩⟩,⟨⟨Z261,(R u101 (R u65 Z1698 65) 101),Z2416,Z3783⟩,⟨Z645,Z1869,(R u60 Z2655 60),Z3959⟩,⟨Z969,(R u57 Z2074 57),(R u57 Z2928 57),(R Z4069 u32 32)⟩,⟨Z1331,(R u101 Z2311 101),(R u60 Z3270 60),Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1500,Z2346,Z3524⟩,⟨(R u65 Z446 65),Z1758,(R Z2461 u16 16),Z3866⟩,⟨(R Z747 u16 16),Z1931,Z2770,(R Z3987 u32 32)⟩,⟨(R u85 Z1064 85),(R Z2167 u122 122),(R u121 Z3037 121),Z4094⟩⟩,⟨⟨Z88,Z1547,Z2373,Z3663⟩,⟨Z503,Z1798,Z2577,Z3898⟩,⟨(R u80 (R u76 Z816 76) 80),(R u101 Z1986 101),(R Z2830 u56 56),(R Z4021 u20 20)⟩,⟨Z1129,Z2222,Z3158,Z4117⟩⟩,⟨⟨Z174,(R Z1601 u91 91),Z2391,Z3735⟩,⟨(R u80 (R u76 Z592 76) 80),Z1842,Z2626,(R Z3944 u26 26)⟩,⟨Z924,(R u120 Z2045 120),(R u120 Z2908 120),(R Z4040 u26 26)⟩,⟨(R u120 Z1217 120),(R u76 Z2256 76),(R Z3233 u59 59),Z4141⟩⟩,⟨⟨Z300,Z1723,Z2424,Z3789⟩,⟨Z660,(R u101 Z1890 101),Z2677,(R Z3964 u26 26)⟩,⟨(R (R Z988 u81 81) u91 91),(R u121 Z2096 121),(R u121 Z2937 121),(R Z4073 u32 32)⟩,⟨(R Z1339 u122 122),(R u101 Z2320 101),Z3322,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1527,Z2356,Z3579⟩,⟨Z466,Z1763,(R u80 Z2476 80),Z3875⟩,⟨(R u80 Z756 80),(R u101 Z1936 101),(R u120 Z2791 120),Z3995⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2191 u59 59),Z3105,Z4102⟩⟩,⟨⟨(R u65 Z117 65),(R u27 Z1566 27),Z2378,Z3672⟩,⟨Z512,Z1808,(R Z2588 u122 122),Z3904⟩,⟨(R u80 (R u76 Z822 76) 80),(R u101 Z1998 101),(R u120 Z2840 120),(R Z4025 u20 20)⟩,⟨(R u85 Z1157 85),(R u60 Z2226 60),Z3181,Z4124⟩⟩,⟨⟨Z179,(R u80 Z1646 80),Z2400,Z3760⟩,⟨(R u80 (R u76 Z602 76) 80),Z1846,Z2642,Z3949⟩,⟨Z929,Z2050,(R u57 Z2915 57),(R Z4044 u26 26)⟩,⟨(R u120 Z1226 120),(R u76 Z2264 76),(R Z3258 u128 128),Z4148⟩⟩,⟨⟨Z345,Z1728,Z2428,Z3821⟩,⟨(R Z668 u69 69),(R u101 Z1895 101),(R u120 Z2685 120),Z3969⟩,⟨Z1021,(R u121 Z2109 121),(R u121 Z2941 121),Z4079⟩,⟨(R u28 (R u27 Z1349 27) 28),Z2330,Z3331,(R u28 (R u27 Z1349 27) 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1475 85),Z2339,Z3458⟩,⟨Z402,Z1751,Z2434,Z3854⟩,⟨(R Z695 u16 16),Z1905,(R u37 (R u21 Z2716 21) 37),Z3974⟩,⟨(R Z1039 u92 92),Z2141,(R u60 (R u57 Z2947 57) 60),Z4085⟩⟩,⟨⟨(R u65 Z63 65),Z1538,Z2365,Z3645⟩,⟨Z492,Z1774,Z2541,Z3881⟩,⟨(R u80 Z806 80),(R u101 Z1941 101),Z2797,Z4005⟩,⟨(R u85 Z1103 85),Z2202,(R u57 Z3118 57),Z4107⟩⟩,⟨⟨(R u65 Z128 65),Z1583,Z2383,Z3715⟩,⟨(R u76 Z542 76),Z1813,Z2594,Z3910⟩,⟨(R u21 (R u1 Z849 1) 21),Z2016,Z2852,(R Z4032 u20 20)⟩,⟨(R u85 Z1169 85),(R u60 Z2235 60),(R (R Z3206 u122 122) u128 128),Z4132⟩⟩,⟨⟨(R u76 Z185 76),(R u37 (R u1 Z1677 1) 37),Z2413,Z3776⟩,⟨Z619,Z1866,Z2647,Z3954⟩,⟨(R u27 Z954 27),Z2064,(R u57 Z2925 57),(R Z4066 u32 32)⟩,⟨(R u121 Z1271 121),(R u101 Z2304 101),Z3263,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1487 85),Z2343,Z3491⟩,⟨(R u65 Z437 65),Z1755,(R Z2457 u16 16),Z3861⟩,⟨Z707,(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101),Z3980⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2161,(R u57 Z2952 57),Z4089⟩⟩,⟨⟨(R u65 Z70 65),Z1543,Z2370,Z3656⟩,⟨(R u76 Z499 76),Z1791,Z2564,Z3886⟩,⟨(R u80 Z811 80),(R u37 Z1970 37),Z2824,(R (R Z4017 u20 20) u26 26)⟩,⟨(R u85 Z1109 85),Z2219,(R u121 Z3143 121),Z4114⟩⟩,⟨⟨Z141,Z1595,Z2388,Z3721⟩,⟨Z551,Z1819,(R Z2615 u59 59),Z3940⟩,⟨Z921,Z2029,(R u120 Z2901 120),(R Z4037 u26 26)⟩,⟨Z1213,Z2251,Z3211,Z4136⟩⟩,⟨⟨Z262,(R u101 (R u65 Z1703 65) 101),Z2418,Z3784⟩,⟨Z648,Z1870,(R u60 Z2661 60),Z3960⟩,⟨Z972,(R u57 Z2076 57),(R (R u57 Z2929 57) u59 59),(R Z4070 u32 32)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u101 Z2313 101),(R u60 Z3276 60),(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1510,Z2347,Z3525⟩,⟨(R u65 Z449 65),Z1760,(R u80 Z2465 80),Z3868⟩,⟨(R Z748 u16 16),(R u101 Z1932 101),Z2771,Z3989⟩,⟨(R u85 Z1066 85),(R Z2168 u122 122),(R u121 Z3039 121),Z4099⟩⟩,⟨⟨(R u1 Z92 1),Z1550,Z2374,Z3665⟩,⟨Z504,Z1799,Z2580,(R Z3900 u20 20)⟩,⟨(R u80 Z819 80),(R u101 Z1987 101),(R u120 Z2837 120),(R Z4022 u20 20)⟩,⟨(R u21 Z1142 21),Z2223,Z3173,Z4119⟩⟩,⟨⟨(R u76 Z175 76),(R Z1605 u91 91),Z2392,Z3756⟩,⟨(R u80 (R u76 Z596 76) 80),Z1843,Z2633,(R Z3946 u32 32)⟩,⟨Z925,(R u120 Z2047 120),(R (R u120 Z2909 120) u128 128),(R Z4041 u26 26)⟩,⟨Z1219,(R u76 Z2258 76),(R Z3234 u59 59),Z4143⟩⟩,⟨⟨Z305,Z1724,Z2425,Z3791⟩,⟨Z663,(R u101 Z1891 101),(R u120 Z2679 120),(R Z3966 u32 32)⟩,⟨Z1016,(R u121 Z2100 121),(R u121 Z2938 121),(R Z4074 u32 32)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u101 Z2322 101),Z3325,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1530,Z2358,Z3589⟩,⟨Z477,Z1765,(R Z2482 u128 128),Z3876⟩,⟨(R u80 Z760 80),(R u101 Z1937 101),(R u120 Z2792 120),Z3997⟩,⟨Z1076,(R Z2193 u59 59),(R u57 Z3106 57),Z4103⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1571 27),Z2379,Z3707⟩,⟨(R u27 Z528 27),Z1809,(R Z2589 u122 122),Z3905⟩,⟨(R u80 Z827 80),(R u101 Z1999 101),(R u120 Z2841 120),(R Z4026 u20 20)⟩,⟨(R u85 Z1159 85),Z2228,Z3182,Z4125⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1654 u92 92) u128 128),Z2401,Z3762⟩,⟨(R u80 (R u76 Z604 76) 80),Z1851,Z2643,Z3950⟩,⟨(R Z930 u81 81),(R u120 Z2051 120),(R u57 Z2916 57),(R Z4045 u26 26)⟩,⟨(R u120 Z1227 120),(R u76 Z2267 76),(R Z3259 u128 128),Z4152⟩⟩,⟨⟨(R Z347 u69 69),Z1729,Z2430,Z3825⟩,⟨(R Z669 u69 69),(R u101 Z1896 101),(R u120 Z2686 120),Z3970⟩,⟨Z1031,Z2117,(R u121 Z2942 121),Z4080⟩,⟨(R u27 Z1353 27),Z2332,Z3339,(R u27 Z1353 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1481 85),Z2340,Z3462⟩,⟨Z406,Z1752,Z2435,Z3858⟩,⟨(R Z697 u16 16),(R u37 Z1906 37),(R u37 (R u21 Z2720 21) 37),Z3975⟩,⟨(R Z1040 u92 92),Z2143,(R u60 (R u57 Z2948 57) 60),Z4086⟩⟩,⟨⟨(R u65 Z64 65),Z1539,Z2366,Z3651⟩,⟨Z495,Z1785,Z2553,Z3882⟩,⟨(R u80 (R u76 Z808 76) 80),Z1957,Z2804,Z4006⟩,⟨(R u85 Z1104 85),Z2213,(R u121 Z3132 121),Z4109⟩⟩,⟨⟨(R u65 Z129 65),Z1587,Z2385,Z3716⟩,⟨(R u76 Z543 76),Z1814,Z2600,Z3913⟩,⟨Z883,Z2022,Z2858,(R Z4033 u20 20)⟩,⟨(R u85 Z1170 85),(R u60 Z2237 60),(R (R Z3207 u122 122) u128 128),Z4133⟩⟩,⟨⟨(R u76 Z187 76),(R u37 (R u1 Z1678 1) 37),Z2414,Z3780⟩,⟨Z621,Z1867,(R u60 Z2649 60),Z3955⟩,⟨(R u27 Z956 27),(R u57 Z2067 57),(R u57 Z2926 57),(R Z4067 u32 32)⟩,⟨(R u121 Z1280 121),(R u101 Z2307 101),(R u60 Z3265 60),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1493 85),Z2344,Z3495⟩,⟨(R u65 Z440 65),Z1756,(R Z2458 u16 16),Z3862⟩,⟨(R u80 Z713 80),(R u37 Z1911 37),(R u101 (R u85 Z2746 85) 101),(R Z3981 u20 20)⟩,⟨(R u85 Z1060 85),(R Z2164 u122 122),(R u57 Z2954 57),Z4090⟩⟩,⟨⟨(R u65 Z71 65),Z1544,Z2371,Z3658⟩,⟨(R u76 Z500 76),Z1796,Z2565,Z3896⟩,⟨(R u80 Z813 80),(R u37 Z1974 37),Z2826,(R (R Z4019 u20 20) u32 32)⟩,⟨(R u85 Z1111 85),Z2220,(R u121 Z3144 121),Z4115⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1599,Z2389,Z3722⟩,⟨Z556,Z1839,(R Z2616 u59 59),Z3941⟩,⟨Z922,Z2042,(R (R u120 Z2906 120) u128 128),(R Z4038 u26 26)⟩,⟨Z1214,(R u76 Z2253 76),Z3219,Z4139⟩⟩,⟨⟨(R Z294 u69 69),(R u101 (R u65 Z1704 65) 101),Z2420,Z3786⟩,⟨Z651,(R u37 (R Z1888 u5 5) 37),(R u120 Z2674 120),Z3961⟩,⟨Z981,(R u57 Z2080 57),(R u121 Z2935 121),(R Z4071 u32 32)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u101 Z2316 101),Z3319,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1520,Z2348,Z3577⟩,⟨Z455,Z1761,(R u80 Z2468 80),Z3873⟩,⟨(R Z749 u16 16),(R u101 Z1933 101),(R Z2777 u56 56),Z3990⟩,⟨(R u85 Z1068 85),(R Z2169 u122 122),(R u60 (R u28 Z3070 28) 60),Z4100⟩⟩,⟨⟨(R u1 Z103 1),Z1551,Z2375,Z3668⟩,⟨Z505,Z1800,Z2583,(R Z3901 u26 26)⟩,⟨(R u80 (R u76 Z820 76) 80),(R u101 Z1995 101),(R u120 Z2838 120),(R Z4023 u20 20)⟩,⟨(R u21 Z1144 21),Z2224,Z3179,Z4122⟩⟩,⟨⟨(R u76 Z176 76),(R u80 Z1635 80),Z2395,Z3758⟩,⟨(R u80 (R u76 Z598 76) 80),Z1844,Z2639,Z3947⟩,⟨Z926,Z2048,(R (R u120 Z2910 120) u128 128),(R Z4042 u26 26)⟩,⟨(R u120 Z1221 120),Z2260,(R Z3236 u59 59),Z4146⟩⟩,⟨⟨Z308,Z1726,Z2426,Z3810⟩,⟨(R Z665 u69 69),(R u101 Z1892 101),(R u120 Z2680 120),Z3967⟩,⟨Z1018,(R u121 Z2102 121),(R u121 Z2939 121),(R Z4077 u32 32)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z2325,Z3327,(R u28 (R u27 Z1346 27) 28)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1532,Z2359,Z3598⟩,⟨(R (R Z480 u12 12) u26 26),Z1770,(R u57 Z2490 57),Z3878⟩,⟨Z770,(R u101 Z1938 101),(R u120 Z2793 120),Z3999⟩,⟨(R u21 Z1081 21),(R Z2194 u59 59),(R u57 Z3111 57),Z4104⟩⟩,⟨⟨(R u65 Z125 65),(R u27 Z1572 27),Z2380,Z3708⟩,⟨(R u27 Z531 27),Z1810,(R Z2591 u122 122),Z3907⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2000 101),(R u120 Z2842 120),(R Z4027 u20 20)⟩,⟨(R u85 Z1166 85),(R u60 Z2229 60),Z3184,Z4126⟩⟩,⟨⟨(R u76 Z182 76),Z1659,Z2402,Z3763⟩,⟨(R u80 (R u76 Z609 76) 80),Z1856,Z2644,Z3951⟩,⟨(R Z932 u81 81),(R u120 Z2054 120),(R u57 Z2917 57),(R Z4048 u26 26)⟩,⟨Z1235,(R Z2270 u124 124),(R Z3260 u128 128),Z4153⟩⟩,⟨⟨(R Z350 u69 69),Z1732,Z2431,Z3830⟩,⟨Z671,(R u101 Z1898 101),Z2689,Z3971⟩,⟨(R Z1036 u92 92),Z2138,(R u121 Z2943 121),Z4081⟩,⟨(R (R u27 Z1367 27) u59 59),Z2333,Z3341,(R (R u27 Z1367 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1482 85),Z2341,Z3463⟩,⟨(R u1 Z408 1),Z1753,Z2437,Z3859⟩,⟨(R u80 Z698 80),(R u37 Z1907 37),(R u101 (R u85 Z2736 85) 101),Z3976⟩,⟨(R Z1041 u92 92),Z2154,(R u60 (R u57 Z2949 57) 60),Z4087⟩⟩,⟨⟨(R u65 Z65 65),Z1541,Z2367,Z3653⟩,⟨(R u76 Z497 76),Z1787,Z2562,Z3883⟩,⟨(R u80 (R u76 Z809 76) 80),(R u37 Z1959 37),Z2806,Z4013⟩,⟨(R u85 Z1106 85),Z2217,(R u121 Z3137 121),Z4112⟩⟩,⟨⟨(R u65 Z130 65),Z1588,Z2386,Z3718⟩,⟨(R u76 Z545 76),Z1817,Z2601,Z3916⟩,⟨(R (R Z904 u20 20) u26 26),Z2024,(R u120 Z2889 120),(R (R Z4035 u26 26) u32 32)⟩,⟨(R u85 Z1171 85),(R u60 Z2240 60),(R Z3209 u122 122),Z4134⟩⟩,⟨⟨Z247,(R u101 (R u65 Z1692 65) 101),Z2415,Z3782⟩,⟨Z622,Z1868,Z2650,Z3956⟩,⟨Z968,(R u57 Z2070 57),(R u57 Z2927 57),(R Z4068 u32 32)⟩,⟨Z1319,(R u101 Z2310 101),Z3267,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1496,Z2345,Z3517⟩,⟨(R u65 Z443 65),Z1757,(R Z2460 u16 16),Z3863⟩,⟨Z724,(R u37 Z1913 37),Z2753,(R Z3983 u26 26)⟩,⟨(R u85 Z1062 85),(R Z2166 u122 122),(R u121 Z3036 121),Z4092⟩⟩,⟨⟨Z87,Z1545,Z2372,Z3661⟩,⟨(R u76 Z501 76),Z1797,Z2567,Z3897⟩,⟨(R u80 (R u76 Z815 76) 80),(R u101 Z1985 101),(R Z2829 u56 56),(R Z4020 u20 20)⟩,⟨(R u85 Z1112 85),Z2221,(R u121 Z3150 121),Z4116⟩⟩,⟨⟨(R u76 Z172 76),(R Z1600 u91 91),Z2390,Z3724⟩,⟨(R Z564 u91 91),Z1840,(R Z2618 u59 59),(R Z3943 u20 20)⟩,⟨Z923,(R u120 Z2043 120),(R (R u120 Z2907 120) u128 128),(R Z4039 u26 26)⟩,⟨(R u120 Z1215 120),Z2254,(R Z3232 u59 59),Z4140⟩⟩,⟨⟨(R Z297 u69 69),Z1712,Z2421,Z3787⟩,⟨Z657,(R u101 Z1889 101),Z2676,(R Z3963 u20 20)⟩,⟨(R (R Z983 u81 81) u91 91),(R u121 Z2093 121),(R u121 Z2936 121),(R Z4072 u32 32)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u101 Z2317 101),Z3321,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1521 u26 26) u32 32),Z2349,Z3578⟩,⟨Z459,Z1762,Z2472,Z3874⟩,⟨(R u80 Z751 80),(R u101 Z1934 101),(R u120 Z2790 120),Z3993⟩,⟨(R u85 Z1073 85),Z2170,(R u60 (R Z3073 u59 59) 60),Z4101⟩⟩,⟨⟨(R u65 Z116 65),Z1553,Z2377,Z3670⟩,⟨Z510,Z1801,Z2586,(R Z3903 u32 32)⟩,⟨(R u80 (R u76 Z821 76) 80),(R u101 Z1996 101),(R u120 Z2839 120),(R Z4024 u20 20)⟩,⟨(R u85 Z1156 85),Z2225,Z3180,Z4123⟩⟩,⟨⟨Z177,(R u80 Z1640 80),Z2398,Z3759⟩,⟨(R u76 Z600 76),Z1845,Z2641,Z3948⟩,⟨Z927,(R u120 Z2049 120),(R (R u120 Z2911 120) u128 128),(R Z4043 u26 26)⟩,⟨(R u120 Z1223 120),(R u76 Z2262 76),Z3257,Z4147⟩⟩,⟨⟨Z309,Z1727,Z2427,Z3820⟩,⟨(R Z666 u69 69),(R u101 Z1894 101),Z2683,Z3968⟩,⟨Z1019,(R u121 Z2106 121),(R u121 Z2940 121),(R Z4078 u32 32)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z2329,Z3328,(R u28 (R u27 Z1347 27) 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1533,Z2361,Z3620⟩,⟨(R u76 Z488 76),Z1771,(R u121 Z2516 121),Z3879⟩,⟨Z776,(R u101 Z1939 101),(R u120 Z2794 120),Z4001⟩,⟨(R u21 Z1083 21),(R Z2195 u59 59),(R u57 Z3112 57),Z4105⟩⟩,⟨⟨(R u65 Z126 65),Z1573,Z2381,Z3712⟩,⟨(R u27 Z532 27),Z1811,(R Z2592 u122 122),Z3908⟩,⟨(R u21 (R u1 Z842 1) 21),Z2009,Z2849,(R Z4028 u20 20)⟩,⟨(R u85 Z1167 85),(R u60 Z2231 60),Z3204,Z4128⟩⟩,⟨⟨Z183,(R u37 (R u1 Z1666 1) 37),Z2409,Z3764⟩,⟨(R (R u76 Z615 76) u92 92),Z1857,Z2645,Z3952⟩,⟨(R Z934 u81 81),(R u120 Z2056 120),(R u57 Z2923 57),(R Z4049 u26 26)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2276,(R Z3261 u128 128),Z4158⟩⟩,⟨⟨(R Z352 u69 69),Z1749,Z2432,Z3833⟩,⟨Z678,(R u101 Z1901 101),(R u120 Z2692 120),Z3972⟩,⟨(R Z1037 u92 92),Z2139,(R u121 Z2944 121),Z4082⟩,⟨(R u21 Z1449 21),Z2335,Z3352,(R u21 Z1449 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
