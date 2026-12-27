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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552827412566) (lf 57349) (lf 57349)) (lf 103915996881045) (lf 104576584825608357357961242) (lf 3522847)) (node (lf 10035389090457605750792) (lf 140200686117039) (lf 12986944728738600517712) (lf 3506533)) (node (lf 10537361557) (lf 110514274869385) (lf 68726792429645) (lf 116558702215196)) (node (lf 792726454291169416) (lf 15101206733) (lf 8658034793) (lf 123157382692916))) (node (node (node (lf 10000343173) (lf 138553901154406) (lf 10000343173) (lf 10000343173)) (lf 4362510377) (lf 68725718556749) (lf 3359035)) (node (lf 14295408787) (lf 811075) (lf 13134550210374361710628) (lf 3391859)) (node (lf 12953313437) (lf 1925327) (lf 13503584176538449985582) (lf 109961766567966)) (node (lf 4094009381) (lf 12544200349672429617172) (lf 14020102025498287898684) (lf 12885778496))) (node (node (lf 11208417415) (lf 68723839311901) (lf 53332690034775) (lf 3293515)) (node (lf 5838659591) (lf 1630279) (lf 66527500755045) (lf 3506557)) (node (lf 811043) (lf 14832738501) (lf 129757943038128) (lf 13422362659)) (node (lf 11879702695) (lf 122060287959190) (lf 70927023841377) (lf 15436636262))) (node (node (lf 13490069641) (lf 9298023808194401632412) (lf 140202833862875) (lf 3391835)) (node (lf 32437673631771) (lf 127008023044231) (lf 128108608430249) (lf 116557896908816)) (node (lf 1026919682631073957) (lf 14966972615) (lf 2072789) (lf 116559507521576)) (node (lf 11879702673) (lf 14564384981) (lf 3350935) (lf 136352864600136)))) (node (node (node (node (lf 1106053) (lf 15033262176) (lf 1106053) (lf 1106053)) (lf 516147) (lf 1810525) (lf 3326245)) (node (lf 10403094675) (lf 864796144299262110) (lf 12987084341976316444752) (lf 3424615)) (node (lf 52228882915351) (lf 7969930299079227113608) (lf 16980484325) (lf 126454307012636)) (node (lf 1044931881915941000) (lf 8265082710607389065360) (lf 8389615707) (lf 15772057652))) (node (node (node (lf 13221798021) (lf 16912449643) (lf 13221798021) (lf 13221798021)) (lf 1531963) (lf 139103322218715) (lf 3522881)) (node (lf 14295474325) (lf 46734412161093) (lf 61029942616135) (lf 3408249)) (node (lf 1843359) (lf 1679437) (lf 17114718383) (lf 125354929586206)) (node (lf 11879686309) (lf 990910679573102740) (lf 115457138711704186634747966) (lf 139650862661696))) (node (node (lf 1122313) (lf 106115557187765) (lf 69825498701911) (lf 3375445)) (node (lf 963857191810515078) (lf 47833655336967) (lf 66527500754985) (lf 3408255)) (node (lf 55528894341157) (lf 14832738445) (lf 974899) (lf 15301640227)) (node (lf 11745419407) (lf 53332287348821) (lf 70927023611969) (lf 16644595832))) (node (node (lf 24740957921293) (lf 4362592303) (lf 140202833862815) (lf 3408225)) (node (lf 102814874558611) (lf 1646665) (lf 136904835899593) (lf 15771762704)) (node (lf 6912548903) (lf 16040714383) (lf 1745077) (lf 126455112319016)) (node (lf 11879686289) (lf 136903762043081) (lf 3383707) (lf 123159530176596)))) (node (node (node (node (lf 1597575) (lf 139653010145376) (lf 1597575) (lf 1597575)) (lf 4228276247) (lf 68725718605909) (lf 3326251)) (node (lf 29139004465171) (lf 12953575613) (lf 6913040483) (lf 3178861)) (node (lf 10551960982613777367054) (lf 8560262142083443753096) (lf 16980484269) (lf 138548935098396)) (node (lf 1532077) (lf 6107619411) (lf 2072701) (lf 12885450816))) (node (node (node (lf 4764917767) (lf 138555109113976) (lf 4764917767) (lf 4764917767)) (lf 12685107355) (lf 139103322218701) (lf 3375433)) (node (lf 117110136283269) (lf 55531042086981) (lf 128108608413863) (lf 3506553)) (node (lf 1843357) (lf 6241755205) (lf 16040927441) (lf 136350046027806)) (node (lf 8707709976289488437388) (lf 103367511432038939215151126) (lf 115457101795695841518534718) (lf 14228676692))) (node (node (lf 9740205152082650513412) (lf 106115557138605) (lf 69825498701855) (lf 3490133)) (node (lf 14563860617) (lf 98530627489893313900199942) (lf 57731139051561) (lf 3539327)) (node (lf 95119098552453) (lf 6375989319) (lf 811059) (lf 16643981347)) (node (lf 8781505959783715618958) (lf 66526963769431) (lf 70926620958785) (lf 17047249022))) (node (node (lf 112710479093893) (lf 69823350956063) (lf 122609976598687) (lf 3514795)) (node (lf 981886983952629915) (lf 57729796874311) (lf 136904835670185) (lf 86871887822876)) (node (lf 127005338443943) (lf 53331750395921) (lf 991351) (lf 138549740404776)) (node (lf 483379) (lf 15101272277) (lf 3522833) (lf 136353669906516)))) (node (node (node (node (lf 1409359877) (lf 138553766936676) (lf 1409359877) (lf 1409359877)) (lf 991285) (lf 53332555767837) (lf 3473717)) (node (lf 46732801187861) (lf 1597507) (lf 59930162520101) (lf 3309935)) (node (lf 122606218076311) (lf 1794253) (lf 69826438291535) (lf 98966650126366)) (node (lf 1417261) (lf 12544200349672429731908) (lf 14020102025499227553884) (lf 117660629778496))) (node (node (lf 13355786375) (lf 68723839311931) (lf 9298167940976811344028) (lf 3490121)) (node (lf 5838659603) (lf 125908377215173) (lf 127558852591782) (lf 3375485)) (node (lf 1008911880251736208) (lf 7315496973) (lf 130857723297968) (lf 12080021539)) (node (lf 7449485359) (lf 122610110881991) (lf 17114579134) (lf 15033983072))) (node (node (lf 9731907717) (lf 139101174472861) (lf 52232641437727) (lf 3424599)) (node (lf 1777801) (lf 118210990497927) (lf 15638257865) (lf 92368640737296)) (node (lf 125905424130181) (lf 7449731087) (lf 2040037) (lf 105564391079976)) (node (lf 11215841098488869093392) (lf 66526426865737) (lf 3227907) (lf 125357748158536))) (node (node (lf 43432789811215) (lf 8523341871) (lf 1843297) (lf 3375461)) (node (lf 33537051025429) (lf 99135164195684672269221896) (lf 1007723) (lf 105563585773596)) (node (lf 1384489) (lf 15101206735) (lf 7986798679) (lf 13087703092)) (node (lf 29140480991253) (lf 15101272265) (lf 3490077) (lf 125358687682646))))) (node (node (node (node (node (lf 155655) (lf 139652339056726) (lf 155655) (lf 155655)) (lf 12685058213) (lf 14967087323) (lf 3195173)) (node (lf 7674638247921714299016) (lf 140200686117023) (lf 12987084341976450695256) (lf 3539301)) (node (lf 12684861595) (lf 128106595147913) (lf 68726792429613) (lf 117658213859356)) (node (lf 1044931881915957412) (lf 14027432081) (lf 13872528070710259417176) (lf 125356405981236))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 8120705077) (lf 51132995575837) (lf 3178813)) (node (lf 117110136283283) (lf 1614019) (lf 13134568226422339960868) (lf 3506547)) (node (lf 15100797085) (lf 1794243) (lf 17114718439) (lf 116558836432926)) (node (lf 7315234853) (lf 14832804037) (lf 139104060407996) (lf 15772155968))) (node (node (lf 13355901063) (lf 68723570810909) (lf 69825498701915) (lf 3342667)) (node (lf 14429642899) (lf 47834058006599) (lf 57731273498697) (lf 3539325)) (node (lf 1351717) (lf 15906480325) (lf 1007735) (lf 14227767331)) (node (lf 12819243183) (lf 118761685827734) (lf 70927023841345) (lf 1925187))) (node (node (lf 13490266249) (lf 9298010295745849426076) (lf 123710025162959) (lf 3490139)) (node (lf 50029859676187) (lf 7896134315035445444742) (lf 16712016101) (lf 117657408552976)) (node (lf 1026915284316102788) (lf 16040714439) (lf 2072757) (lf 117659019165736)) (node (lf 106114751766697) (lf 123709622509769) (lf 3416479) (lf 138551887888456)))) (node (node (node (node (lf 1204357) (lf 15772418144) (lf 1204357) (lf 1204357)) (lf 516135) (lf 53332555817045) (lf 3162411)) (node (lf 10403111059) (lf 1144019321196232862) (lf 123709890961617) (lf 3457383)) (node (lf 52231030431771) (lf 8560226109437932765320) (lf 15906676941) (lf 10469859356)) (node (lf 385059) (lf 5839167571) (lf 8389615675) (lf 136351522422836))) (node (node (node (lf 7231862348606289805445) (lf 16913358972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228358203) (lf 139103053766869) (lf 3547567)) (node (lf 12147925125) (lf 55530505183301) (lf 108203214782563847118798918) (lf 3424633)) (node (lf 12953313425) (lf 5436448837) (lf 140203773452495) (lf 126454441230366)) (node (lf 15906250925) (lf 1761367) (lf 115457138711704186634616894) (lf 13422362691))) (node (node (lf 40133315338247) (lf 139101174472891) (lf 53332690001951) (lf 3391829)) (node (lf 10134659209) (lf 56629748359175) (lf 57731273269289) (lf 3441023)) (node (lf 55528894275589) (lf 5436465223) (lf 1007715) (lf 15435874339)) (node (lf 16040452263) (lf 48934106603593) (lf 70926889590881) (lf 16912449603))) (node (node (lf 42333143965709) (lf 4362592287) (lf 140202699612375) (lf 3440993)) (node (lf 120409073885339) (lf 44535120453701) (lf 16712016073) (lf 136349106503696)) (node (lf 6912598055) (lf 1712209) (lf 8523817079) (lf 11275165736)) (node (lf 12953460905) (lf 14564384969) (lf 3522823) (lf 125358553464916)))) (node (node (node (node (lf 1597587) (lf 126459138850916) (lf 1597587) (lf 1597587)) (lf 11437512784544167936022) (lf 51133398294557) (lf 3309873)) (node (lf 46731190509587) (lf 12953575601) (lf 106993846205060452603936802) (lf 3342701)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 15906480301) (lf 139648446742556)) (node (lf 1532079) (lf 102157552558725185994768402) (lf 70926889607277) (lf 13087801408))) (node (node (node (lf 79187223900077411688054791) (lf 139654620758136) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12819325083) (lf 139103053717709) (lf 3408201)) (node (lf 7822230220957683957892) (lf 55531042021381) (lf 131407143297191) (lf 3539321)) (node (lf 15101075613) (lf 7315497029) (lf 16040927409) (lf 138549069316126)) (node (lf 1433647) (lf 103367511405016791359471638) (lf 140203773386943) (lf 14362001475))) (node (node (lf 11342520455) (lf 106115557138589) (lf 69825364451415) (lf 3539285)) (node (lf 1220745) (lf 98531217821735768159698950) (lf 66527500509225) (lf 85771570872336)) (node (lf 125905692598437) (lf 7449731143) (lf 679987) (lf 16912449571)) (node (lf 1450033) (lf 66526426882121) (lf 3162371) (lf 116561655005256))) (node (node (lf 918828892453732493) (lf 8523341883) (lf 140202699579551) (lf 3539297)) (node (lf 981886983818403986) (lf 57729796874309) (lf 893035) (lf 10469269532)) (node (lf 127004935774343) (lf 53331750363153) (lf 8523800679) (lf 139649252048936)) (node (lf 417811) (lf 14564368585) (lf 3178773) (lf 138552693194836)))) (node (node (node (node (lf 2483134469) (lf 139653278580836) (lf 2483134469) (lf 2483134469)) (lf 532521) (lf 68725987057741) (lf 3506485)) (node (lf 46732801122309) (lf 565315) (lf 59930430971973) (lf 3342703)) (node (lf 122606218043535) (lf 1925325) (lf 69826438291503) (lf 105563719991326)) (node (lf 3288703013) (lf 12544200349672429731860) (lf 14020102025499227553852) (lf 123158187999296))) (node (node (lf 10134610055) (lf 68723570860085) (lf 9298167940976811278492) (lf 3162443)) (node (lf 2080563207) (lf 117111478853765) (lf 1071984270166769830) (lf 3391869)) (node (lf 303139) (lf 14027432133) (lf 1071986469257216176) (lf 12885426211)) (node (lf 7449468967) (lf 122609976533143) (lf 140203706269886) (lf 15301640259))) (node (node (lf 11342520453) (lf 103915996946589) (lf 69825364418591) (lf 3473751)) (node (lf 118757323341960) (lf 127007083520135) (lf 15638257833) (lf 98965710602256)) (node (lf 99517413499013) (lf 14027448519) (lf 2040021) (lf 11274838056)) (node (lf 106114751783081) (lf 66526963769417) (lf 3252619) (lf 126457259802696))) (node (node (lf 927837191354318991) (lf 8523341855) (lf 53332690051153) (lf 3391845)) (node (lf 10478164998020038606868) (lf 99135754527523827993837576) (lf 1941739) (lf 10469531676)) (node (lf 22542605918217) (lf 123709085556937) (lf 974951) (lf 109963242962996)) (node (lf 4094074917) (lf 16711950553) (lf 3522845) (lf 126458199326806))))) (node (node (node (node (node (lf 286727) (lf 125359358771296) (lf 286727) (lf 286727)) (lf 12148056213) (lf 14967070875) (lf 3227941)) (node (lf 1204243) (lf 140200551866527) (lf 12987084341976450695248) (lf 3359079)) (node (lf 1302559) (lf 119310502109321) (lf 13429720636300764741676) (lf 123155772080156)) (node (lf 1044928033423917192) (lf 15101206729) (lf 16712007896) (lf 126455917625396))) (node (node (node (lf 13221568645) (lf 16643981419) (lf 13221568645) (lf 13221568645)) (lf 8120606761) (lf 68725718556701) (lf 3350935)) (node (lf 10537312389) (lf 1630403) (lf 1062977070777794724) (lf 3252619)) (node (lf 1302673) (lf 1925339) (lf 16040911023) (lf 117658348077086)) (node (lf 7315365933) (lf 121510330671253) (lf 2089087) (lf 136352327729216))) (node (node (lf 13356032135) (lf 68723570745373) (lf 53332690034719) (lf 3178833)) (node (lf 14429708439) (lf 56630151028807) (lf 57731273498665) (lf 3359103)) (node (lf 55528894308389) (lf 13758931085) (lf 974947) (lf 14362001443)) (node (lf 16040468655) (lf 122060220711062) (lf 70927023808609) (lf 1925315))) (node (node (lf 1155085) (lf 1564735) (lf 140202833862871) (lf 3318163)) (node (lf 102815008792731) (lf 8486430125394151096454) (lf 15638241481) (lf 123154966773776)) (node (lf 1026919682631049348) (lf 16040845519) (lf 1876181) (lf 123156577386536)) (node (lf 11879686313) (lf 136904298930391) (lf 3514795) (lf 139651399532616)))) (node (node (node (node (lf 1597573) (lf 136354475212896) (lf 1597573) (lf 1597573)) (lf 516119) (lf 68725987057755) (lf 3244331)) (node (lf 84672462880915) (lf 1581121) (lf 15101305041) (lf 3506535)) (node (lf 10551960982613777399830) (lf 8560262138234951729288) (lf 15906676909) (lf 15771861020)) (node (lf 10994736881380318609442) (lf 6107603027) (lf 8523833435) (lf 138550545711156))) (node (node (node (lf 1105927) (lf 17046683755) (lf 1105927) (lf 1105927)) (lf 94905178124558541550665754) (lf 139103053766813) (lf 3211591)) (node (lf 14295408773) (lf 55531042054213) (lf 108203214782563847118798886) (lf 3449251)) (node (lf 1286289) (lf 6241787981) (lf 140203773452463) (lf 10604077086)) (node (lf 12684992677) (lf 103367511432038939215151174) (lf 115457138711704186097745982) (lf 13423370312))) (node (node (lf 40134926016521) (lf 103916399665309) (lf 69825498701903) (lf 3424597)) (node (lf 1237129) (lf 56630687948871) (lf 66527500738633) (lf 3473791)) (node (lf 88253503491431971867082756) (lf 6376005711) (lf 1007699) (lf 876579)) (node (lf 12819226767) (lf 66526426882133) (lf 70926889590849) (lf 16913031292))) (node (node (lf 9887797121270329483268) (lf 8523358271) (lf 140202699612319) (lf 3473761)) (node (lf 837756402579759250) (lf 48933166964805) (lf 16712016041) (lf 138548129792016)) (node (lf 6912532487) (lf 53331750412361) (lf 8121147495) (lf 15771959336)) (node (lf 11879653521) (lf 16711885015) (lf 3211529) (lf 126458065109076)))) (node (node (node (node (lf 106662426886276) (lf 15301697636) (lf 106662426886276) (lf 106662426886276)) (lf 532533) (lf 53332555767885) (lf 3375413)) (node (lf 46732801122323) (lf 12953559217) (lf 1876069) (lf 3211631)) (node (lf 14966579355) (lf 1695949) (lf 9298226494919463764140) (lf 10603487262)) (node (lf 1925307) (lf 1744981) (lf 68727732019293) (lf 109964048269376))) (node (node (node (lf 10134560903) (lf 139654889193596) (lf 10134560903) (lf 10134560903)) (lf 104466222637210) (lf 139103053652125) (lf 3424585)) (node (lf 1237015) (lf 117111747322053) (lf 130857454854342) (lf 3187075)) (node (lf 1581201) (lf 5167947789) (lf 16040730801) (lf 139648580960286)) (node (lf 3288719399) (lf 103367511432038939215052822) (lf 17114710238) (lf 14362894422))) (node (node (lf 13490004103) (lf 139101174472885) (lf 52232909938719) (lf 3359063)) (node (lf 1777813) (lf 118211393167559) (lf 15638257893) (lf 86871082516496)) (node (lf 99517145063557) (lf 5302181903) (lf 13651140118577370775602) (lf 17046683683)) (node (lf 35737416622097) (lf 53332287332425) (lf 3187075) (lf 117661166649416))) (node (node (lf 17043571204103) (lf 69823216705567) (lf 8265145767599913156766) (lf 3228003)) (node (lf 981886983952621714) (lf 48933166948361) (lf 909419) (lf 92369446043676)) (node (lf 95668787273862) (lf 12396576851988690042896) (lf 8523800663) (lf 105565196386356)) (node (lf 1482805) (lf 16711885013) (lf 3227925) (lf 139652204838996)))) (node (node (node (node (lf 2483200005) (lf 15435915366) (lf 2483200005) (lf 2483200005)) (lf 991297) (lf 53332555702301) (lf 3522869)) (node (lf 10182836931262867980292) (lf 581699) (lf 13134568226422340206660) (lf 3482023)) (node (lf 122608365592719) (lf 1695939) (lf 69826438094895) (lf 10603749406)) (node (lf 4094042157) (lf 12544182333624451366932) (lf 14020102025499227422780) (lf 125357211287616))) (node (node (lf 11208351879) (lf 68723570860061) (lf 9298167940976408625308) (lf 3195211)) (node (lf 47830836371463) (lf 117111747289221) (lf 130857387475110) (lf 3416479)) (node (lf 319523) (lf 14832771277) (lf 130857723101360) (lf 548899)) (node (lf 7449600047) (lf 122060287959238) (lf 140203706269886) (lf 15302418532))) (node (node (lf 13490004101) (lf 139100905971869) (lf 69825364353055) (lf 3490135)) (node (lf 1269787) (lf 127008023109831) (lf 136904835915977) (lf 9664225296)) (node (lf 125906229502117) (lf 14966989007) (lf 2039989) (lf 13087604776)) (node (lf 11879702697) (lf 119311441764553) (lf 3293443) (lf 13422649416))) (node (node (lf 927837191354310790) (lf 69823216607263) (lf 70925010329681) (lf 3424613)) (node (lf 10478164998020038606860) (lf 99135754527527676485877768) (lf 1958123) (lf 13087506460)) (node (lf 2751766537) (lf 14027432137) (lf 974935) (lf 116560312827956)) (node (lf 33538661720085) (lf 16711885001) (lf 3359007) (lf 15772336214))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126458870415456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 103366241058964) (lf 122060556427418) (lf 3309861)) (node (lf 1812111379) (lf 140200551768223) (lf 12987084341976450662480) (lf 3408231)) (node (lf 34636696870935) (lf 8560262142083443769540) (lf 13429788191944845393964) (lf 125354795368476)) (node (lf 1044931881915957384) (lf 14027399313) (lf 8523849851) (lf 12080472116))) (node (node (node (lf 13221666949) (lf 16644923512) (lf 13221666949) (lf 13221666949)) (lf 8120705065) (lf 123709890978005) (lf 3408193)) (node (lf 12147990677) (lf 1613893) (lf 1892455) (lf 3375481)) (node (lf 1581215) (lf 1053962173398220994) (lf 17114718415) (lf 123155906297886)) (node (lf 7315234829) (lf 14832803989) (lf 115457138711704186634747998) (lf 138551351017536))) (node (node (lf 7305658333200028598407) (lf 95507501207548606221221916) (lf 53332690001999) (lf 3342675)) (node (lf 14429642887) (lf 56630687899719) (lf 66527500755017) (lf 3383707)) (node (lf 55528088969221) (lf 15906611405) (lf 974931) (lf 15033172003)) (node (lf 12819226791) (lf 1777753) (lf 70927023808577) (lf 16643981379))) (node (node (lf 15944059559941) (lf 4362592315) (lf 140202833862863) (lf 3375457)) (node (lf 120407194837147) (lf 8486466157489704943750) (lf 15638241449) (lf 125353990062096)) (node (lf 1368103) (lf 14966972559) (lf 1876149) (lf 125355600674856)) (node (lf 12953460909) (lf 15101272279) (lf 3547567) (lf 117661971955796)))) (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 319511) (lf 53332555816989) (lf 3309867)) (node (lf 1220629) (lf 11806492703664705601584) (lf 1013431976714764496) (lf 3539303)) (node (lf 10551960982613777399822) (lf 8560262142083443769480) (lf 16980484301) (lf 136349911810076)) (node (lf 1433773) (lf 5704933395) (lf 8523833403) (lf 139650057355316))) (node (node (node (lf 4764803079) (lf 17047576702) (lf 4764803079) (lf 4764803079)) (lf 12819341499) (lf 123709890928845) (lf 3227975)) (node (lf 14295670933) (lf 46734143692805) (lf 108203214755541699262988326) (lf 3473785)) (node (lf 1581213) (lf 7315529805) (lf 140203773255855) (lf 15771877406)) (node (lf 15906218149) (lf 103366625961301253300994070) (lf 115457138711701987074490430) (lf 14227767363))) (node (node (lf 9740061023700435124228) (lf 139100906021021) (lf 53332689936415) (lf 3473749)) (node (lf 1777815) (lf 56630687883271) (lf 66527500738601) (lf 3506559)) (node (lf 99517413531813) (lf 7449747535) (lf 811091) (lf 1925155)) (node (lf 16040452239) (lf 53332287348809) (lf 70926889394241) (lf 17046683715))) (node (node (lf 112709673787525) (lf 69823350956079) (lf 140202699579599) (lf 3490145)) (node (lf 981871590655615122) (lf 57729259987013) (lf 15638012073) (lf 139647641436176)) (node (lf 96218610196615) (lf 53331750395977) (lf 8121147479) (lf 136350717116456)) (node (lf 434227) (lf 123709622493385) (lf 3178765) (lf 15772319828)))) (node (node (node (node (lf 1089541) (lf 136354743648356) (lf 1089541) (lf 1089541)) (lf 434217) (lf 68725987057749) (lf 3424565)) (node (lf 46731190509573) (lf 106115624304816) (lf 59930162520133) (lf 3244399)) (node (lf 105014032031895) (lf 1679555) (lf 1957999) (lf 92369580261406)) (node (lf 128655344124076) (lf 51132995510293) (lf 70926889492573) (lf 116561118134336))) (node (node (lf 11208302727) (lf 1548349) (lf 8265136760400524181660) (lf 3457353)) (node (lf 2080563219) (lf 112713432342661) (lf 130857454854310) (lf 3219847)) (node (lf 1843393) (lf 7315628109) (lf 130857723298000) (lf 11274616867)) (node (lf 4228259887) (lf 103367511432038389123694614) (lf 17114710206) (lf 15033172035))) (node (node (lf 110512261111943) (lf 139101174472877) (lf 69825364451359) (lf 3408215)) (node (lf 14563844233) (lf 127008023060679) (lf 16712016103) (lf 9663963152)) (node (lf 125906229469349) (lf 7449862223) (lf 2072825) (lf 98967321215016)) (node (lf 35737416605713) (lf 66526963769429) (lf 3195139) (lf 123158724870216))) (node (node (lf 25840603766799) (lf 4228243487) (lf 9371954918371161129118) (lf 3342691)) (node (lf 1286173) (lf 99135754527527676485877828) (lf 876643) (lf 98966515908636)) (node (lf 126455515504774) (lf 14027448521) (lf 1040503) (lf 12080144436)) (node (lf 33538661834773) (lf 136904298930377) (lf 3440925) (lf 123159664394326)))) (node (node (node (node (lf 4630683653) (lf 136354877866086) (lf 4630683653) (lf 4630683653)) (lf 991273) (lf 68725987057693) (lf 3522871)) (node (lf 12147925139) (lf 680003) (lf 13134568226422340206628) (lf 3359091)) (node (lf 1302685) (lf 1794255) (lf 13503516619794991923246) (lf 13087522846)) (node (lf 7315267629) (lf 12544200348022960848916) (lf 14020088513050138345532) (lf 126456722931776))) (node (node (lf 13355835527) (lf 68723839311917) (lf 1826911) (lf 3244363)) (node (lf 5838725143) (lf 8412670172895966150788) (lf 1908841) (lf 3441021)) (node (lf 417827) (lf 15906513101) (lf 130857454665904) (lf 1597475)) (node (lf 7449468943) (lf 999917878962077846) (lf 70927023841401) (lf 15435874371))) (node (node (lf 11342585993) (lf 139100905906333) (lf 123710025195735) (lf 3539287)) (node (lf 17044376608787) (lf 127007486173319) (lf 136904835915945) (lf 13087408144)) (node (lf 125906229436549) (lf 16040730831) (lf 2072805) (lf 109962437656616)) (node (lf 12953460911) (lf 136903762043093) (lf 3326211) (lf 15772221512))) (node (node (lf 10035389090457605750796) (lf 140200686117051) (lf 106390194929471084095537232) (lf 3457381)) (node (lf 10478164998020038557708) (lf 99135754527527676485861384) (lf 1941613) (lf 109961632350236)) (node (lf 97318121824393) (lf 114912724066449) (lf 2039929) (lf 117659824472116)) (node (lf 11363464594523139899412) (lf 1794139) (lf 3440927) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20de1ed83d70fa5 0x20e616383cf0759 0x20ee3cc83d10f35 0x20f63f383d10fd1) (w 0x20f41eb83cd0fed 0x20fe2c385aa907b 0xec2420c57704f6 0x15341cc48438716)) (q (w 0xa040cb48458b32 0x15342d5484784fe 0x138418548498a8e 0x213635e867a9097) (w 0xebe1da8547075d 0x19521dac46f0779 0x1704420484f8d8e 0x1af435d485188a2))) (q (q (w 0x166442ac66910a7 0x140420d88578906 0x40404480ec90b3 0x15242a983b090b7) (w 0xe2c1e5839a90bb 0x218606283c090bf 0x1ae4431c6c70d89 0x116c2ce85ab10cb)) (q (w 0xeca433c5870aea 0x15f41e58869817e 0xb541df486b8716 0x14243c1486d88c6) (w 0x158c418486f8f1a 0x12aa439c55d10e3 0xff43e948758922 0xfec3eb487787ea)))) (q (q (q (w 0xfe43f0487987fa 0x1df243cc879101a 0x1a9a43dc77b07e6 0x192243ec6c50d8e) (w 0x17da43fc6550d8e 0x18f2440c6170d5a 0x49c39348838d6e 0xe142474885826e)) (q (w 0x22263638666910f 0x21fc1ce46c58d8a 0x17a434f85549117 0x17441e884868d3f) (w 0x223e1438196911b 0x1fda30bc6ad0c2d 0x1f52448c7d707d6 0x224644883e707f2))) (q (q (w 0x1c6a449c8850f35 0x224c09b88958252 0x225e16c80469127 0x2266345869d0cb5) (w 0x161244dc5230b6d 0x153c250489d89e2 0x228635e864a913f 0x222432a48a38cd2)) (q (w 0x7fa452c4811113 0x19ba440c0ff1102 0xb5c1e1466f8ce2 0x1936356864c914f) (w 0x22a607f839f0bee 0x1202455c54d0b4d 0x22b61eb83a11146 0x22be3ca83f90f35))))) (q (q (q (q (w 0x1bc2458c26d0b55 0x13ac2c248b3825e 0x1bdc0578700916b 0x22e60f18196916f) (w 0x22ee3bd83fd0f15 0x1dea45ec2b50751 0x1e3245fc7d3015e 0x230e2ae88c18aae)) (q (w 0x23163c580af0fe1 0x1fc22f2c5e50bf1 0x1df22fcc5570ac2 0x23262b188c78ac2) (w 0xc4c30786650c81 0x155c3c548cb831a 0x15743bd48cd8ac6 0x7ac14b48cf8fc2))) (q (q (w 0x234e16c801491a3 0x184246ac5290a71 0x612308c18d0bc2 0x15d441948d7808a) (w 0x2186239886091b3 0x236e24286c51081 0x22dc05380a90ef9 0xc3419d830e8153)) (q (w 0x1f263e480148677 0x10d621a850f0b45 0x22de1f583fd0ffd 0x22dc3f083ed0fa9) (w 0x19fc34e864e916f 0x122246ec4a1073a 0x101423b48df9146 0x7fc2a9839e91c3)))) (q (q (q (w 0x237e46f83a091c7 0x1dd2472c6710ca1 0x234a473c781026e 0x4dc3cc48d3854a) (w 0x7ac0c448e98fee 0x4c4097879a91d7 0x23be35686aa91db 0x1a12478c8a10d51)) (q (w 0x23ce33c86858d8e 0x63247ac58d0b55 0x5cc0c3460f8c1e 0xd0c29b48f789c2) (w 0x23ee478858291f3 0x78e0f1814f0311 0x5247ec1e50a81 0x107c07f471f8e3e))) (q (q (w 0x24060d7853891ff 0x13bc481c1eb030d 0x241e35686be920b 0x1df2484c41f0b39) (w 0x1672485c77b07aa 0xf543b0490d8a86 0x12c42c2490f8ebe 0xf1c2c24911878e)) (q (w 0x24561be83109227 0x220c34a4917856a 0x246628f88838626 0x1b2c48dc6ad0cb1) (w 0x18d63568634923b 0x121c17e891f8cd6 0x248635285d885fb 0x18fa491c0070c1a)))))) (q (q (q (q (q (w 0x248618980071242 0x24962f186bb0b39 0x1224493c8550b39 0x24ae22483ac9253) (w 0x1af4319492d8aea 0x97c0cb492f8c96 0x1b142d5424f849e 0x9c4228848704bf)) (q (w 0x177e2f085de9263 0xc4c2f786b50c75 0xe642a7849c8bc3 0x17be2f1864b0cf6) (w 0x1144367866f08fd 0x19c432e467b90a2 0x17a433384829267 0x15d42f4c3ad0caa))) (q (q (w 0x24de20b838b126b 0x24e620c80990735 0x122249dc4ff0a71 0x1344250485590aa) (w 0xee42c2493d828a 0xab43ca43b98b6a 0x15f41d6493f8f3a 0x249c24149418716)) (q (w 0x14fc0d58536924f 0x14fa4a1c5370a2a 0x19c431c494586b6 0x251e15683988c73) (w 0x1afa4a4c36b0911 0x25361d0894b8c9a 0x253e2ce854d0735 0x17662ed85d9000d)))) (q (q (q (w 0x176e1d0892f05f1 0x15d41cd887f1255 0x70414b492b8716 0xe2429b4951838e) (w 0x14fc19f851492a7 0xab43c149558a72 0x184434d49578ef6 0x256e1b986da92b3)) (q (w 0x187230fc5e70c3d 0xabc3ec45e78bce 0x248c0c6461d8566 0x257648f84889247) (w 0xe6a306c60d0319 0x18fc189495f9296 0x258612481968c7f 0x258e2508143040d))) (q (q (w 0x93612d824d032d 0xe6412dc54d0b39 0x178e2f1864b0d76 0xbda325c54f12c5) (w 0x1a7431b46bb8c72 0x258e20a83988c6f 0x174e2ea85d3000d 0x24da2eac4190905)) (q (w 0x11b42de49378892 0x24d6224893488db 0x121a4b2c38b1259 0x16f24b3c3af1112) (w 0x4bc3d34969850a 0x192449c82150e22 0xe2c4b286550d8e 0xb8c1fe858492d7))))) (q (q (q (q (w 0x25ac41a85b506c2 0x11415282c11002 0x230c48884b30962 0x24462ab855b0fe6) (w 0x24444b5c3ed0b09 0x90c49349118962 0x147c0a0895892db 0x7dc1a781bd0aaa)) (q (w 0x20fc27981a50476 0x16642ce847f0b4e 0x1ae433386cb0d46 0x197436386ad0ce2) (w 0x259449586550cb2 0x105c2c385750716 0xdbc23f423b8892 0x197605a83b28cb3))) (q (q (w 0x2582495c6570765 0x2fc391495984a2 0xc541ad894292c3 0xfb41fe82e30642) (w 0x11415285850ab2 0x24442c884b30962 0x25be1fd85849223 0xd8417149719022)) (q (w 0x16141dc83fd0b6a 0x24440228971054a 0xe621dcc4b10966 0x12c615685a11296) (w 0x16aa4b8c6c70cf1 0x14e24b9c45b04e2 0x1f219fc53f067e 0xfdc45a41c98392)))) (q (q (q (w 0x25de212885e92eb 0x232a4bcc4250735 0xc224bdc0e101c6 0x1b2a4bec3e3070a) (w 0x24bc17f497f8d5a 0x2606483867c925f 0x260e421887f0735 0x261612a882b12b1)) (q (w 0x257e212895f0b39 0x232a4c3c8990765 0xc424c4c5190a36 0x135c2c2498b870a) (w 0x263e43f83b2931b 0x15e416383cb10be 0x85c3ba485f8716 0x116c42049918aba))) (q (q (w 0x90c21288e29327 0x252c2cf48e38132 0x1ab433e4995873e 0x1a264bf86888cfb) (w 0x2642345c69d0d15 0x5a425746ad826e 0x264610b878e92ff 0x25ea4cbc2171185)) (q (w 0x1dc491499980ee 0x44407080df00ea 0x145c2da4923821a 0x128c4c0859e9337) (w 0x193c30c88e2933b 0x267e34e867e91c7 0x26324d0c0a7040d 0x186c0ff49a387f6))))))) (q (q (q (q (q (q (w 0x194449e86710aa2 0x26434e83990cfe 0x51415688e3084a 0x167448386aa8aa3) (w 0x161c2df86518b06 0x1a7642786a68cff 0xf4c1638583075e 0x21f643e85828d57)) (q (w 0xe2c2c1869d0761 0x39411a469d879a 0x241e48e884291c7 0x15ac2df887d107d) (w 0x840118206934b 0x23c6478839a8043 0x13243ed49a78b06 0x25c432a49a989a6))) (q (q (w 0xb1c15683b30942 0x241c4c946558922 0x241e2be80bf08b6 0x1a724b8c0390971) (w 0x148c2da469d8ade 0x7160e285b69327 0x25ea2efc5df000d 0x26ae07d80ff00d2)) (q (w 0x1e403b897b048a 0x17dc2ff8111021a 0x17fe02682fe8bef 0x26b62e1827110cd) (w 0x4dc4d7c21b0f49 0x26ce24884ac9363 0xf024dac2db061d 0x87c4d849b788ca)))) (q (q (q (w 0x2c00480c89363 0x1b3c49983b68193 0x26c410d86ac9373 0x90421289ac8d5b) (w 0x86c10f87a4935b 0x18a631586289363 0xb1c4ddc491095d 0x247648e83b0937b)) (q (w 0x16724dec5791379 0xa5a4dfc5870b86 0x136418749c192b2 0xf2c42149c3870a) (w 0x95c1258196938b 0x272604c8978938f 0x98e0c7819304c5 0xeb24c1c38b1305))) (q (q (w 0x18ac30049cb858e 0x85c10f878a8c03 0x273e2c385a8939b 0x270a46cc56f11b1) (w 0x161c4b949c385b6 0x1f8c12086fe92e7 0x223e44785b893a3 0x16e24e9c0bf0e65)) (q (w 0x20624eac197050a 0x7224ebc7e3055a 0xa9417341c9807a 0xb9615282e485cf) (w 0xafa171c2a505c5 0xf8c43642bf8546 0x145627d851490db 0x1412283c4f30a0d))))) (q (q (q (q (w 0xa7c1c9450589e6 0xb4614e82d08727 0x532169c29d05a5 0x13d4290414d8276) (w 0x147e27a851e8a43 0x23da249c4f70925 0xf244b248f780ae 0x26f626189bc92cb)) (q (w 0x22c241cc5791071 0x15d44b948b18aee 0x19fe2b5867e92e7 0x19ea49bc3c9126d) (w 0x1724498467b8b82 0x8ee1e4823a9263 0x2622355c5790d55 0x15e432a498989ea))) (q (q (w 0x17762ee80068cab 0xca003c5d7000d 0x182c0c640338bd6 0x8b6310822c831b) (w 0xc4a2ebc63b0625 0x190418945eb8c7a 0xc4e32183128c17 0x10021c9c6470725)) (q (w 0x198c20046218cc2 0x18ee33a84928803 0x1552249c6770925 0x1a8c2aa463d8d42) (w 0x17f636385fc8aab 0x1882116c6c70459 0x1af431e46218d7a 0x100633884008c7b)))) (q (q (q (w 0x17c22fdc62b0bf5 0x18ac01945f18c56 0x63635a818c8067 0x180a2ebc6b50bad) (w 0x1adc00346038d6e 0x17ae35b85ea800f 0x18122fac6a50be9 0x1a9431746058d4a)) (q (w 0x18be352863a8c57 0x182a2eec6650bb9 0x1894304460b8cca 0x18963e280148c13) (w 0x5218ec31d0029 0x1cfc00a42a38546 0xa6614c80148c77 0x52152c2a50029))) (q (q (w 0xc8c00a4317862e 0x19063ae80148647 0x52321c7bd0029 0x1ec400a46478f5a) (w 0x198e3c980148cc3 0x52332c7cd0029 0x1ed400a46718fa2 0x19de3e080148ceb)) (q (w 0x52350c7b90029 0x1b7c00a46a38ef2 0x5637e80148d4b 0xc9a009c013064d) (w 0x44193400d801a 0xc9e0a084928023 0x25ca249c1410c5d 0x172449b462f8b86)))))) (q (q (q (q (q (w 0x8ee2e0823a8d6b 0x1542355c4c70d55 0x130c32a45518486 0x1ade02a89c28cab) (w 0x3400880130f91 0x6a40b246bd904e 0x138447b81a9830a 0x13bc18746c782e6)) (q (w 0x148c29c46df870a 0xab43f246fd89b6 0x133440d473f9036 0x1334390475d8fca) (w 0x13343e947798e52 0x171c41a47938fd6 0xf3442147ad8b9a 0xf3448347b18ade))) (q (q (w 0x1dec26687828f6b 0x206426687e28f73 0xacc03388a88f7b 0x4344cc81108f83) (w 0x24823e2c11100f2 0xbfa3e6c38f071a 0x23c32547d192ba 0x228442683a10732)) (q (w 0x22a622188f48c97 0x120a47ac1691365 0x10fc2da4921888a 0x1b1424149378a2e) (w 0x25ce205839892bb 0x24824ccc4430905 0x11ac35e49218816 0x11cc14185b89387)))) (q (q (q (w 0x103e207899893b3 0x266613d84510b5d 0x198a4edc2d50769 0x277600680110026) (w 0x1d224efc2750b55 0x278609d8141093e 0x1662123c623048d 0x162c2ce462389f2)) (q (w 0x16a24f2c23d13c7 0xe620dbc1b70372 0x141a4f3c29f0536 0xcbc4f4c5d70d22) (w 0x27a24f5c4f3033e 0x175c32249e989e6 0xb5c1de437586ea 0x27b61ee83c08c8b))) (q (q (w 0x1682311c4f30c45 0x17ba0cec503033a 0x278a4f7c5010562 0x6d44d942398472) (w 0x267c35741b58372 0xd441ab84aa8d5f 0x954129871086af 0x27c6291853e93c7)) (q (w 0x169a4f9c4910939 0x20a24fac4f909ea 0xcdc24e49f78ac6 0x27e616b84b4866f) (w 0x26ea4fdc52309b2 0xa415149bb8ada 0x27fe29185bc93fb 0x12ea058c0b10cc9))))) (q (q (q (q (w 0x1e8c4ee44bb8a46 0xcac19785ee93bb 0x17442e587a69403 0x13cc27b849c9407) (w 0x281600982a489ef 0x19d2503c69b0a3d 0x1ff4009800d0022 0x282e29184b49413)) (q (w 0x1af41be82b50611 0xef41e1846b006a 0xe62506c2d913b6 0x150c2d64a0f871a) (w 0x15ec47a45ad8b5e 0x23d642385b88b5f 0x79c508c8470b6d 0x1364291833e9427))) (q (q (w 0x191250ac5231426 0x9e4307464587ba 0x28661b58480942f 0x136450dc2d7061d) (w 0xddc1be86bc943b 0x25764ae883e943f 0x288639984511069 0x1704511c587124d)) (q (w 0x187c3474a2588a2 0x1134221860a944f 0x25ce1c689728887 0x1c72514c5770b51) (w 0x120a515c7cf08e6 0x77c0cb4a2d883e 0x16d44174a2f83ce 0xdcc370482f89fa)))) (q (q (q (w 0x28ce33484809463 0x28d632582370bc5 0x281251bc84d0939 0x25fa502c2d505b2) (w 0x11c41de4a398af6 0xafc186447185aa 0x228c1d04a3b8676 0xc3c0128306947b)) (q (w 0x120c451839a804b 0x28fe01a83089147 0x169a520c5171365 0x169a362c4830d8a) (w 0xa142db4a438b0e 0x7860f481e1032e 0x16da0f4c5271285 0x78429f4a458a52))) (q (q (w 0xbdc1a8848683c3 0x29262918768948f 0x1282523c36d148d 0x140424e4a4b829a) (w 0x279c3d742ab8556 0x7940ee8196949b 0x121a29dc53b12d2 0x148c29d435786ae)) (q (w 0x140415888448a77 0x12aa422c8531142 0xd5c527c34f0696 0x14ee26d853a86af) (w 0x1482528c2c105ed 0xbdc3d54a538d2a 0x121a52ac29d0536 0x11ac1de4a57889e)))))))) (q (q (q (q (q (q (q (w 0x296e0d1814c94b3 0x297629184d90969 0x19462a3854d0ca1 0x19ac2a188ef0b05) (w 0x12da52fc483124e 0xee62d284b50772 0x10c1b083bb05c5 0x298e04580f494c3)) (q (w 0x10e621e83190871 0x1ac221ec44b0e2d 0x299e2418a658cde 0x14160c686910a09) (w 0x1d5a534c3d70ba9 0xec03e4a6b842a 0xe2c4d3403b86ce 0x8643ab407d879a))) (q (q (w 0x1ed62df87b4934f 0x29aa536c4c70b05 0x29be09b87590aba 0x23942c186c11219) (w 0x1dba486c8a10d52 0x1d645378a71843a 0x8743ac4a6f826e 0x152c2a7899494e7)) (q (w 0x1a04472839e932b 0x26542cf849d0a9a 0x29de1ec858294eb 0x1dba509c5231425) (w 0xdc4b84a798432 0x142e2858540806f 0x7fa320c00d0c81 0x22241d849718bce)))) (q (q (q (w 0x249436448898906 0x90c41f8587124b 0x14442d14a7b883e 0x29fe532858294fb) (w 0x249a53cc55b14f1 0x27241218a818a9a 0x105c24186691142 0x85409387589393)) (q (w 0x2a1609786f49507 0xec432b88a11272 0x2a0c38b80bf0896 0x1d8c1c583c90afa) (w 0x29e43b08a6f0eca 0x84a541c2150eb2 0x42408588cb02d6 0x15ec0f789c9148e))) (q (q (w 0x19a432786370c3e 0x3ec07180e11142 0x105c1d086530bf6 0xef2084c2430132) (w 0x42e21f847d14a2 0xdcc1b685e100d9 0x38c084810b0902 0x3ec155814b0292)) (q (w 0x267c33481ff11fe 0x22842f385fb0c6e 0x12441d086530c9e 0x1d7c4878769055a) (w 0x1d6c39b84eb09ae 0x12fc20b81ef0ed6 0x1d9c12187610132 0x49c38b41098ab2))))) (q (q (q (q (w 0x4bc37a81090217 0x2a0c2ab87710b0a 0x85410c87590ede 0x426537876514f2) (w 0x4bc3ac855d14e1 0xb9223ec1090eae 0x222247fc3c106c2 0x15743ab490f817e)) (q (w 0x138c2c249c98212 0x27264e48a70948f 0x172c528c5630ee1 0x2a0e2ae876f14f3) (w 0x6bc103885b080d 0x216e18c85150322 0x144c00980110c81 0x216c2da88f50a4e))) (q (q (w 0x1452320c1270eda 0x81c3b481af142a 0xab404784c10ebe 0x23bc1cc839b0b06) (w 0x19ac2a1854d1142 0x10fc53488570cd2 0xf5c20c876d0c82 0x145627f87670ee2)) (q (w 0x13042a1ca7f14d1 0x16e42b88769087e 0x1d9c1eb82971426 0x292429c46418eda) (w 0x26ca42dc4bf0982 0x27ec28b876902d6 0xdac3b188cb0a7a 0x24843af844b089e)))) (q (q (q (w 0x27941568a690912 0x211451a86850cde 0x1aa435386b110a6 0x6642b8885b0b06) (w 0x1c5c3208293108e 0x1cdc3b681270a2a 0xf5c20c876b0eb6 0x297a28ac7670ee2)) (q (w 0x16ec4aa843f097e 0x9440ef85290502 0x1db428a823712b2 0x29bc3b283d70832) (w 0x19063ab85158ee2 0x19023b5c0bf0f61 0x10e43b086f50ace 0x1d643b28a830ac6))) (q (q (w 0x11f408487571392 0x15c42c1464194de 0x1d7c26387688f63 0x2856228810a90b7) (w 0x158c38b88510ee1 0x29a43338863024e 0x29263b98a83142a 0x2922541c38b1111)) (q (w 0x27243ac87610c82 0x4243ab847d0dea 0x1dba23eca6f0eca 0x1d5c23e86418aba) (w 0x1534444447d8212 0x49c21e49c9924e 0x20e449b84aa887b 0xdcc2444a49858e)))))) (q (q (q (q (q (w 0x1d5c2b4847c950f 0x105c52841098212 0x1d9408483f30ec2 0x21542d0447d94de) (w 0x243e225890e90ab 0xe2c1e381270e2e 0x1d8c2b783f30ec2 0xff43b78a7907d6)) (q (w 0x11f453787650212 0x4241fe876f14e6 0x4241fe876f134e 0x10f621e876288fb) (w 0x1bd421c815d0a29 0x158c06a812f040e 0x63c3ab8a7912b2 0x1d843b788f50432))) (q (q (w 0x1d943b683e107da 0x1d9421e810914de 0x1dca21ec43f14de 0x29bc3b2843d142a) (w 0x145605f8982887b 0x2644c149a78132 0x1d8c3b080bf0832 0x8643b783ed07ea)) (q (w 0x4241e38a6f0eca 0x1c5c09786f5087a 0x107c33d4a15824e 0x28543ab82550ee2) (w 0x1bd408483c70aee 0xdcc0938717025e 0x11f43af81350db2 0x2352539ca6f0eca)))) (q (q (q (w 0x168452f84ff097e 0x2fc4e248d594f2 0xfb41fa87630ec2 0x1d861e388d50ede) (w 0x15f43b783ed0ec5 0x213c3b048d58ae2 0x1204334866710a6 0x9544ac8771083e)) (q (w 0x29cc3b98a150eae 0x1bd436c871706e6 0x4bc09a8127052a 0x29bc3b2876d046e) (w 0x10f423e875f078e 0x284237ac10911aa 0x1d9c3b4815d0a46 0x35426684c7040e))) (q (q (w 0x120c33588ef0b06 0x19041e3876d14f2 0x424537876511aa 0x1bd421e847d0ebe) (w 0xdcc09a86d8887b 0x1c5c33d8a508c83 0x29bc3b28641024e 0x42423e875f078e)) (q (w 0x2a1221ec43d0ee6 0x10f42b18771083e 0x1d5a21eca6f0eca 0x42446a843d142a) (w 0x42453887588213 0x12d448884b6887b 0x20e443f894688fb 0x1b6653385828c83))))) (q (q (q (q (w 0x10f237ac84f0761 0x10fc2dc443d8aba 0x1d6421e8a6a8e2f 0x15d441f41098212) (w 0x199c2a686f4887b 0x1bd62ba84871262 0xeba3b0c36b0a79 0x97c2414769858e)) (q (w 0x24460d189e891ab 0x24c61d788990955 0x23724e2c5751305 0x77c14b48dd855a) (w 0x284606e80fa83bf 0xe82344c6890b51 0x222250ac3d5055a 0x294620684410722))) (q (q (w 0x4324e7c265139d 0x1144368860104f6 0x15743bb4a6b90a2 0xb92538c21714df) (w 0xef42c284f109be 0x1d6c202831f07da 0x264c1724a7394e2 0x2a1620b89e694f3)) (q (w 0x13b43df897f0eb5 0xa8414e84bf09ae 0x26407d4a898d16 0xa0c37d87910482) (w 0x1f3c38e85b901ce 0x213c1d9892d017e 0x105c32986490bf6 0x1ddc3d783c9150a)))) (q (q (q (w 0x155c3e5855d0ab6 0x101406e829f053a 0x29ce53987b30afa 0x4dc3c882150eed) (w 0x29cc3db8a8b8aba 0x18bc22d89b894e7 0x15f414f829d017e 0x11242e485d48c5f)) (q (w 0x10944f345d58792 0x2a3629485ba9373 0x1dda547c0ab0531 0x2a4e2b18a918432) (w 0x273c14b4a958f96 0x255410187cf0a2e 0x18c0f1818911ea 0x160c25f84cd0f56))) (q (q (w 0x42443186a903d6 0x2a1432488a1043e 0x159c3d787bb07ae 0x16442b887c30ad2) (w 0x2222101ca910b96 0x80c54a49cf8896 0x15a43d74203880a 0x2a6609b87b6952f)) (q (w 0x80e53987c70406 0x21a614f829d10d1 0x80c54dc21d0f21 0x81a101ca730f8e) (w 0xf844304a7382ae 0x4c409480ee953b 0x21a443f89e6953f 0x26fa550c571079a))))))) (q (q (q (q (q (q (w 0x1abc2504aa38482 0x2a9610f875a8d5f 0x3ba553c12701e1 0x1f42554c12f024e) (w 0x15a45484aab86e6 0x2abe12c85a2955b 0x2ac606d808b1551 0x2ac2559c06301b5)) (q (w 0x10645264ab180c6 0x4bc3db86fb07ae 0x25fa526c7af026e 0x1eaa4bfc2a1053a) (w 0x158c3e54ab59562 0x2a3a55cc5cb156f 0x2ae454c4a8f8112 0xf1c1ec8ab49533))) (q (q (w 0x8c41298aa6956b 0x1c7420b8aa0954f 0xfe409387b30f6e 0x160a558cab107d6) (w 0x2ac43d584cd0d5e 0xa6c55382070286 0x1ebc55a85710542 0x2a3c2b387bb0ad2)) (q (w 0x8643bb8a99156e 0x2a6c101821f0212 0x2a3e11880f08d5f 0x1eaa54cca890c9d) (w 0x155c3e34aa789d6 0xb541e14ab18d5e 0xf041b083c2956b 0x1abc2ad87c6956f)))) (q (q (q (w 0x15ec265897e9573 0x2af61b185b49577 0x29ba55fc46f078a 0x1924560c69f03de) (w 0xa8414f83d5150a 0x2afc3e785870aee 0x1eac1f48ab4957f 0x29ac3e74ab5957e)) (q (w 0xfa423889db0e3a 0x1f1c55887cb01ba 0x1c72238c0b50d5e 0xef43e7811910a2) (w 0x161c5604119876a 0xed6150829f0aee 0x276e35783ed0f8d 0x218407a82330b79))) (q (q (w 0x1f3a2dec08b0406 0x29841b185bd076a 0x192443189db0232 0x11c43d583d5150a) (w 0x2ae43d787b7156a 0x1abc3e38ab10f96 0xed43e541198f66 0xfa453c43b58c92)) (q (w 0x2752238c3c1078a 0x1f0c07981910326 0x16f63e1888e81e7 0x1eac3ad837d11f9) (w 0xcfa447c4c3098a 0x12ac3ad851703ca 0x15ec150829d12fe 0x12aa447c513111e))))) (q (q (q (q (w 0x145c2bd888f097e 0x15642dd87bf0f76 0x16f4150829d1326 0x16f407280f28b7b) (w 0x22c08b8299001a 0x1f0c1da87cf08e2 0x2a1432486850f66 0x3963d787cb0f6e)) (q (w 0x11c2079c2330b71 0x21443e780f314c6 0x218c3d980e50e3a 0x1f2c3db8a850c92) (w 0x4bc3c840e58f5e 0x105c07884830b9e 0x45e54288a10cd2 0x16dc2c28533052d))) (q (q (w 0x173c241447187da 0x16f423887908b7b 0x11dc08b82310466 0x2a144508669082e) (w 0x45e21f87cb0f6e 0x45c08283b51455 0x1ebc3db8a8501ca 0xf02072c7b30f96)) (q (w 0x45e3d980c5022a 0x17407780a501b5 0xc0c2c240a58016 0xa6404483c301b6) (w 0x1c5c0864089814a 0x8cc238879104d6 0x22405a8a630462 0x180443188510f9e)))) (q (q (q (w 0x1f2c06e86530c92 0xadc48a40898e3a 0x13c42ae8160814b 0xadc01580a509d2) (w 0x644006805d00e2 0x22c531829901de 0x29c43ad40718f86 0x23c03880db00c6)) (q (w 0x1eac08b8089073e 0x46407283c707aa 0x80c14d829f0f66 0x1edc20b86af0f8e) (w 0x2ac43e58ab90f5e 0x130c2ac87ba80e3 0x264c3df8a490113 0x15f4150829f0f56))) (q (q (w 0x10fc45a884f0d0a 0x213c4b287cf1282 0x1f2c1e48a850c92 0x264c3df40a5853a) (w 0x1f3c4a0843f0112 0xff43d5829d12ca 0x213c35787c7014a 0x1edc1e48a850c92)) (q (w 0x2ae43d78ab10f96 0x145c25540e580e2 0x1b744c981e10f7e 0x39452a836b06e6) (w 0x2941fe87ab1512 0x21a421f87cf0e3a 0x1a1431b894112ca 0x2a14324864f109e)))))) (q (q (q (q (q (w 0x1ebc038857d0792 0x1f0c14e87b71572 0x1f2c35787c70542 0x170c45840719562) (w 0x85453740a58b0e 0x1e42072c6af0f8e 0x1c603880e5026e 0xa8414f81ef0aa9)) (q (w 0x12aa072c5870aee 0xa8414e86851336 0xef402183c0822f 0xf5454c89e68233) (w 0xfb408c4161882e 0x10140078a9e83c3 0x1edc0b08aa68407 0x1f2c0f087af0406))) (q (q (w 0x5862ab80710ab6 0x1f3a0f0c3df0231 0x1eec07284c3022e 0x23942ae85590eee) (w 0x1edc3d58a850c92 0x4641e383e507d2 0x7843d785570f96 0x36c08080b2822f)) (q (w 0xfb42ae80530ab6 0x3c10d875b018e 0x3c55441018012 0x45c20281010f22) (w 0xfb41e1410180e2 0x1efc17084b90082 0x40603881610202 0x282a08bc0410785)))) (q (q (q (w 0x1efc3e784d705c2 0x1c4080857b0aee 0x44e08985b88203 0x16e429681330511) (w 0x3cc08980ed0b6a 0x226a089c071001e 0x101423480f50466 0x3d60388113001e)) (q (w 0xf244a0887f1509 0x156c2ab87af0f96 0x264c21f8113853a 0x4043d980f50f6e) (w 0x156401b8a3a81eb 0x2426e82db0ab6 0x1bec091871c82c3 0x239449989b910d6))) (q (q (w 0x8ec1e580e50f6e 0x155c3bb87af0f96 0x5843d5855d0ab6 0x1c414e80f50f9e) (w 0x39625381010f66 0x8ec07ac3fb0f6d 0x155c3bb87af0f96 0x129c14e855d0ab6)) (q (w 0x148c1dc41238f66 0x1f3c0f0c4d702c3 0x39608080e50246 0x10241b5843f091d) (w 0x24cc1cc82f71282 0x1a1c34688a10c72 0x1614276875b12fe 0xa6c14f829d0796))))) (q (q (q (q (w 0x291c3dd84c30afa 0x48c2b087ae8247 0x48e3df87b701ea 0x8cc31785b90f9d) (w 0x4dc20280ed0f22 0x4a438e8a9f0262 0x1edc00781230f96 0x3d42c241238f66)) (q (w 0x39409187ab09d6 0x22d207ac0710202 0x49436e412387fa 0x21a41b9871d0407) (w 0x1a3431c893305ee 0xa6c14e84cb1576 0x80a11dc3cf0afa 0x1a14524420386e6))) (q (q (w 0x80c04482f70c62 0x21a4496871d0f9e 0xa8414d829f053a 0x14fa101c3cf0afa) (w 0xdcc28b86dd03da 0xa7417b84ab06d6 0x22604482a10536 0x196c31b868b1512)) (q (w 0xf3c11d875b0406 0x1ecc2be81230f56 0x3d407287bf0202 0x3d622480a481cb) (w 0x61c423816f1381 0x7ac2c184bf03c6 0x1d6c3bb86a900a6 0x2a1410f82191142)))) (q (q (q (w 0x40654a85710f86 0x40608085cb1529 0xf04101c4051551 0x3c08087af07c2) (w 0x13043dd4101818e 0x6240b981570f7e 0x1ddc02981eb030e 0x87c10c84bf0eb6)) (q (w 0x293211dc5710b06 0x2ab411d86a91142 0x40608087cf0b8a 0x1eac16c8203077d) (w 0x3c08083c707b6 0x1f1c0388a9b018e 0x1aa411d410181ca 0x87445087910407))) (q (q (w 0x2a4c3e585cb150a 0x8ee3e387b307a2 0x40411d8aad0f5d 0x1c607287c700e2) (w 0x1f1c080c1371535 0x1c603887b701ca 0x232072c1eb0a81 0x5da11dc0c3013e)) (q (w 0xa260c4818503ba 0x161214ec5230a6d 0x2aec3df42b789da 0xed627584d70f56) (w 0x4060808a8b0f8d 0x1a1c426893d14dd 0x138c3ad87bb076a 0xa8414d858509da))))))))) (q (q (q (q (q (q (q (q (w 0x1efa1dac1230f56 0x58434286370112 0x2a143e786490c9e 0x155c08987cb0892) (w 0x1eac538875b09da 0x15f41fa87af0246 0x4043db83ed0f66 0x14fa044c3b5078e)) (q (w 0x10fc08c411386ee 0xee617283bc876b 0xf7e3d78aa10f65 0xf5c1cc88a10405) (w 0x27c05587af0532 0x172c14d829f015e 0x1f1c08087b70f96 0x15a41ef42038112))) (q (q (w 0x7ac47b82990476 0x130438e87ab0f7e 0x5543dd8127099a 0x107c101820714e6) (w 0x1edc038812f0df6 0x1f2c04487c70202 0x18c0b8890480e3 0x133426087ab0f7e)) (q (w 0x1c44ac85670f76 0x2a6c04487c70f86 0x1f1c55280890f8e 0x23ec1cc40718112) (w 0xa7c1eb84170407 0x1edc2e585710536 0x2a5c04487c70202 0x1f1c54887cb00e2)))) (q (q (q (w 0x2243e38a930112 0x2262778a3a80e3 0xc42080c1f90c79 0xc6423b41f980c6) (w 0xc541bc81e887bf 0x34009866083d3 0x238a1f4c7ef0022 0x2ac3304469850a)) (q (w 0x76c45c4471813e 0x14940ee853888ef 0x61a26ec5a3049e 0xafa274c17103ba) (w 0xbea278c027074a 0x5ee4de82c702f6 0x170420b858710ad 0x18be12e86f88aab))) (q (q (w 0x18c60c481c10309 0x1abe20b85870d89 0x25604a809b0bbd 0x120a04dc4170bc5) (w 0x242236ec5d107a2 0x281a37dc5870486 0xdcc24347178c22 0x19561c586548e3b)) (q (w 0xb1c4de8899075d 0x107c12089268eb7 0x1eae4c384ae8f23 0x1d0a3d7c4510905) (w 0xab425047b38ad2 0x1eee0a0813b0f6f 0x1efe2e5844b0d39 0x1f0e04f80ab0c75))))) (q (q (q (q (w 0x1cda434c8ab0761 0xf5c3d9488f843e 0xbda455c5831133 0xe2c31e43338666) (w 0x169a458c141027e 0x1d4245ac5870892 0x60245cc55d043a 0x81c4ac829502e2)) (q (w 0x30c31d805b02aa 0x1f0c45c873b0e9e 0x13343a448e385c2 0xdcc17e88fb8ace) (w 0x10fc09a80490dae 0x1d1c2e583c101b6 0x22e439d87c3026e 0x158c3a9855d0ea2))) (q (q (w 0x28d43548a768daf 0x1d223e1c2ad099a 0x105c3e188fd8ace 0x238c36b83e10e86) (w 0x4dc3a385cb1132 0x1d442b885630ea6 0xb0445c873b0aba 0x223c17082d70e82)) (q (w 0x23f236bc55d0ea2 0x1aa442687430f76 0x4dc3a3488f8ad2 0x158c3a985cb11c7) (w 0x22e439d855d0ea2 0x160c1ed88e291fb 0x15743a88571111e 0x23ec47e88b90e76)))) (q (q (q (w 0x32447c55d0ea2 0x12fc235846f0676 0x23bc42085830eaa 0x2264333866b10c6) (w 0x4dc379874714d2 0x1742b4812f0e86 0x30c21f87150c76 0x229c1de80c5018e)) (q (w 0x1b5c447874107d6 0x15743a885710e9e 0x22e439d85630ea6 0x23ec3a8433b91fa) (w 0x1eec3d9463b8aba 0x21342b387490c76 0x18ec47e85830d52 0xcec3a2857107a6))) (q (q (w 0x255231dc55d0ea2 0x49c38a46d78a46 0x1d0c36b87550f6a 0x1d3c0f585670ad2) (w 0xcec3a285630ea6 0x1d04270806303c6 0x1cdc45c873b0c76 0xcee2ae8751043e)) (q (w 0x1d4c2b885cb1155 0x159c3a484c10ac6 0x15743a8833b0e96 0x138645c873b11c6) (w 0x17ac2c4838d0c79 0x1d0c15682d10c5a 0x1409f83ab0ad2 0x2784280874d0e7a)))))) (q (q (q (q (q (w 0x4ec354884d0942 0x12b41a985630ea6 0x13843538685095e 0x1d2426085710282) (w 0x1d4419d874b0ace 0x1482002c13d0aba 0x62c2c385891106 0x2784280874d0e7a)) (q (w 0x158c3a986a9109a 0x1a1425784ad06a6 0x15c40a084e10d4e 0x1d2c2b387490982) (w 0x4f42ae87510676 0x4ec45887b28277 0x138435480050e8a 0x162ae87510ae2))) (q (q (w 0x156c09dc2190ea1 0x62e00287390e86 0xb4625b836305c5 0xcee0f584db030d) (w 0xd8e00282190e71 0x1d42089c5270225 0x5cc171436386c6 0x1d2c0b0875489c3)) (q (w 0x1a1434f89bd0b0e 0x1d243a089470c92 0x4f42c2855907fa 0x105c1c58141027e) (w 0x1d1a09fc18b0792 0x1eea09fc13f12de 0x1d243a589bd11e6 0x13ac27184d70e82)))) (q (q (q (w 0x62c09f84bf027a 0x4ee00287390276 0x1ce209ec3f91315 0xd8a002c005042e) (w 0x4ee09d87530aae 0x271a09fc3f50b09 0x7843a541418a52 0x1d442ba87550af2)) (q (w 0x25aa09dc13b0ade 0x4ee09d874509da 0x1609d80050e6d 0x29a209dc0c3114d) (w 0x96421a41618cde 0x1600283628317 0xc9a1b1c2a10925 0x46c01d42a18542))) (q (q (w 0x46e1a084f08077 0x4ea193c0af08e1 0xfe435b413b87d6 0x11c626089ba8683) (w 0x2662249c4db09d1 0x108442244e38aee 0x7a619081e889d3 0x1952278c5c11169)) (q (w 0x24363462d8796 0x19561ee8a0c8c77 0x260a03ec56f00f9 0x25c3e046b78ade) (w 0x1bce2e08a7a8d8f 0x1bd238ac57510d1 0x136c26e46f58892 0x1cde1ec87c289bb))))) (q (q (q (q (w 0x1bea262c4c50b5d 0x15d427845af8b82 0x15e02b863a89e3 0x2802210c42113dd) (w 0xf3435b463b865a 0x1bee2e58a5e8d6f 0x28ea37ac5c90de9 0x1282013c30d004e)) (q (w 0x216a0a2c491028a 0x24dc1d647399352 0x1a1c32b82c70956 0x14ac23385b48e77) (w 0x18344c483628e7b 0x169c0d281bd0456 0x1b3c3118599087a 0x24cc429863d0c42))) (q (q (w 0x2e404388430cae 0xe2c2bb807103e6 0x8ac3064087800a 0x10f42d381a5037a) (w 0x214c36786230b32 0x3041d986571266 0x17cc2fa85d30592 0x7ce002857700e2)) (q (w 0x10f40d2822b142d 0x214c36786230b32 0xd8e00286571266 0x27d42cc81a50c19) (w 0x18f434f86c90d72 0x15dc108822b04f2 0x3e420045f5800a 0x188c0fb8313013a)))) (q (q (q (w 0x1b2436788530c7a 0xb1c15085f50b56 0x177c1b183ad0586 0x1c406085d90bba) (w 0x3e600281f30aee 0x69411582790a09 0x1b3c3118599087a 0x210c32b893310a6)) (q (w 0xe2c2bb808701f2 0xaa415782ad0796 0xa8434f4087800a 0xb1c05c82110bbe) (w 0xeb41d8843d0592 0x15dc038884f10c6 0x21c1cd40f9800a 0x3e435c86490b3a))) (q (q (w 0xe2c1e582ad055e 0x9e40d28716810f 0x167416182c70456 0x10f42d389f50b32) (w 0x213c43186c1075a 0x21c1cc864911ca 0x141c583cb0aee 0xab44978398810f)) (q (w 0x128207cc38b0796 0x1a1431b899f02f6 0xe2c4a386490c9e 0x207a0f9c4910796) (w 0x12aa0fbc56f0af2 0x206a108c491058e 0x29da150c8050b8a 0x153c2a283d911e2))))))) (q (q (q (q (q (q (w 0xf041b088e08593 0x299424443618786 0x2405943638b06 0xb1c1d94401801e) (w 0x17cc04e44ab8af2 0xd8a282c0050ba6 0x72c0c0454586e6 0x17d60f581808ba7)) (q (w 0x1836228844b1005 0x183439284490e69 0x15c42be87fe8c1b 0x116c13d89a48e2f) (w 0x1d0e10f81088e83 0xefa11fc23f0b39 0xefa3a2c041008a 0x120a01ac0350072))) (q (q (w 0x248a3a3c487065a 0x144bd4749800a 0x17de00285f68e97 0x26223a6c0051355) (w 0x14003474f800a 0x1d4600287cc800f 0x17622efc0050bbd 0x142ee45d9800a)) (q (w 0x183e002860e8bbb 0x18423a9c0050f89 0x140c64611800a 0x1d5600288ca831b) (w 0x1ffa002c0050129 0x244a04ac3f507c2 0xfb43f347b389da 0x1f0627681088f77)))) (q (q (q (w 0x75e1ba81d70ea9 0x1eee2bf80950f75 0x1f0e3f183730dd9 0x1a823e2c49111b9) (w 0x202c009800d0022 0x143c1be85368f9b 0x216e2ef8312908b 0x21a61b682c305ed)) (q (w 0x60a0a0c1410b6d 0x225a011c1870046 0xd60638745006a 0x220e0b982e10971) (w 0x223e22384410c7d 0x320dcc1b90a3d 0xaa442d482f905e 0x16f620b85bc912f))) (q (q (w 0xaec05683f30751 0x22ae26b847c9133 0x12da458c3fb1015 0x172c03e48b589aa) (w 0x22e610f876c80fb 0x21e2c38449010d 0x1e22465c2170ed9 0x115c3a748dd8432)) (q (w 0x16da2d4c5a9107e 0x15743c448e18526 0x22e645c88271196 0x22e2415c5631055) (w 0x16fc2cc48b983d6 0x184450348cb8b0e 0x23c6356810891c7 0x36a47dc0a10549))))) (q (q (q (q (w 0x1e8a47ec0c30142 0x244e45c8909843a 0x141420984230c7d 0x740a644138bb2) (w 0x6840d2849e8847 0xff40f689528343 0xc8418d84fd08f2 0x22c4489882709f6)) (q (w 0x209c2c28913104e 0x18418748b19226 0x1e8e10d87a280c3 0x22c645888b90eda) (w 0x1821dcc1190771 0xab40a2406187d6 0x22e645c87a2828b 0x1db448984ed104d))) (q (q (w 0x45a458c8b11172 0x22e60bb8117808a 0x244e20b83c90905 0x166a0f9c4cb03e5) (w 0x13f429c459b8b0e 0x1d3a48ac8b109f6 0x4d41c44923881a 0x22c427d84fd0a7a)) (q (w 0xc6c27688f10642 0x1db2275c91509d6 0x1e8a3b6c91509da 0x251a275c76d09d6) (w 0x1e8e2cc876d9296 0x1cda496c2ad0739 0x296c24e492f882e 0x14642d349338942)))) (q (q (q (w 0x10445074937889a 0x634348493d855a 0x51c15984a08d23 0x252e20a8488828f) (w 0xc0618183010949 0xc0e2758909104d 0x1b7a405c80b026e 0x864413490980c6)) (q (w 0x1ba24a9c78909d6 0x136c0bb46e986e6 0x1efa4bdc1890302 0x1fbc093872f017e) (w 0x1e24181882b0ad2 0x86427588271016 0x36a3c4c4eb104e 0x1d8424347bf815a))) (q (q (w 0x202c45884fb09fa 0x13f62e5882a89f7 0x160c358866f09f5 0x1d861f58ab289f7) (w 0x15a43f783d709f5 0x1894078823a89f7 0x15402e8127025e 0xfac192819501b6)) (q (w 0x13ac27e8826832b 0x15c427d84fd9016 0x237440584eb104e 0x59227dc4eb104e) (w 0xab444f482b89ce 0x4d43748362913f 0x1ba640584eb104e 0xf02458c12f0605)))))) (q (q (q (q (q (w 0x10fc3c487fd01aa 0x1ba43ef48dd89f6 0x13f42b888dd032a 0x209c1eb87890ffa) (w 0x1c3420c830309d6 0x6564a9880b1162 0x6543f783e10781 0x13ec21f87890ffa)) (q (w 0x189421f882e832b 0xc6c19080c70186 0x13ec3978451064a 0x1ff40ca80c51016) (w 0x12fc48a41958f12 0xcdc1cc4195832a 0x102c31f43038562 0xeb43a386dd0696))) (q (q (w 0xf341c5856f111a 0x954317431b8ba2 0xc962df8a428643 0x277a19bc12f0e21) (w 0x1634189434b8b1e 0x171c2df87a68817 0x13ee26a8a0a89d7 0x1e0427ec563101d)) (q (w 0x18be4fb87868c4b 0x1ba63c1855f0f19 0x22d2386c985040d 0x654423472f8a46) (w 0x65e0ca81968f13 0x93a3efc19512a9 0x654126424f832a 0x1fbe0ca8958849b)))) (q (q (q (w 0x271a3fec1951285 0x654006480b832a 0x460ca8010801b 0x23d2009c1950025) (w 0x65429d4827832a 0x20be0ca8a2e8a77 0x2812423c1951425 0x65423b488d832a)) (q (w 0x13760ca84dc88ef 0x50236bc1950dad 0x7c434f4141832a 0xc4c1958488832b) (w 0x7e00f80710bbe 0xcae41485cb0c45 0x80e20b85cb0405 0x1c120cac58b0329))) (q (q (w 0x1f2311c12f026e 0x34351407d882e 0x22d6134860e9163 0x1e6c46ec12f0e09) (w 0x6360c6824691eb 0x1fba123c0130cc9 0x87c08549158a52 0x1f7c520872a8217)) (q (w 0x24140f186d702ce 0x49c390806309de 0x24bc353868503d6 0xf342b785cb0b06) (w 0x49c3994943892a 0x2214085894312a7 0x49c10c87188217 0x255645089469287))))) (q (q (q (q (w 0x250a4acc1270e31 0x3041d9410b8216 0x24c18585d90582 0x47c1b186f906d6) (w 0x1d6403180710716 0x160c353884f043e 0x13bc38d856f079a 0x1dd24bfc21f0eb2)) (q (w 0x25fc44749878432 0xa9c15982b1127e 0xe2c501820300fa 0x1c424a83cd0ade) (w 0xd3417b42038f4e 0x8443cf42b186a2 0x1e6a1a8c5170a46 0x42c38d82030252))) (q (q (w 0x80e10c878e8217 0x42c39a81270f51 0x1b5c29481768217 0xb40f189050fbe) (w 0x1f5c2ef806309de 0x228421089470626 0x25fe0f58071092a 0x1f7c48ac915052d)) (q (w 0x18c27781e30f12 0x264c403498983d6 0x26664c487d70956 0x24c05f897f0cae) (w 0xe2c09b8623012e 0x25fe1e68743092a 0x25fe4bf8137101d 0x213c09b80bf1331)))) (q (q (q (w 0xe2c1e6839b0c92 0x25fe24a874312fe 0x112c4ccc21911cd 0x26a643f84aa9337) (w 0x266a4d5c4ff0df9 0x116422a843f12fe 0x204222ac10b0896 0x42c2258455026e)) (q (w 0x18c277898a88ab 0x1e5445782a708b3 0x22be3cd89470732 0x1b7c06d82c10cb9) (w 0x16d232ec3f900c6 0x1a1432e879506a2 0xe2c4578649109e 0x1e6c3ac83cd0ade))) (q (q (w 0x46c2474351843e 0x46e27783851316 0x1e7c26d81730975 0x2fc435885f0582) (w 0x1924427811b0f2a 0x354069839b0cc6 0xd44047809f0156 0x1d6424a83cd0716)) (q (w 0x1ea44c3879b043e 0x10fc085844b08aa 0x4c00888b08217 0x112c2b3872886a3) (w 0x4dc2b3880488ab 0x12ec09384548977 0x1976225894288ab 0x1d6647380990c45)))))))) (q (q (q (q (q (q (q (w 0x60c37e805302ed 0x1e240a9850d0312 0xa040f5878309ce 0x115432e875890d7) (w 0x1f44a944558216 0x12ec473407d8896 0x42c22a807d0432 0x1e742b3898680fb)) (q (w 0x250a03ec10b00fa 0x1f4225810b8ac6 0x11542b1899888ab 0x49c459445580fa) (w 0x19762b189868977 0x1f2143c287032d 0x1f610e84550cba 0xc2a22ac2230f1d))) (q (q (w 0x44123475989de 0xfe44844247801a 0x11661fc84589163 0x1e9a459c4910941) (w 0x47c3884909843a 0x112c2b187331287 0x254e03e8419082e 0x1e6a4bfc21d11d9)) (q (w 0x25fc3824999843a 0x266c21286249337 0x1be2312c95300fa 0x109409b8131043a) (w 0x1e9a03ec62500fa 0x266e09b89538ac6 0x1f6312807d043a 0xfe603183f901b5)))) (q (q (q (w 0x2564312c21d0ee9 0x1f43c0844b1373 0x270610e88e69377 0x1f603e89bb08f2) (w 0x1e6a4ddc8a10e75 0x141ce49c78446 0x4dc09886f8800b 0x1f610c807c93ab)) (q (w 0xc4a4edc4ef0619 0x18c3ac49df81c6 0xa9c16082eb0f2a 0x15bc36c475986d6) (w 0x26244eb49e1879a 0x279e2e5878d0ace 0x14fc02284b305cd 0x13bc08989050616))) (q (q (w 0xdac1b9877b00c6 0x7ac09a84810db6 0xe6415389e70ac6 0x195c42788a10cce) (w 0xe2c1d588430432 0x279e4f083cd0ade 0x172c4f7c12713a5 0x27844f380bf0216)) (q (w 0x279e09786f68217 0x106410c83370ac6 0x1d0c03e810b082e 0xeb43ac847e8217) (w 0x2284427866f0732 0x160c35486a70d62 0x1d661e6856f0716 0x1f43ac865d1405))))) (q (q (q (q (w 0x1e9a3acc7430216 0x42c3ac84170cba 0x1ac433786dc8217 0x17442b783cd0b06) (w 0x1b764a189d28cbb 0x1e123acc5630ead 0x128c24884ff09ba 0xe5c282801d0942)) (q (w 0xc6a1cbc40900e2 0xe5c1ce82b30bb2 0xc442680710dd2 0x158c05c838b075a) (w 0x105c20c86dd0eb2 0x1aa445086a7109e 0x1ac4337865d043e 0x174434e856f0b06))) (q (q (w 0xc61e6810b00fa 0x1b7401885630ded 0x106420b85d10d3a 0x88c03e810b0cba) (w 0x22bc3ce40318216 0x201415687d68217 0x4dc2b185671312 0xc6c2b3810a8637)) (q (w 0x210c32b88a10732 0x42e1e6856f0716 0x224a18dc8950f35 0x42e0858397817e) (w 0x158c40784250c45 0x10944cd439d826e 0x42c1ce879b13aa 0x239c3a1807d0062)))) (q (q (q (w 0x6d414740318062 0xe762c486208217 0xeb61c284ef0a7d 0xc610c821d0061) (w 0x202251c8b10f29 0xdc442d408183aa 0x1d407180df012e 0x43435b848100f2)) (q (w 0x1cd413284190222 0x49c14b87130dde 0x9540f5812f026a 0x213c41a86010cce) (w 0x1a7442185cb0cbe 0x1f3c03e83cd0ade 0xc43d4821f0ee6 0x105c2e589e080fb))) (q (q (w 0x2fc093873489bb 0x1e3c3d4881100fa 0xc43d481370062 0x2212018c21d0432) (w 0xc6c018844908b6 0x1f6018845b0892 0x1a9c25d884f0ed5 0x17144f085830832)) (q (w 0x1d0218dc3cd0ade 0x221427e8621879a 0x1f401881370636 0x5bc02981808637) (w 0x4a4310871a82df 0x1f401884dd0f36 0x10644f044dd8636 0x13744a944fd8b8a)))))) (q (q (q (q (q (w 0x13f437b431b8636 0x13763ba88e7025e 0x13f60c0882b030d 0xc403e831b09b9) (w 0x1f615788968063 0xa3a157c1bd0a3d 0x874018431b8342 0x137622c87948063)) (q (w 0xc2196c32d05ed 0x4dc40440318432 0x4cc40446218f42 0x166421284170e16) (w 0x1e8431784f909e6 0x160c3548853043a 0x4ce01883cd0ade 0xc42e685cb0c41))) (q (q (w 0xc43c3813313ee 0xb4425c40318432 0xfdc44e413389be 0xfde4dd894685a3) (w 0x63225cc1e10f09 0x9044af418d834a 0x1db44df44f98b0e 0x1cc2310c241084a)) (q (w 0xc4483862f8252 0x112420b88888cbb 0x1974406469d8716 0xeac38b80b50d3a) (w 0x149425b465d8062 0x1a7608f87308a4b 0x203235bc031120e 0x1b041fc866f0baa)))) (q (q (q (w 0x18842ce808f0fc2 0x1c3c120842509f2 0x161c018838b0d6e 0x49c3d244f98cba) (w 0xc4483873109f2 0x11a6234819689f3 0x175605f844b1085 0x1cc2310c4ef0c61)) (q (w 0xe2c08f8631921e 0x203420b83ab0e2e 0x207a32ec1310062 0xa3c25581d30dfa) (w 0x28d427f86270cae 0xc41c582ad0962 0xb0451a892a8d6f 0xe2c22c86df054e))) (q (q (w 0x1adc3f0887900c6 0x4a439880bf04d6 0x1c3c21288330482 0x1e9235bc4790062) (w 0x1c5c35b86dd826e 0xc432e84f90756 0x9a4085881e8d6f 0x11041b587550a76)) (q (w 0x28b424489e5087e 0x19a434386c110d2 0x140c28086270c66 0x12c451a88e509fe) (w 0xc41c582ad128e 0x207a085c241084a 0xa9c00f884b059e 0x25e41cc82c10126))))) (q (q (q (q (w 0x213c326866f0766 0x1ae435f86c106d6 0x294412085a110aa 0x10941c58889088e) (w 0x1b1c2a58a4a8963 0x267c36083750b3a 0x19a432788e50912 0x9042128a350732)) (q (w 0x9a40ea828e86eb 0x199c31481950eaa 0xe1c24486eb0ce6 0x5ac3aa426986d6) (w 0x214c34589e5095e 0xb041d986570cb6 0x9a429d830b103e 0x18141ba82a7092e))) (q (q (w 0x140c280888f09de 0x10fc22384b109fe 0x5e41c5888914a2 0x1f840318241084a) (w 0x1c3c35b880d0216 0xeac38b84f91066 0x125e018865d00e2 0x18142ec82b306e9)) (q (w 0xe2c2818501111e 0xe621bac4470882 0x19343378979003e 0xdd42d086bf0d82) (w 0x10941c58441088e 0x144040401f8482 0x9a42f6860f06aa 0x1c2ee86eb06d6)))) (q (q (q (w 0xacc09285030616 0x108451a85a1054e 0x162c16085f110a6 0x19cc334854b0b12) (w 0x7c48989270bd2 0x10940bc838b09de 0x42c3f080630482 0x20cc38786b7101a)) (q (w 0x1c41d5871709f2 0x125c06080b90cba 0x1c5c1c586310062 0x197438784250756) (w 0x1e01886b7101a 0x7e0f589150b75 0x1c3d281270c61 0x1c3c21286b7101a))) (q (q (w 0x1c5c018838b0cba 0xc443940078756 0xe2c4d4894680a3 0x42e09387308103) (w 0x1c4384269817e 0x159c40b40078062 0x178a1aac0310567 0x1c1aa4375854e)) (q (w 0x97612e89a0800f 0xb9c1a184b30a6d 0x7a415f8043030a 0x1164458838509de) (w 0x164403183f90192 0x13bc46b40c9892a 0x2ac3e480631162 0x26b441980c9013e))))))) (q (q (q (q (q (q (w 0x4a439883ab072a 0xf2c3f081310e1e 0x1b74064c3c9101a 0xa721aac3c9101a) (w 0xafc02182e70686 0x22c41c284ef03d2 0x12542c883f908b2 0xe7c43f83b6853b)) (q (w 0x46c15382c1087e 0x18c1c584591162 0x20cc14e811b811e 0x2fc1d58395135a) (w 0x1254098870f084a 0x1c5c1aa81550dba 0x4a439883c70756 0xf2440683cb0fc2))) (q (q (w 0x1c01888710566 0xace1fd82b6800f 0x1992043c417010d 0x81a15fc05b00a6) (w 0x1a1a1c0a7049a 0x6420940078aba 0x250417d89470562 0x1a04427863911ca)) (q (w 0x128405c80c10cf2 0x124416387c50c5a 0x243a158c2ad0716 0x49c39043558afa) (w 0xede093872a873f 0x1e2c1fcc2b30f01 0x13b43c544138062 0x7840bb44978062)))) (q (q (q (w 0x12c60c281890382 0xc43c582b10971 0x5cc4de87848563 0x12c60c284b102ce) (w 0x12402f895b01f1 0xac40a184b081f3 0x21c3c780310f16 0x251c32484970d0a)) (q (w 0x105c07c80710716 0x1e0c3bd8413000e 0x7ac3ba40f9800e 0x1c07c878c8563) (w 0xc4003878b0ab2 0x6a60d4818681f3 0x22ec018889d0f15 0x3e417480070062))) (q (q (w 0x1c018878b0aae 0x1bdc12c877481f3 0x1e2c3d980f884b3 0xfda003c031000e) (w 0x28da07cc4910716 0x124407c873b0b2e 0x12da1fbc2ad0716 0x136c39e84b509c2)) (q (w 0x1f841fb881f0a46 0xc42e188330756 0x2fc4c783988827 0xa9c1608731084a) (w 0x116445881290e1e 0x104c2be838b0262 0xc42be8567102e 0x104e018880d000e))))) (q (q (q (q (w 0x46c06481550539 0xf1c1d58395102e 0x1f84098870f084a 0x1cc405f85670796) (w 0x170c41984130252 0xc4406857d000e 0x46e09b880c8193 0x14401880c90f4a)) (q (w 0x159c4c487e080a3 0x213c333848106e6 0x1bac05f844b1086 0x15f409381350e62) (w 0x105c3d288330792 0xc42c885cf0b82 0xa7606a80268193 0xc402880c910e5))) (q (q (w 0xfe2028c55d000e 0x326018878b0b82 0x7843c2857907ed 0x1dec1e585590f06) (w 0x1e2c064878f05a2 0x3e445d42d18062 0x16143c287830af2 0x105c27681e10ab2)) (q (w 0x1e3c16887810792 0x1e2c003878d0192 0x1e2c2ab803100a2 0xd42003c03100a2) (w 0x1a028c4290862 0xd6c17340c9842a 0x26ca07cc30d0622 0xe2c32042d18d12)))) (q (q (q (w 0x7060e0817687ef 0xfe601880c90f49 0x104e4df886501e9 0x1c3a043c5c1010d) (w 0x8543d24431825e 0xfe608d83f888b3 0x1c1a24bc4df0b09 0x27bc4c144b1825e)) (q (w 0x4bc38880990832 0x138628881968967 0x195c45089390861 0x13e61c588d91086) (w 0xfe2133c2671169 0x2fc27c43f98062 0x112c28a44f98e62 0x26420c81270e62))) (q (q (w 0x1e9438b812f0e1e 0x1c1d583f90192 0x26438943f98062 0x14de09787088a2b) (w 0x15f405f891d09c5 0xdcc2ff44e38892 0x14ce29988e08a77 0x1e2203ec29b00f9)) (q (w 0x85c3b7429b8a22 0x23342ab803107f2 0x1064387458b8062 0x205a2ddc12f0b2f) (w 0x49c27c46058abe 0x46c22485a50aae 0xa6c29c44f98aae 0xa6e42385231136)))))) (q (q (q (q (q (w 0x162c25f84f91066 0x13e64668557103e 0x133c402462d8432 0x89408446318eca) (w 0x197623b81868c83 0x19e63c184cf0ead 0x171435bc41906a9 0x4bc38c86f711ce)) (q (w 0x13e42b1838b024e 0x158c3c244f98c5a 0xa6c2b1878e8dbb 0x18b427c86dd097e) (w 0x157c3b344f98b16 0x20242e284e28b17 0x13d414d882d026e 0x20741c581270e5a))) (q (q (w 0x155c4128031097e 0x269c466429b89f2 0x112c097870f0832 0x15e409387310236) (w 0x1ca2271c5570536 0xa8435b44f98abe 0x13e42af8707100a 0x49c1c5812f026e)) (q (w 0x86443544f98b4a 0xa5c2af881b0ac6 0x13042c584f903d6 0xa6c27180310992) (w 0x19740e5853889f3 0x18b610c84e28b17 0x197607f806b0e99 0x18c40584770b15)))) (q (q (q (w 0x18b43bd875710de 0x13e412a824b0b22 0xc426084c9097e 0xc2125c29b09c6) (w 0x92c2718477898e 0x44323424b8536 0x1ee214dc013001a 0x261c3d244e38abe)) (q (w 0x92e2b185570496 0xa1a075c0eb080d 0x1aec3464285850a 0x13e62bc89ca850f) (w 0x23f201ac3eb0069 0x15ac192458b87c2 0xa7e14f8750864b 0x842282c0710a09))) (q (q (w 0x13440a242118af2 0x18b62b98936828b 0x202234c24d08d1 0xf241fb40818796) (w 0x1abe2e086ae87ef 0x24ba35bc5791261 0x130c0bd46bb8b96 0x1b762b886d882f7)) (q (w 0x7ca108c4c30421 0x8543c541f3855a 0x1ba62b185570496 0x2034384c13708b1) (w 0x155c3c586e90792 0xf2c3eb46e98ac6 0x2643bd470b8792 0x14543c7473b8dfe))))) (q (q (w 0xf3410e824a8a2b 0x1304411424b8dd2 0x13043c246e99036 0x25242a0473d8f06) (w 0x133426087da8a83 0x1f6426388128e9b 0x13443c1474d8e9a 0x6bc0b247518eae)) (q (w 0x11d2011c1830046 0xd4218cc3150632 0xec2215c42b0866 0x11a1c8c4530722) (w 0xb7e16f84bd06d2 0x24121b4c2170ebd 0x17243d2447580c6 0x7599066))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8296347353719751609328286917107718),(3,6235476935654773530676),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(15,9408839382824771821737),(16,103366240837765),(17,71637415128336662732808358),(18,8560262142083443769477),(19,574473094970082794893888102536),(24,66527433515093),(25,130868802688602808906743815),(26,999917328266281095),(27,127558852092039),(29,122607224676495),(40,9335065932723052249140),(43,8523422693281852891271),(48,8560257638483816398993),(56,67),(62,262470492295739760873408970758),(64,31133566511758590756855830),(67,4686035998007800537161),(68,564565947730717414970379796612),(74,119311306784854),(77,1032480683002357733374919475260),(82,1720444885033271361),(84,81919253839900),(88,76170185763930494244798588),(100,6235476935654773530689),(114,1062977069368484009),(117,999920078253678749),(121,140202632241307),(122,14093884498192760496193),(124,574473699433001609407595872390),(128,1032478869355378394698168442901),(132,1376296),(133,136352394838046),(137,1148545462221480112),(139,118761685573767),(140,122060287959175),(141,136352394838112),(145,2040009),(153,75264155630653002701127814),(157,127008023060627),(158,1044958822098567304),(159,16712007893),(160,1148557006153957565),(162,107598198429891477224464425),(163,107598235323386772274356229),(166,10773132750418941878276),(176,129662017065140736167157789),(183,792729753027379335),(189,59489605696771159777096836939048624165),(197,139101979811997),(198,269902967459890680502558244892),(202,15237573619715274326075),(203,12483674284),(206,114852675792878126175232045),(208,13134550210374361653293),(212,70126110063686956488917124),(218,108203214755541699464142895),(219,115457138711704186634248239),(220,1648378493358686257),(224,126455716831366),(226,140200484675759),(228,113260906135695),(235,144294679032498808326202026140991415001134),(239,106115624304815),(240,17114800359),(241,8560158544446727987336),(244,9408974512256620175567),(249,31133566511758590756855849),(251,136354877857879),(252,8560262142083443753129),(257,139650057355385),(264,13208364209366677250121),(278,124826092160020613624643610),(284,14020102025497213935675),(285,118209647952019),(287,114852675792889671047454765),(291,1135026966690889852),(293,16979255381),(294,103915996954781),(295,139100905914525),(300,9334903780586948034588),(301,14020102025497214083132),(302,139100368961693),(303,106692426519498125117997118),(305,1135011022027219100),(307,1819512527936544812),(308,1116998818513739799),(322,140200551743647),(323,108504929629541052589850692),(324,8560325171035266678918),(332,80273342496835),(333,981897982156275784),(334,70126110207819738898407560),(335,32039670540121858879045636),(336,9371972933313453039716),(337,108311694327940),(338,109411205955716),(341,107599010100150317097787465),(343,1648378493358686271),(344,810745251047669812),(345,16711950505),(347,16711876777),(351,1135000024628928636),(356,316949223900469367184646807572),(360,21270224100671354684668300110414200870),(361,12027736550504854511622),(367,8523328098446211088519),(369,963883583378350214),(370,1035941177416278150),(371,1035945575865442438),(382,2596405950115504683263794638012424),(384,8707894637619850805385),(385,7221379649562506723196548432937037),(393,15053020595190753755202),(395,112709740839044),(396,1008928926440464542),(397,59157136500446010733806099426705801261),(398,113809252466820),(400,1139514621720789020),(401,120406322233476),(402,14093884498194371297374),(403,99515802632276),(405,14020660469652991516764),(406,812120101274010197505650245700),(409,812121612837113087063264665670),(411,138551418126364),(413,1040437628137422984),(415,130857454641328),(416,127008694149255),(417,99517480599709),(421,115457138711701986000461855),(424,981897982156111924),(426,38689205310397983312461855),(427,59490092536503787906557269290613669967),(432,76775054659769702089449622),(433,316949224417000721995900059728),(436,109962437656629),(442,1032501537083552653159231561788),(456,103367843581520306378563606),(457,15052948535398095282194),(459,52782397128727),(462,126035128804232467466305562),(463,109964115378206),(470,1071980419862626473),(471,12617996333166656798742),(474,118761685311583),(475,126456790040606),(476,8486502191785355886792),(495,9371954918370355814558),(500,981901280825409620),(507,255046177048825345263880806473),(508,74959636293042663672438869),(512,954862087519248519),(517,123315119627687931564097602),(519,106390195064580722116984861),(521,38388006895682650913644604),(528,126035128849273411341033549),(529,10773132750418941878293),(533,9335047913926496256052),(536,136352394838044),(538,139101979771037),(540,1135030266232471708),(542,115457138711705834291388478),(545,122408425186410819356295234),(554,1144013269855313985),(556,136352327729205),(564,9408654724793481027741),(566,1148548761561579679),(568,13208413748962578186278),(570,110513871986854),(571,544992185599828041),(574,1121527164670107745),(585,127005338443912),(587,136904701575337),(593,8301926651459975839808),(597,103366958002694580072947734),(600,125357278396444),(601,41874596679323151402406421002942324789),(604,1148554806257565748),(605,12952256540),(610,1612349146651205673),(622,8301917644260721098816),(624,139104127238318),(625,9334953320186674749492),(628,126035239624313445773123661),(629,1135012667871715449),(632,14093884498193632993367),(635,1603340298196131908),(636,103366958029716727928602697),(637,140203236565190),(638,54408155911284314405404804),(642,1918587496001439842308),(643,1639378441399271468),(645,1044961021591658672),(650,9371756723147742289941),(655,1648378493358686254),(656,1648386740299874350),(658,127558852403366),(665,140203370487985),(667,126456790040604),(669,812120101421584147895967621137),(672,871581122840346930761194766424),(673,2596448046424069914591512800960541),(674,2596448046424069914590413289234449),(680,2535551290943898797158613677056029),(682,38388006945224996063739989),(709,118211795378312),(715,9150287688079015387221),(717,14020102026598940508220),(724,34894779011852227190011069044398328064087014342687),(726,14093889002892771967038),(727,14020097521897922011165),(733,9150454321265228095573),(734,106390084249006641569767489),(745,8818336396986193051784),(746,103367511445549738097287199),(747,14352044320389790793794),(748,1787965337157812228),(749,1866199586675493380595453123526664),(750,1823994134176776196),(751,1842008532686258180),(752,9924825742699498405954),(753,1032480683002335215376782622780),(754,3514653),(755,3547445),(756,2596440612436604691930289309106246),(757,14499618272979467206722),(759,1032474637598514425730978979908),(760,3547409),(762,869287647956467848),(763,38365811920806453636391324482660539411576364630033),(764,16979525716),(765,3547421),(766,3383583),(767,812120101089506725772176728081),(768,3547423),(769,3219749),(770,139104864895076),(772,3350821),(773,14942340130748496445506),(774,1144031963700273247),(775,1819512527466643500),(776,1842030525603495980),(779,3449141),(782,1026930671908069381),(783,3547447),(784,905319743711641736),(785,12952797212),(786,105565196853300),(788,3547457),(789,3252551),(790,115457138711704185628008527),(791,136354542321694),(792,8412724196295184293984),(794,3449161),(795,3481929),(796,3514697),(797,126034354072504369630814285),(798,15385134061506068627506),(799,14610298737421724516418),(800,11275280437),(801,1026900988382969956),(802,1040453574143418569),(803,900800198816596040),(805,8458230324885248585012813404741700),(806,3449173),(808,316950433453500798318284529724),(810,77078171553884201188122744),(812,871548476862227120910640980041),(814,386578382959305066761281567924922548912145),(816,954843394345042004),(817,864771401797632064),(818,1134987379439861884),(823,3514721),(824,1143994578694602878),(826,963850593599782998),(827,1035908187637710950),(828,8412526037911579992116),(829,38388006895682650980876319),(830,3449189),(831,38388007003775639376035900),(834,3383655),(836,108505815248920068880187454),(837,3481959),(840,1643872141999194156),(846,136349978918942),(847,15237560108916392214578),(848,1008886589873487968),(849,810728206269186100),(850,657604719426961424),(853,38690090803656415806824470),(854,1843241),(855,314474553264276597673174958165),(858,38388006895679902000398401),(859,2231322579063310946033274303594518),(861,448172077617814162800781205577),(862,1117012568181407864),(866,2596462902913983726151949458571352),(867,250091696365813772688004620293),(875,77078319204407881946759340),(876,316949224417000721996034310232),(878,38690090808161665171554392),(879,8302007721203017785480),(884,9371981942711529709673),(889,314474553264218049226603929629),(890,314466089676631058707153936406),(893,309521583664748079435978833980),(894,1148547662855143593),(900,136354542321717),(901,1008916273667170389),(902,7121258459652959666300),(906,7748727258272121498166378772488214),(907,16644751479),(910,106390194929471083826978833),(911,711649014467035166),(919,140203236565158),(923,3671433088694405910588113621262409),(924,1035937876733272169),(925,7379508363184359145493),(926,8486529193585601749044),(927,9371972920119111884869),(928,38388007003775639107592223),(929,1376377),(930,999917878961823879),(931,12987084341976450662477),(932,389300641935207681905832873525591345864708),(933,2150128559605231334346751075393563),(934,1035953272043544681),(935,314470321470415540720478142508),(936,8412526037910505988148),(937,389300641935232441916208542080267184160785),(938,262470492037476332793191841836),(940,9372062987713814397025),(941,255046176938117856474140295190),(942,9371972920119112179817),(944,968384432145875092),(948,103366958029716727928528918),(949,12618117933655130808351),(956,8412616104406569263134),(964,140200686117036),(968,316950433490362762367823519773),(969,8412670170691841892436),(977,21270183535849124734682970873263702089),(981,19608222563471558921442954922405707798),(982,1144052852475240513),(983,106390195064580722184093727),(984,1693423836756508760),(986,4686036011201940070431),(987,107598235323386772274618404),(988,8412616116501197168692),(989,136903760986196),(990,9298185943824139755625),(991,972894627567829125),(992,16712015912),(993,9298059812248247607377),(996,1116972980930379896),(998,1008926177124515936),(1000,2596405950115430896287499799789576),(1007,9298230997419579277484),(1015,106115557138606),(1022,9298230997419579539660),(1043,140202632290476),(1047,12953534641),(1051,954873080286290009),(1052,103366958043230825345597513),(1053,8265105220903373578304),(1054,1008923978503233625),(1055,115457138711705835902058558),(1056,14093889002893778599967),(1058,1139541563179376841),(1059,140203236270257),(1060,14093889002891698135102),(1062,3416421),(1063,3383639),(1064,1720444885033295903),(1065,3416445),(1066,316950432973853927204444569660),(1067,316950433490412303613394911320),(1068,316950433490380778416003285069),(1069,262470492037476332790507159556),(1070,12617996333166656643094),(1071,31133234447846165530722324),(1072,140202229817503),(1073,3383679),(1075,316951038063930512276495761439),(1077,77076142303931557990924340),(1078,1013428127551529110),(1081,12147720312),(1082,108203214782563847118823494),(1083,136903760969800),(1084,119305065463880),(1085,977380080823631924),(1086,14130782487742193139800),(1088,227799103071384261606796066828),(1089,1044962121572753543),(1090,12952797214),(1091,1013431976714764489),(1092,2596440612436604691930289309106198),(1093,12654862798066708676628),(1094,8043748802220925706372),(1096,119303454769224),(1100,120960574890117),(1101,17114652862),(1103,107598235323379625314820132),(1104,3416405),(1105,316941969976585270538992762900),(1106,12654903335411828588624),(1107,1040450275608436886),(1108,115457138711701986202050622),(1109,136905171460193),(1110,299610809426589945040801923092),(1112,123708548628649),(1113,13134550211474074664996),(1115,119305065381960),(1116,1035946675980845223),(1117,977380083239551028),(1118,8117540287063462060180),(1119,900801844728102964),(1120,136901278269492),(1121,16711122996),(1122,1116974629257904180),(1123,139100301197364),(1124,16979230772),(1125,14020097521899533074524),(1126,16979525684),(1127,109959216431156),(1128,106115624304809),(1129,968384434159108228),(1130,2596462902913983667603504901062718),(1132,139654620700759),(1133,316951038063953034124936740895),(1134,123158255108124),(1135,316941969902780278196041973780),(1137,33551602663459632861003820),(1138,3514709),(1139,98962489475124),(1140,117654187327552),(1141,1044941227764777096),(1142,10536878144),(1143,3449209),(1144,1843368),(1145,2941285),(1146,123151745286172),(1147,1040442026653720711),(1148,1071984268623323333),(1149,959376132037197956),(1151,69521204589664904475230342),(1152,1071984266475577509),(1153,1044941227764793480),(1154,905329639316308104),(1156,138551351017593),(1157,7822320306140880773172),(1158,844313797031088026777872433212),(1160,37480722203628425615786021),(1161,106390195055573523063562325),(1163,8560262144832491298952),(1164,274854729019115366590001463342),(1165,3449175),(1167,2892105),(1168,106390194929469434559635487),(1169,21104030009139818081447655068085469228),(1170,14130782489941484732476),(1171,316950433490362762368092143676),(1172,316950433490362761268312014908),(1174,102762421305909871135760404),(1177,7221260807318735326679160785797124),(1178,316951037030912844700194586694),(1180,102762273731957281459183645),(1181,130857454403693),(1182,102763306808175503287689289),(1183,8412616123095850721344),(1186,1071984268556165296),(1187,102762421323925919114084425),(1189,106390194929467785090826317),(1190,14056833363716612849684),(1191,7708157487304587147752997806112788),(1192,106115489980583),(1194,126034243351507530727178313),(1195,8412616116498780954676),(1196,106114952101918),(1198,2596462903820678032314476782092350),(1200,954849988260298775),(1201,102762273731957281459380292),(1202,12618144956902162473030),(1203,316941969976567255590391824406),(1204,1148548761762881695),(1205,16712007895),(1206,2596457951153051749319410840936477),(1207,16712007905),(1208,15975150612950527803412),(1209,12544222869320035377220),(1210,16711950537),(1211,102763306745121808962527252),(1212,102763306749625409193877524),(1213,6494037633200664150150),(1214,8302003217603390636168),(1215,10537082976),(1216,3121509),(1217,292182262422707962826025254932),(1218,869298644079460476),(1219,105565196853312),(1221,8560302678878136598664),(1222,16711999704),(1224,139650057355305),(1225,17114652894),(1226,309517654471344368206515503124),(1227,16711122985),(1228,123158188204128),(1230,2535603290470878943056945564057636),(1231,3481957),(1233,16711999713),(1234,38388007003775639510253630),(1237,1148544910385029229),(1238,38388006850642804872568861),(1239,136352327729193),(1240,16644571177),(1241,108203214782563847118823462),(1242,70126220906302428157116551),(1243,1148541614534877334),(1244,98964167098398),(1246,13208332683068834390054),(1248,98964167458868),(1249,77078171589914098054824056),(1250,314465183129844807774209490964),(1251,1008911877768216629),(1252,21270183525942279616141571412040581142),(1254,16644472873),(1255,2596440612436530886939045869641750),(1256,9298059818841827450941),(1257,1134993975838171159),(1259,9298185943824139460677),(1260,140202162528415),(1261,7969898772232433639560),(1262,981897982156210240),(1263,1010191111469124477347149619227),(1265,869298644079050780),(1266,14020102025497213886493),(1267,106114952101916),(1268,37480722203628425615786028),(1269,37480722203630075017445425),(1270,999917329072070806),(1272,1148545463832150192),(1273,13134568226422474448964),(1276,1071984270166909129),(1277,140203236450505),(1278,108312969494662),(1279,140203236507838),(1281,1135012667871666273),(1284,981902380337037398),(1288,10478448742390829391892),(1290,102762421346446116274118676),(1292,12987449133546267705432),(1293,70126220906306276918108296),(1294,8523368657784785150088),(1295,1117012568382709880),(1296,9372080983420290474079),(1297,316951038063953034124936806460),(1298,38388006895682650980712479),(1299,2941239),(1300,14093889002893577404478),(1304,7822068058931142991945),(1305,15348127970173423124560),(1308,13208337187768711561257),(1309,574473094970082794893887996036),(1310,13023815695588877959188),(1311,65289669010057028514799751),(1313,115457138711705835902189662),(1314,17114316975),(1319,108203214755541699263078479),(1321,1765480330611507246),(1323,106390194929467784755273759),(1324,1148538315999994054),(1326,140203236335814),(1330,3088737),(1331,13909421545661928276056),(1332,106390195037559124554063901),(1334,113643749955258445078397001),(1337,1031427680908943508),(1338,63140865368410444705342629295335899156),(1339,113643749955258445145481289),(1342,139102986404013),(1343,13023977843319620042840),(1344,316950432568012046783952347196),(1345,2596440612436604691930289309130774),(1347,106390194929469984315351057),(1350,140202632265903),(1351,981888633220071579),(1358,140202162692255),(1361,14020097521897586565149),(1364,119859720708242),(1365,2596405950115430896283651173130248),(1367,1139540462862344349),(1369,972888031773245588),(1371,118761685901462),(1374,140202632405191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d642e885c50f51 0x63c0c8828a8eb3 0x95c3c481408517 0x1d7e10b81088283) (w 0x264a3b3c3d30fad 0x5a44de446188c2 0x1d9410f880c82d3 0x1dbe1bb830e8edb)) (q (w 0x1ea23d9c2150f51 0x8643be445588aa 0x158412587c58ac6 0x1fc23e7c24b0bf2) (w 0xf443b347c58f8a 0x1d9610f87648ecf 0x10761b7841d0911 0xa5c241826504bd))) (q (q (w 0x966190825884bf 0x622157c2af0b4d 0xfcc559432189de 0x13d4108881c9017) (w 0x17ac0dd8a52903b 0x84640e8211137a 0x1e7240ec4cd0f39 0x1e52411c79f0982)) (q (w 0x1ee2415c79d099a 0x131c3bd482d8432 0xb3c2ee48438f0a 0xdf4006484b8c1e) (w 0x114171486586ee 0x1a82434c4b5096e 0xca431f486f80a6 0xf3c3f048718bb2)))) (q (q (q (w 0x86c084487f901a 0x163c13985aa911f 0x1efe02e87be9127 0xf961f282b711e1) (w 0x13da44ac4ef11e1 0x8d441744f7855a 0xce40364897852e 0x9e40b582d080db)) (q (w 0x24ec2cf42798aee 0xce6214888685a3 0xbda2cfc11905c9 0x18e410e8795127e) (w 0x20b641685830d62 0x20b422a85c7130d 0x171e10c877a88ab 0x171c1ec857108a9))) (q (q (w 0x264c1de82c10ac6 0x157c09b836b0772 0xce4214831f091e 0x115610e87988853) (w 0x10a612581370852 0x1ffc2e3c2b311e1 0x263422c88cc905b 0x4dc19c882d0772)) (q (w 0xce618f824b0852 0x15843cb821d0bf1 0x29f219cc339026e 0x92c3bf442984ae) (w 0xb541de48878efa 0x22be15689f2913b 0x227623183e31139 0xfa6504824b07d1))))) (q (q (q (q (w 0x20c245ac38106a1 0x12d2466c7cf0b82 0x1ea16ec52b05ba 0x1cba08ec11d06ce) (w 0x16821b3c4fb008a 0xc43cc452b89fe 0x15262a4897091af 0x23aa437c05b10dd)) (q (w 0x11ac1a848e189da 0x158444348fd88de 0x241e10e8662910f 0xbda196c3310659) (w 0xcc652782c5858a 0xb92487c2190f91 0x28f423f491586b6 0xbae175849c923b))) (q (q (w 0x462231c4630231 0xa04130492b88be 0x1cda497c22f031e 0xb2c14f4931884a) (w 0xab417f82fb0c76 0x92c20b8834926f 0x213444f83989277 0x156c3fa489f9142)) (q (w 0xd8a4a1c8331283 0x107c2a249498b96 0x1fd42b4820292a7 0x172c4a942039286) (w 0x18162ab86049287 0x288a4a9c0c30785 0x324adc5c10892 0xd42446c88d05aa)))) (q (q (q (w 0xd76201835d067a 0x1e12201c18f02c9 0x13124afc78303e6 0x1a8a344c5730d12) (w 0x1dd24b8c0c70186 0x31438c4989824e 0x266e10d8756931f 0x22d24d0c3ed0efd)) (q (w 0xbac43a48b586f2 0x1ae435f86850cfa 0x19a42a042eb8922 0xe643d188a109fe) (w 0x150615685c10b0e 0x1df42a0838b1341 0x7ac2ac855b0f06 0x107c2768585078e))) (q (q (w 0x1c4d047a39182 0x171c3d18780934f 0x16141fb89a08f47 0x2686460841708a2) (w 0x145c2a085470d5d 0x105c4d0878508fa 0x15642ad87830efa 0x1bdc090871908a2)) (q (w 0x7ac2c283c70f46 0x23042e3878109da 0x269c3be45418f16 0x1e1426187870ab6) (w 0xadc2ac878303c2 0x15063c585410f1e 0xdcc3d1c1350db5 0x17fa4d0c5c70f02)))))) (q (q (q (q (q (w 0x4d434686db0c72 0x17fa4d3c517098a 0xe0c36d8481123e 0x23f43c485130a7a) (w 0x269c2da85b7087e 0x1dfc1f685850a66 0x242c20b895703e6 0x1e144d0855b0efa)) (q (w 0x15640f087830ea2 0x171c3c082e91182 0x156c3be41f38eae 0x2562289c8c1010e) (w 0x1e14344853384f6 0x1dfc1f6858509ae 0x145c2ac87830a26 0x1e3c2e085870eae))) (q (q (w 0x23042e3878103e6 0x5f4316893689af 0x18f431c86cd028e 0x1a2c104884d113e) (w 0x131434486870d1a 0x82624884cb0ae6 0x251c0a3817d126d 0x2284426889f0c6a)) (q (w 0x1c6442886c90d96 0x1e1c1048519024e 0x7cc3c785c10b0e 0x171c3c084171216) (w 0x255c3ab84cb1182 0x1244174855b0efa 0x22ac2ac87850f06 0x150426b85c70f02)))) (q (q (q (w 0x48c3bd41478f16 0x105c1c588a282fb 0x1e2c0a3817c83e7 0x1e0c26184b8828f) (w 0x5f63c38559000e 0x8262ac81e112bd 0x16da25cc17d0eae 0x15fc4e644c58502)) (q (w 0x142a289c14709af 0xf6c4a1451986fa 0x18f60318a1c8a83 0xd74344c89912e1) (w 0x19e432288a70c7a 0xf842b287b90e7a 0xb844b883c28c7b 0x23f41e046cd8d46))) (q (q (w 0x167e2cf8a588ea3 0x1df2451c5410db5 0xf9c1f8877f0062 0x17142da878e87e3) (w 0x22ae1ec88c6914f 0x12d625f84b51085 0x242e204836b06c5 0xddc25a877b1156)) (q (w 0xd7c2468781114e 0xd7e1ae835b0ae2 0xd8a1bbc48d0f01 0x10241b584b58ae2) (w 0x1e04215877d07ae 0x11d2455c35f00a2 0xe2403d803502ee 0x27642898757026a))))) (q (q (q (q (w 0x1e3c3ba85290a46 0xd742e285d1114e 0x1443c0833d110e 0x56439e435f86be) (w 0xf041de897105ae 0x7ac031818907d6 0x12fc2bf89cd0eae 0x22ac1ae8625110e)) (q (w 0xd7c45584e306be 0x13ec1b382e282b3 0xd7e42187b905c7 0x229e10e812f0ee9) (w 0x10e624681590872 0x10e4455c4271169 0x1dd40908718923f 0x13ec3c7821d0cf6))) (q (q (w 0xdac1a8843b06b6 0x5643c6833d0812 0x1dfc48f878107a2 0x1ee442184390c7a) (w 0x1dd409587188243 0x218c2d5821d04f6 0x161c224847f0cce 0xc7c1af83890f1e)) (q (w 0xcf4204836b0242 0x5643c685cb0ade 0x1dfc48f878107a2 0x1c62090c4390c7a) (w 0x2d409389670896 0x276c1d382c11016 0xe54174887b0f02 0x8743ba83a300c6)))) (q (q (q (w 0x4843c083d10b96 0x247c0ac878d06d6 0x48621c863d0efe 0x484095c9cd0ead) (w 0x264c3c741218afe 0x10241b583630ad6 0x1e042e5812106ba 0xc7e0ac878d091a)) (q (w 0x1dfc3bd86450ef9 0xc7c1e883db07ae 0xc7e1ae848d0f02 0x63c0bb84750255) (w 0x236a1adc57f104e 0xd6c3c7835f88a2 0x31438c821d0eea 0xdac4f682d90b96))) (q (q (w 0x1e3418f835d0812 0x1dec3be83bd02b2 0xf441ed83d70efe 0xd6e1bb83c706ba) (w 0xe141c4c9490f01 0x5643c6840906d6 0xc7c3c2856d0242 0x48448543a386b6)) (q (w 0xd6c18f87850ada 0x24ac48a43a786ee 0x1e3c24588b514b2 0xe9c2e585bf0f02) (w 0xe8c18f81590f1a 0xdac45583888747 0x15b40ac878d0812 0x1df41ad831f0f0a))))))) (q (q (q (q (q (q (w 0x4841d1877f0062 0x5660ea86108243 0x1e2c2c285310b69 0x1dfa0eac35d0242) (w 0x102445d83ed0972 0x156c3be81210f16 0x756090878b03aa 0x238a18fc26d1451)) (q (w 0xd640df8239047e 0x44441f85ad0ae6 0x199c300885310c6 0x9c424286730cd2) (w 0x8e62c385cf08a2 0x199c43180f51181 0x31433d871881eb 0x3d43bf83ed0782))) (q (q (w 0x8fe46085cf0912 0x2d406282390e31 0x8e646087870782 0x1dfc22480f50909) (w 0x173c11f83c70472 0xdac0ea878f1182 0x1e2c1bb835d0812 0x3d609081470eea)) (q (w 0x10fc228898f077d 0x87409a877483ab 0x8fe38e86db0473 0x1a421acc5610f19) (w 0x68c4f485070a3a 0x7e21adc49d0942 0xdac09581f989de 0x1e3444383eb090e)))) (q (q (q (w 0x1e2c2c186b10cde 0xd762bb88411182 0x1d5c1d6821d0561 0x255c1ae8781139a) (w 0x1e2c13d85ad0a2e 0xa9c24a88411182 0xd7642083588563 0xd6c1ae82b10ef9)) (q (w 0x16b444987870eee 0x9ec2d5858d0a96 0x1e2c2c186a9109a 0xac62bb88411182) (w 0x212415883031191 0x9ec2d5854b0f1a 0x160c354884d1142 0x15dc42088c10f16))) (q (q (w 0x1c6407386f68563 0x10fc2288419080e 0xf5c2e284870912 0xd6e47e899281cf) (w 0x8744fe88eb0ee9 0xfac031813b061a 0x23043c5888705ae 0x12fc33c80570b22)) (q (w 0x157c2c888c10f16 0x1644460878b0b06 0x148c422835a80af 0x39a1aec887097e) (w 0xf5c02b86b10cde 0x1e041b580f510ca 0x22c4031830f1476 0x18f43be84bf07d6))))) (q (q (q (q (w 0x15ac44382d70cf2 0x1e2c39e835d0f1e 0x1e2c2c085911182 0x15e2af85911182) (w 0x2304073c21d0f15 0x27f4186435d8b22 0x7c60f8822c86ef 0xf7a116c0a10d45)) (q (w 0x62c3124389862a 0xf8c028848e8747 0xe9e4438781070a 0x23043c583d7118d) (w 0xd744c443ad8b22 0xf7e53488c686bb 0x160c35388630561 0x15c1d684398b8a))) (q (q (w 0x1e0c16b87850ada 0x10fc1ae87190abe 0x1644460878b110e 0x1644460878b1382) (w 0x17440b0868c8877 0x39428b877510ea 0x1e0c02b84ef108a 0x1e142b682c10abe)) (q (w 0x23043c5888705ae 0x122e287837d0b22 0x144c3ba85d10a85 0x15b402b848b0eae) (w 0x1e2c44382d70f0a 0x122e1d685911182 0x1df424583a30ded 0x119447e85610f02)))) (q (q (q (w 0x221c21f843b0f1e 0xe8e2c888c10f16 0x22a43a781d70635 0x9c41a58747090e) (w 0x6ec2da878f08a2 0x21d41ab84af0a2e 0x213434288630cde 0x1aa435386b10c52)) (q (w 0x1ddc2e885830d66 0xb0402b82e90f0e 0xb5c3c284910ada 0xe9c1d6855f0f06) (w 0x1e2c44382d50746 0xd7438c85911182 0x1e3c22884388377 0x10b42d18511104e))) (q (q (w 0x3dc12c818b111a 0xb5c3c2856d00ae 0xd7438c855f0f06 0xb541d183a7075a) (w 0x1644460878b110e 0xf7a0c5c1bb0eea 0x145c2da878f08a2 0x1ac4342866f10ea)) (q (w 0x1e0c02b85830d4e 0x1e142b682c10abe 0xe8c1d383ad05ae 0x23043c5888705aa) (w 0x1bdc1ae87190b22 0x13bc072418b8316 0x87c09080e58eae 0x209c0a085110b46)))))) (q (q (q (q (q (w 0x1dd40c585c50f1e 0xb541d183a70376 0x1644460878b110e 0x62c45888f08317) (w 0x62c1de41bb8f02 0x75e44383eb110e 0x10b42d180eb09c1 0x3ae127843506a2)) (q (w 0x143c312851301c9 0x1e3c0eb88fd06fa 0x1644460878b110e 0x7561f581d481cb) (w 0x1e0a0ebc3ad0375 0x160c35388630562 0x15c0dd85c503ae 0x1e2c072856b0abe))) (q (q (w 0x221a02bc5911182 0xf0c02b8719018a 0x221c1f5818b110e 0x62c0dd80e503aa) (w 0x11bc2da4057910e 0xaa44b140e58a4e 0x1dd413786108317 0x16b42d38aaf0b1e)) (q (w 0x102420c83530dee 0xdb4349847f05ee 0x1ddc4f48507089a 0x1dec1ed856b0f0e) (w 0x23043c585c500ae 0x5320ddc4ff0b22 0xbc2ee8607043e 0xe8417f82f7003a)))) (q (q (q (w 0xc0c20a863b071e 0x1edc24e81a30376 0x1a9c431884d0eee 0x25cc358866f0c72) (w 0x17142c186a91142 0x1dec1ed84cd0ad6 0x1644460878b00ae 0x6ee15785aa805f)) (q (w 0xc16982f708f6 0x17cc3158695013a 0xe2eb863f0bd6 0xdb42d3835305ed) (w 0xb4c17d409d889a 0xc31580010032 0x24b420c809d0c7e 0x153c248818b128e))) (q (q (w 0x255c4b9802f0a96 0x221c1d587870eee 0x1a9c43186a91142 0x17142c186b10c72) (w 0xf6c3c184cd0ad6 0x23043c580570ef6 0x270446480018b22 0xe2c888c10f16)) (q (w 0x119419c88b5091d 0x1e2c44383f100a2 0x1892017c5911182 0x143c2d180518282) (w 0x23043c580030f1e 0x23f42cf409d8b22 0x15c04e835106b6 0x276001878f110e))))) (q (q (q (q (w 0xdbc1b689e90bdd 0x17442c183630d52 0x14442d181410eea 0x101c07981970332) (w 0xf6c266877707fe 0x16d429480570ef6 0x1e2c4c987850ada 0x3ce20c85911182)) (q (w 0x17bc147897313d5 0x1aa41b686291142 0x17442c183630d66 0x168c11b81410eea) (w 0x106407983510a1e 0x1e14075856d0dee 0x16e44c9852904ca 0xf6c26687770b6a))) (q (q (w 0x23043c580570ef6 0x1443c540eb8b22 0x143c2d185911182 0x1df44ab80eb11fa) (w 0x1e04443809d07c2 0x1334001878f005e 0x1e2c3c180570ef6 0x29da028c5911182)) (q (w 0x228447789470a8e 0x133424186690cd6 0x16cc29e409d87b6 0x5043ab88d103d6) (w 0x2742e887750a26 0x1dec21f88fd0a1e 0x10243c7888700ae 0x1644460878b0242)))) (q (q (q (w 0xf1406783bc81d7 0xb041438874819f 0x4d436d8373019e 0x1dec1ed84cd0eea) (w 0x221c2da851700ae 0x1e3c4c987850ada 0x3ce2c888c10f16 0x17bc44f89731221)) (q (w 0xd34354836f1142 0x174404e858306c6 0x264c3c2856d01e6 0x10ac3be895701d6) (w 0x1e041ed80510812 0x1ddc001878f005e 0x1e0c02b877b099a 0xe2c888c10f16))) (q (q (w 0xbe226836d08fd 0x1e0c4ab889f0d51 0x12fc273814314ee 0x24140c381810ef6) (w 0x239a028c1eb028e 0x210c53f409d851a 0xf843be40eb80ae 0x122421f84190e8a)) (q (w 0x1dec1b980eb0e3a 0x1502075c14700ae 0x1b62079c77b1086 0xd4059843f0c7a) (w 0x1e3420f80f30ec2 0x3c09a86db01d6 0x10401e81730012 0x27407b81470ae2)))))))) (q (q (q (q (q (q (q (w 0x3942af8002806b 0x17143c6878f007b 0x51c01a80eb8b96 0x9944684035813a) (w 0x249c30f82370426 0x120c2a9854d0ce6 0x1e342e5841f139e 0x1dfc443844b017e)) (q (w 0x51c2b88167006a 0x45c3bf4035813a 0x1c6401a83c707a2 0x279c04e8147024e) (w 0x48625f8902806b 0x221c2b789430f19 0x1dea0eac3db0efe 0x51c1d581d5120a))) (q (q (w 0xb64079835883ab 0x2cc2b883c30d9a 0x3c0a380c701b6 0x279c07b80530012) (w 0x4d436d828d11ce 0x1dfc09081d48167 0x279c01a80530166 0x4d436d828d11ce)) (q (w 0xc072878e8167 0xd8c3c680038b8a 0x1e14421856d0a82 0x13f419d818102a6) (w 0x1dec1b9814703d6 0xf841f5877d0832 0x4841e381d50efe 0x239c09a86db0166)))) (q (q (q (w 0xa34029803513ce 0xb841e140358012 0x234202888c8167 0xad4344895313da) (w 0xf0a072c3dd0752 0xf7416c80f7818e 0x18c09541218ef6 0x16c2ad812a83ab)) (q (w 0x10fc24141d792e2 0x160c358866f0782 0x10242b8863d0b96 0x11442e286d8849f) (w 0x1e3421987510f1e 0x15c431e83e1049e 0x8744c4424f8812 0xf6c0ea877a84b3))) (q (q (w 0x15fc0eb89b9049e 0x1a8c05080e503ab 0x3963bd812100ba 0xbec31b866d047d) (w 0x1e34160843f0b96 0x158415383c30782 0x1a8c05081d50752 0xf6c31e804907c2)) (q (w 0xe41e1412181ca 0xbf211fc3e103ab 0x1e34160843f0b96 0x15841b983c30782) (w 0x8fc09080590db6 0x1241f080e507b6 0x1e2a02cc9c10c7a 0x75c02c80e58ab6))))) (q (q (q (q (w 0x48645380e480b3 0x1dd409a88a311cd 0x8742b881210dee 0x4861ac80e50c7a) (w 0x3d426b81f90ead 0x4843bd86890576 0x3d61f0897101ca 0x1dd405680350d45)) (q (w 0x8742c580db0eae 0x3d402c83e1139a 0x295a02cc0e50afe 0x17044b640e586da) (w 0x1bfa07ac587083e 0xdda090c77b014e 0x4ee1f5813b05ae 0x160a0ebc4a70421))) (q (q (w 0x14c0d441f9899a 0xfb42ae81330012 0x1ffa099c4df07fa 0xe720d4c7f10496) (w 0x1efa108c38d0822 0x8ac0c6423f87e6 0x232c1978332831b 0x18e43548853065a)) (q (w 0x16fc2b585830d62 0x10f40de8a42849f 0x4760e6811c84df 0x1b20e6c76710fd) (w 0x139428c406d834e 0xa1e2df859a834f 0x6320c5c3d50315 0x13d4471418d89e6)))) (q (q (q (w 0x7ce1e481f2855f 0xd7a158c2ad113d 0x173c3c842d38b82 0xbae26182ea85ab) (w 0xbf639584c10e51 0xbfe41084c11031 0x261a181c38513e1 0xe5c1d9431b843a)) (q (w 0x10941cc8649109e 0xa9c16081310df2 0x1e7426684dd0946 0x11e43d3831b0ace) (w 0xe2c12580310ade 0x4dc10e88f1079a 0x206426787708637 0xcce47c87fc865b))) (q (q (w 0x6ea19cc7ad0f51 0x102c34d831308a6 0x170420f88668377 0xd2e1b7894a8677) (w 0x1e621a6c19b093d 0xd463d287970636 0x1d3c0de834f055d 0x172c4d2832508fe)) (q (w 0x15c42a086e2864b 0xd3e3fb87d50e06 0x1cdc2a085670dcd 0x45c2fa43578ae2) (w 0x15c439b880502ae 0x15c42a243598d42 0xd641ab86d306b7 0x19bc1da8a6886af)))))) (q (q (q (q (q (w 0x1f5c2b885830d62 0x7d41ab81210c8e 0xc41a7809f0156 0x45c0c04121814e) (w 0x7ac4688789029e 0xd3c09085cb0d42 0x27c05380ab0062 0x3540698135026e)) (q (w 0xd3e3c488d08243 0x1f5a0f1c4bf03c6 0x48441b835787b2 0x34c09b80af03c6) (w 0x1e403a807c8243 0x434088839901c6 0x195c3eb86011142 0xec409180930cbe))) (q (q (w 0x1b9413d80bf138a 0x10941c58809026a 0x4dc382824b101e 0x221422d8575025e) (w 0x30c06386a083c7 0xd76055820686b3 0x12aa1afc2b30ee1 0x24b21bbc38b1116)) (q (w 0xd7a1bec38b0796 0x4dc484435f8d5a 0xd7c18d8830872f 0xe7610e883086bf) (w 0x1ccc4e98419139d 0xe2c09781270e22 0x20c42e2856f0792 0xe743d3835f101e)))) (q (q (q (w 0x242441843a3906a 0x226c2868788874f 0xbfa1d6c1eb0dfa 0xdac2b3853f0a46) (w 0x199c0f5878d0902 0x1dac4c1884f0132 0x274c388844b0832 0xe9c093812f0e66)) (q (w 0x15bc1af880f0792 0xe8c4188031097e 0x148c262817485ff 0x20841b3872f1212) (w 0xbfc3b8832d0992 0xbfe41880310746 0x15fc439875f0f19 0x106419b432d85fe))) (q (q (w 0xb3c06087aa866f 0x140dd43a38afa 0x259441c82c305de 0x228442788630316) (w 0xdcc24386690cce 0x11242ba83c90716 0x25941788480800b 0x1924450884f0cd2)) (q (w 0x25920c5c4490792 0xe6417782f3114a 0x11241e4838b0316 0x106404c885e8317) (w 0x4bc093871113a6 0x208426180c90f4e 0x15640f087e31032 0xd7c40788290246))))) (q (q (q (q (w 0x1e9a0ddc2ff065a 0xf2441480c90966 0x20d42248575065a 0x3261af880f0376) (w 0x172437a80bd0009 0x1e9c37687c30e66 0x1c44097812d023e 0x20a43f1818b0832)) (q (w 0xd7c40783c90f96 0x6ec41a80c90246 0x230c17f400585fe 0xb5c0304005800a) (w 0x31c061866480c3 0x3264328308817b 0x9a0c5c5670f79 0xb64031815709de))) (q (q (w 0x20041f5809f0cca 0x2ac2b487f3000a 0xb0e29a89f88377 0x13bc14480250312) (w 0x9416b8288804b 0x31c05e815509de 0x1440083eb0ec2 0x9603185690fe6)) (q (w 0xdac1538a031239 0xc341eb841903d6 0x13bc4078189061e 0x157441880630dbe) (w 0x10fc0538711011e 0x27c33282d9077e 0x200405580bd07d6 0x6ec2b487f3000a)))) (q (q (q (w 0xa444844025804a 0xa542e941bb8b6e 0x6ec15f8909130a 0x101407841bb840e) (w 0xf0411881030513 0x21840dd80c3011a 0x15a43f980051002 0x45414441bb840e)) (q (w 0x23411881030782 0x1440080db057e 0x40e10385690fe6 0x1714510854313c5) (w 0x3141cb880f1212 0x62c00288010206 0x1fcc01287e307b2 0x20d42b582070ad2))) (q (q (w 0x171453b41038376 0x288453441158ad6 0x15a43f989e3024e 0x8c62e985b68377) (w 0x261414882950376 0x20d20ddc2071212 0x17144c28291148a 0x23bc3d842a79406)) (q (w 0x36415381bb0cd6 0x81c08183e7101e 0xf640c580051002 0x15a43f980250fc6) (w 0x1c4420c84b48207 0xf6409a812f0f86 0x940c589090fc6 0x2342153c5690fe6))))))) (q (q (q (q (q (q (w 0x209c3c4846b151e 0x1714093812f106a 0x2340a782a71406 0x40c0aa8665017a) (w 0x15a43f980051002 0x2f41cb880e817b 0x242419b82b0817b 0x6ec0a181571032)) (q (w 0x62c35486b10cde 0x203c01287e307b2 0x31c02980db07ce 0x1fcc0028801017a) (w 0xf640c587b10ad2 0x15a43f980250fc6 0x10fc1588a328207 0x53c0ab88271032))) (q (q (w 0x5bc38641bb8286 0x1f0c38884190376 0x4d4097883503d6 0x203c0818a030b8a) (w 0x31c02980db07ce 0x20040c583d9017a 0x1f8c2b487f3000a 0x157441840bd804a)) (q (w 0x275a05ec0bd0207 0x1f8c1ec88df0ace 0x1f0c09a8908854f 0x1574418808f054e) (w 0x15a43f98419004a 0xa9e05e80a70e22 0x1d144eb843f1159 0x6ec0c4818109ce)))) (q (q (q (w 0x4d40f588350f86 0x10641538a030b8a 0x1c4404780051002 0x27c33282bf014e) (w 0x62c05e80d50156 0x1f8c2ae883107b2 0x962b487f3004a 0x4dc3d3855d0739)) (q (w 0x1f2012c025101e 0xe841cd838d071e 0x96012874280fb 0x2f61f380c3136d) (w 0x1c72012c0250205 0x1ffc3ea8a6d14ca 0x136c27684ef0ff6 0x140c0d082868207))) (q (q (w 0x120a0c5c853109a 0xf44358866f081a 0x1643bf41a18892 0x6ee1eb83d10efa) (w 0x2352143c4db11e1 0xadc4cd42a788a2 0x51e2bf81470eea 0xfb43bf82090ef5)) (q (w 0x51c1fa877d082e 0x8262e387811182 0x1e0446080870ef5 0x1dfc1fa877d0b8e) (w 0x1d5a15fc14707da 0xafc3c7820902fa 0xfb41fa877f0efa 0xd2a0bec77b028e))))) (q (q (q (q (w 0x5f2104c4e90cd2 0x16720a3c14707fa 0x16fc2c388cb031a 0x15b41ec8a6c82fb) (w 0xafe1b68486831b 0x106c23f832f0b31 0x202c11f822c85df 0x1b6c228871c845b)) (q (w 0x6ec09381350e32 0x8fe0a3878b0b8a 0x84a095c1470255 0x1b2c30f891b10ba) (w 0x214413d82f18da2 0x59c05a81270e32 0x7ac47b8475045a 0x6ec2b8821d0eea))) (q (q (w 0x51c3c580570f1a 0x1e0402c877f0892 0xae4201422d8256 0x62407c81770576) (w 0x13bc0f5803508ea 0x18c1ca82e910f6 0x1dd4095822d0573 0x51c3c58059043a)) (q (w 0xbfe13d82a6845b 0x8743ba81270e32 0x1e2c2e281bb0ae2 0x1df420b8587028e) (w 0x15c3c68781045a 0x8742998774845b 0x8fa184c1470f16 0x160c358823f8cde)))) (q (q (q (w 0x1e042e281bb0ae2 0x8743ba822d0ef6 0xa9a196c1470f16 0x6ec2b889590b0e) (w 0x1dd418487810b8a 0xa9e0a3878b043a 0xcb415384e30f19 0xa9e11681470f16)) (q (w 0x1bdc3c68aaf0c49 0x10243be84170832 0x1e2c02c8781054e 0x1424000432d828e) (w 0x1df419684170f1a 0x602c8781054e 0x171421e823f0d9d 0x1dec10e87750892))) (q (q (w 0x51c3c588870f1a 0x1e0411680010efe 0x51c12c878a8003 0xc24000422d8e32) (w 0x8fe45386f68003 0x221c3c68781083e 0x9660a3878b0756 0x15343c289ab10ad)) (q (w 0x2fc22589cf0d56 0x6ec2b881eb12b2 0x172c000878f0256 0x1e2c1d588870f1a) (w 0x189412c8781028e 0x39a153c1470f16 0x1bf415c40e7828e 0xe2c42b877d09fe)))))) (q (q (q (q (q (w 0x15c40f589cf0a9a 0x43c7812b0376 0xeac443878d0b96 0x1dec12c81470f16) (w 0x8b422580bf054e 0x51c3c586250f02 0x172c0dd8a66845b 0x1e3420b81470f16)) (q (w 0x1643be878100ae 0x5da12cc22d0efe 0x4bc028829704c6 0x1e14260886b03d6) (w 0x1df420b80010f1e 0x1dfc02c85710b06 0x8743ba8035045a 0x1e343c085cb0376))) (q (q (w 0x14609581470f16 0x14409d88470311 0x87425f8775006a 0x1e342e582590b06) (w 0x6ec2b8805700c6 0x43c7812b0f02 0x51c3c5822d0efe 0x210c1d6862480a3)) (q (w 0x4ac0a3878b0f72 0x15e02880010f1e 0x1443bd871d0f45 0x15c2c186b10cde) (w 0x1e2c2b887810376 0x3ac0738775028e 0x1dfc3c081470f16 0x8fc3c54051845a)))) (q (q (q (w 0x8e43c54057828e 0xfac1e040eb828e 0x14421f822d0efe 0x7ac26d89f08473) (w 0x157c0018362847f 0x8fc07988430f1a 0x15c407586db06e6 0x10640a3878b0376)) (q (w 0x1dfc02c877d00ae 0x1dd40958781045a 0x1dec000878f01ce 0xeb442140038472) (w 0x1e342e583630f72 0x8e4001836b007a 0x1e3c09581bb0ae2 0x10640a3878b0002))) (q (q (w 0x1dfc02c877d00ae 0x39c3ba8781045a 0x16c0a8897a8007 0x209c0c7800312e2) (w 0x39c3ba803503d6 0x1dfc000878f0256 0x6028843f045a 0x2740a386250f15)) (q (w 0x1c0a000c00108f2 0x2572001c7f702c2 0x48201ac8030c1a 0x53c10380d30642) (w 0x15c42e580350f12 0x107c13281eb07ae 0x158c012828d11d2 0x15a43f3812f0e06))))) (q (q (q (q (w 0xd42ae87fe806b 0x14aa01ac8d1024e 0x40c00185390d82 0x200c00f8529087e) (w 0x172c3f3883d144a 0x1c942b486e3083e 0x4dc09a88e90522 0x8dc0f5828d024e)) (q (w 0x1ffc2b882530e06 0x9401a87ef0aba 0x86400040038ac6 0xf63f78000806b) (w 0x201ac5630069 0x172c3f9405184aa 0x28c05840578f9e 0x24ac231801080b3))) (q (q (w 0x28e20c87f2813b 0x2ca058c46f1385 0x153449440e7818e 0x19a445082431272) (w 0x1c82075c4170912 0x157439d40f38246 0x105c450839b025e 0xf1c1c5824b000a)) (q (w 0x21e445b83fd10ee 0x2fc1d886570afe 0xf1c09380f30896 0x15f443b838b10f2) (w 0x233a079c57f116e 0x1614276857f06d2 0x1fca079c12301e6 0xe6a081c801000a)))) (q (q (q (w 0x71c0bb4121882e 0x170422481f28257 0x58623583c0828f 0x8d20c7c42f1179) (w 0x1d820ddc1970f12 0x150a0e3c09f0186 0xc6c38041f387ae 0xfbc0c7422d8e06)) (q (w 0x19bc1778324831f 0x1ac40d0885310c6 0x91411e86a90d4e 0x15ac1e8867f0b06) (w 0x68620f85870b8a 0x1c020adc15b06b9 0x248a11cc417083e 0x8843cd423f8836))) (q (q (w 0x95451280248443 0x24043ef4255846e 0x19c4508808c84b3 0x2384068805b01ae) (w 0x145412181ff0286 0x1ecc000812f0e26 0x251c32985e70bf6 0x1564099881b02e6)) (q (w 0xf1c12580050716 0xfec408893b03de 0x15741fe87e50002 0x482068c4971006) (w 0x92c002838b0792 0x1dcc2ae899081af 0xfb44c640d181a2 0x2068c0d10267))))))))) (q (q (q (q (q (q (q (q (w 0x3444a042a78aba 0xa9a15cc1e101a3 0x4bc3cb42ef842a 0x145c23e430985de) (w 0x16bc35c886309e2 0x784068855d0002 0x1fcc18487010fce 0x137c4b787e90aae)) (q (w 0x16ba099c55b0266 0x1c0c1568099129a 0x1564000812f0ff2 0x78406880870aba) (w 0x40c20b80f307aa 0xc2609983950aae 0x78a190c96f0fed 0x34409980f30796))) (q (q (w 0x78426f83090642 0x786177879a81a3 0xae20f1c0d11346 0x78c09984170826) (w 0xae604382b88613 0x47c4e843218266 0xd5418483210e42 0x125c1fe83c70b9e)) (q (w 0xe2c0f184170b22 0xae43ca43098266 0x125c1fe80d10612 0x20f1c1e30266) (w 0x78c2ae8799042a 0x155c08140d181a2 0x25ac099839501a2 0x1d7c00040d189be)))) (q (q (q (w 0x1fa2068c0d10aba 0x2099c96f0ab6 0xac431941e38ad2 0x15dc17f42b98a76) (w 0xc262be85d485ff 0x26a01bc0371369 0xc8620b864b046e 0xc963cb824b0f31)) (q (w 0xee2196c0f30f29 0x1194197c3bd157a 0x92c4bb8004866f 0x3e615d80f886bf) (w 0x16c2129c2530001 0x8443aa43698e9e 0xc0e26c83028423 0x17a2053c0a70001))) (q (q (w 0x1034493436b9502 0xdc442a438f8b12 0x4dc41e43978a02 0xe762b180008733) (w 0xe9e32986c3129d 0x10941d385fb01fd 0x53e0a78000875b 0x2124c2490001)) (q (w 0x2bc000425184a2 0x81e1038000815f 0x204fc09f0001 0x159c00040ab8156) (w 0x8161028000876b 0x20aac1550001 0x574000415782ae 0x57e0af800082bb))))) (q (q (q (q (w 0x20b2c1f502c9 0x21cc00042018402 0x93612680008773 0x98a010c0210001) (w 0x192c000426383ea 0xf76539800087b7 0x211dc23b0001 0x1cdc0004327864e)) (q (w 0xfc60fa840087bf 0x21fdc6bb0001 0x7d427e401f803e 0x100e23480008803) (w 0x21a1c3430001 0x7d4011425d84ba 0x9601280008047 0x20fac35d0001))) (q (q (w 0xc000435d9262 0x56e0ad80008007 0x202cc0590001 0x95400041c7838e) (w 0x6190800084ab 0xc863f880d10fd9 0x10263b182190005 0x16fc2b5887d1485)) (q (w 0x10361f18a1a8817 0x984497829503a1 0x260453a41938326 0x153416a41d193e6) (w 0xb5610e881684c3 0x104616c8a3f0785 0xc5a209c89911f5 0xad420888990142)))) (q (q (q (w 0xad60c783e306f6 0xa8c1e180cb12f9 0xad41f1809d0826 0x243a050c0a11132) (w 0x78c1d482bb0ab6 0xf8c15a80a1013a 0xf040458406813b 0x227404e801308be)) (q (w 0x16a2045c3e3056a 0x30c436409d8b0e 0x22c21784270026 0xa8c44a83068143) (w 0x2274008800d054a 0x109c21780a1070a 0xd32045c3e30116 0x155c3e240a1833e))) (q (q (w 0x67e16c8a3a8197 0x14e215ac46b0b69 0x1adc0b385170046 0xb1c225875b0047) (w 0x12441e387bb017e 0xadc09987eb0986 0x7ac27682a70ab2 0x4ce19087f101e6)) (q (w 0x1fc415b83ab0f75 0x1adc09389608577 0x16e42db843f0a2e 0x4cc3914307878e) (w 0x1f9c16383070506 0x1fac24884c30576 0x1fd41908559056e 0x1d6a099c7f101e6)))))) (q (q (q (q (q (w 0xef2141c0bf0896 0x1215dc301060a 0x1dbc4ee40058496 0x8b43874301911a) (w 0xc160018762845b 0xbbe3cc82ef0ffd 0x2382183c99f1165 0x193c4cf84a10286)) (q (w 0x124415684c3142a 0xd3620b80d10ff6 0xd321bdc5590ffd 0x4bc381809901b2) (w 0x1fdc3dd88b70006 0x1ffc3fc82ef105a 0xe3ff837b056e 0x1ffc00185571001))) (q (q (w 0x21340a282a68007 0xf5415685ff0c66 0x3cc3fc84cb06e6 0x1f9c06887fb0ab2) (w 0x1fdc09a855b0dc6 0x1ffc0018763105a 0x228450a400385de 0xbbe10f8304828b)) (q (w 0xce2182c21903c5 0x16fc408433989d6 0x172c41a434d901e 0x1c521a6c34d0b8a) (w 0xdee431884f0892 0xbda208c4490341 0x121b7c2a906de 0x1da43ff4413935a)))) (q (q (q (w 0x13dc40a44158fc2 0x10243ff441b8fba 0x109e0aa82068813 0x10ae3cc821d0ffd) (w 0xab426183070c9d 0x220c0844307942a 0x12216c4bf09a2 0xf4c0fc4087810e)) (q (w 0xf4e26188ae83f3 0x34441884170641 0x28c388442f894e 0x92c40140a38472) (w 0x11944c944338fea 0x10e62bf8002886b 0x43e22e8079021d 0x36a177c2ef0005))) (q (q (w 0x10ee06381d583aa 0x1f5a21ec2a70ed9 0x16dc1a6835d0c42 0x15c421e81810396) (w 0xa54148880d004a 0x81c1538051007a 0x2ac31187e90052 0x5b442d41cb900a)) (q (w 0x11c406f80e308ba 0x218c40380fd1082 0x1ae416b85fb0d0a 0xd742ce87d70d86) (w 0x20341de85bf0582 0x10942c383290712 0x1940128073054e 0xac11b805104a2))))) (q (q (q (q (w 0x202400b8071040e 0x4d409781270e4e 0x2ac2bb85a50c46 0x196153880c8057) (w 0x201401581550879 0x1d0a015c1cb0fd2 0xa44522407382aa 0x1cc10381cb807a)) (q (w 0xac40882a7101a 0x624084402b8156 0xae1da802a80e7 0xb5e1ec84d30cfd) (w 0x3341e1438980ca 0x16dc297852d05ca 0x10941c488110f12 0xf43eb80250e0a))) (q (q (w 0x8dc028825304a2 0x21bc010805d0212 0x2e3f4800b0056 0x8c2015c3ed0ed9) (w 0xac0aa805b03b6 0xae128803d0f12 0x2ac01584270ec9 0x1d0a015c3ed101a)) (q (w 0x1760558051084e 0x57c402835d11e9 0x336055828d040e 0x57c02d81db0311) (w 0x19fc4028109097e 0x1c14212835d05ae 0x33411b8253007a 0x15ac02e8025069a)))) (q (q (q (w 0xfb4406802b1022 0x1fa400583c71122 0x2e09b81e305de 0xae26683b50c85) (w 0x1d5202ec253040d 0x3f4035806903e2 0x1ae430085fb021e 0x161c13d859d0d86)) (q (w 0x10144138811069a 0xf407881b307fe 0x202411b82510492 0x22441b040cd81ba) (w 0x16942b585bf06ba 0x49c31183b5100a 0x8ec1ce80250fd2 0x2c09b86a106b2))) (q (q (w 0x58a06ec2ef03c6 0x1d0a07ec207069e 0x37440880fd029e 0x10940668207076a) (w 0x221409a86230dca 0xa3403888ed024e 0xe74012823b0fd2 0x78c09b86a1013e)) (q (w 0x4dc032800b05de 0x1d0c1da80888017 0x23bc0c687d700aa 0xefc21f88410d96) (w 0x201c2df88850012 0x1fa4153880d0166 0x218c04e4065818e 0x1a9c13d823d048a))))))) (q (q (q (q (q (q (w 0x634263867f049e 0xb0416c87d707b2 0x16fc059880700ca 0x22140638071084a) (w 0xa9c406856b0c46 0xe7401240658fd2 0x6ea032c0650113 0x14a40c9409d83be)) (q (w 0x23b40288251007a 0x53c0c040b3851a 0x1e24149821f0212 0x11401f80b3112e) (w 0x58455480f70072 0x31c00780651022 0xbbc00582a7101a 0xe741a6403983c6))) (q (q (w 0x22cc42686a9031a 0x53c4028789055a 0x81c0a187e907ba 0x33a01fc7430522) (w 0xb840638047023a 0x2ce0b9874280cb 0x4d401f880700ca 0x201201fc2a7101a)) (q (w 0x203401f84cd076a 0xbbc00581e3054e 0xe406c80d51122 0x87c4688108807f) (w 0x25c049887080cb 0x239432e87cd127a 0xcc4235846f0bf6 0x1a1c54686830d02)))) (q (q (q (w 0x124415888b30c66 0x55c0a18805055a 0x204410f810902de 0x940d984250cfe) (w 0x8dc028803d052a 0x1c440384c700ca 0x188c4428809005a 0x20342b881350dca)) (q (w 0x73c03d4065854e 0x2cc02382df097a 0x1941708135024e 0xf1c44880d9007e) (w 0xa9c40680c70072 0xbbc00581e30fd2 0xe60f581088017 0x1fd2005c1370015))) (q (q (w 0x17201fc72310a2 0x9440ad4047814e 0x15b409087ec80bb 0x228447785830a8e) (w 0x1962e586690cd6 0x172c09a8a3106c5 0x1ca420c87ae80f7 0x11e4150881b0e0e)) (q (w 0x1ebc39040b387ae 0x3760af81f4819b 0x3ba07bc43f0df5 0x120a07ec47308d6) (w 0x234c51d406580ca 0x13bc47583b502aa 0x43e0e383eb00c6 0xf407b84930e99))))) (q (q (q (q (w 0xd3c4138239046e 0x940a78157025e 0x78c0878837073a 0x81c06a8744807b) (w 0x10fc00f82910256 0x160c358866f0906 0x12fc26d82390ae2 0xf447580470302)) (q (w 0xe7401285cb03d6 0x78c177810f106e 0xd6a00fc00b0e86 0x1984352802b082e) (w 0xf641b85cb0c8e 0x3c4172827f1135 0x3644a98161156e 0xf4061823b025e))) (q (q (w 0x49c00f805300be 0x78c087839d004a 0x7e17787430016 0x8dc11c84bf01ed) (w 0x109c097882711d6 0x2ac02e815500b6 0x940878837003e 0x1d0c0f182ef073a)) (q (w 0x251c3f2401f8016 0xf6328881b0fea 0x139c11c867f121a 0x23ac0238237097e) (w 0x20dc0558155084e 0xf206cc5cb03c6 0x9143a7403d8cfe 0xe3415484ad13ca)))) (q (q (q (w 0xb24383881b1026 0x22841ef839b0742 0x1a9c34286a910a6 0x172c038807b0b06) (w 0x187414f407b8472 0x161c210862d005a 0x1f6c323839b0742 0x1ec45f87e50fb2)) (q (w 0x8dc103808f013e 0x214c431832b007a 0x160c35486a71142 0x136c27381670ae2) (w 0x20dc0f588eb0302 0x43c06c85cb0b22 0x78c11c801f05de 0x1f9201ec00b0e86))) (q (q (w 0xf7c059407b819a 0x49c03d803f0b96 0x1a9c35888630cde 0x8e42e588370b06) (w 0x43c01e81570ae2 0x1d0c00f82ef03c6 0xbfc3bc403d8016 0x55c3ae8587024e)) (q (w 0x8e401e84bf0312 0x43c41b81eb003e 0x172c3a181e305de 0xf6044812f0016) (w 0xfe12a845104bd 0x1c8437885410da9 0x15ac2c3803f0ef2 0x1cfc55586ee807f)))))) (q (q (q (q (q (w 0xfc3fa87e50eba 0x941a683b5106e 0x7ac0978127073a 0x12423c81e3021e) (w 0x1d0c00582ef00be 0x28a00fc03d003e 0x78c00f839d025e 0x106437f401f8016)) (q (w 0xf5417f403d8fa6 0x1fc42c3810b0832 0x4bc38783b903c6 0x43c15388330fc2) (w 0x2c0f1801f05de 0x1262e083b8807f 0x2c01f82a71066 0xf6c519403f803e))) (q (q (w 0x13441ea8373055a 0x20cc024800a80f7 0xed440b4049803e 0x2142066c01f0167) (w 0x3660938731124a 0x214439840f78b0e 0x1ae4431810f824e 0x1c3c20f80d8823b)) (q (w 0x3662c3823704a6 0xab400086c910a1 0x1d4a0adc4d107aa 0x16741b8827b048a) (w 0x214c33784850dd6 0x4d438780b50c02 0x36c36886c90d9e 0x56c45b810f025e)))) (q (q (q (w 0x49c20b873108a2 0x3640f180210fe2 0x209400580710b0e 0x84a06cc0ab003e) (w 0x3641dc410f944e 0xf0a06cc01f0212 0x31c3f088b711a6 0xdcc46f415b8f92)) (q (w 0x56c0afc3d5055a 0x23c04f816f8832 0x2c02382070e1e 0x7c17781e30fe2) (w 0x27c0b7870e808f 0x1fc4005808f014e 0x36437582ef03c6 0x33400f88330092))) (q (q (w 0x31c3e4416f807e 0x106403d41898186 0x36c09788b70e1e 0x5bc093873108a2) (w 0x78c3f881090016 0x36437582ef0312 0x33401f801f1066 0xab415c407b8092)) (q (w 0xf020b7c4d107aa 0x1f2411d81270512 0x1f8445b8055025e 0x58c0c8807b02de) (w 0x62408480470286 0x3640f187f10b76 0x125417788330092 0x1bac005803f019a))))) (q (q (q (q (w 0x3dc012403f803e 0x16ec01f823700a2 0x20cc02481e30fe2 0xa9c09a800b003e) (w 0x205c0b78108807f 0x1260e5803e808f 0x50c06e8427008d 0x23440b1407b840e)) (q (w 0x3c41da819104fe 0x10b440f40cd8476 0x2cc06cc2b10986 0x120433480cd0f92) (w 0x4bc1e3843f08d6 0x81c0a18373024e 0xe74012841700f6 0x1fc406a81350dd6))) (q (q (w 0x11a06ec2a703c6 0x374413814f02ba 0x1bac20b82070286 0xe7409a802501aa) (w 0x22dc15381e30fe2 0x2c00f803f0092 0x105c044404785de 0x1f240b080cc81bb)) (q (w 0xa9c093812f0312 0x11ac1dd80c8819b 0x1ec41380db0fc2 0x33402e80210052) (w 0x78c3f880dd040e 0x8615381350dd6 0x84055809f0f91 0x3c0ad4021854e)))) (q (q (q (w 0x1e2404e40298012 0x207c183881702ba 0x50c01483c305c2 0x4bc063816101de) (w 0x3740238021001e 0x2c02481e30fe2 0xfc153808f024e 0x2ca014c01f05de)) (q (w 0x42402685db055a 0xf0c16080450bea 0x23c06383d506e6 0x1bac069802902b6) (w 0x840078009026a 0x78c3f880dd008e 0xfc153800b0092 0x31c0ea801f05de))) (q (q (w 0xfc02480470042 0x2e177800b003e 0x19a200fc43b0005 0xee420b85bd01b2) (w 0xf7410388170286 0x1e9421f89af0212 0x205c0a180d88043 0x422014c3dd040e)) (q (w 0x16f433480291362 0x13a01fc7a5082e 0xbec54380191472 0xc1c24884c30bda) (w 0x17ac31986690d0e 0x82415680d9103e 0xf1440b82c105c2 0xb44128071076a)))))))) (q (q (q (q (q (q (w 0x223a00cc5cf082e 0x62014c6690052 0x111406382070286 0x1e941dc803f089e) (w 0x1bac0148a868033 0x173c00c8731024a 0x843d283b9082e 0xf9c40683e10fe2)) (q (w 0xc00f83c7116e 0x6f410840198016 0x69413a810706a6 0x256c42c87310cd2) (w 0x235436288890bd2 0x209409389130aaa 0xf241c584170f8e 0x20cc224858711b2))) (q (q (w 0x6f442582ae803f 0x256c0d2822b06a6 0x155446a86c50bd2 0x161c1e4838b082e) (w 0xf244ad40218892 0x8604b80208053 0x42401fc14f069d 0x1260188047899e)) (q (w 0x1c8c22580470db9 0x172c0058049024e 0x49c1aa8728808f 0x172c02387eb0716) (w 0x11e012800b0146 0x1fa4018803f0c61 0x2c1d5883d008e 0x81c09b812f008f)))) (q (q (q (w 0x1261da839d03c6 0x1e240cb81c5052d 0x25c3008748809b 0x2fc18489830cbe) (w 0xa5c0cc82650e2e 0x20941d5882f009a 0x1af2026c44b0792 0x16dc18c840506ca)) (q (w 0x13413f82350b72 0x4d409786eb0e1e 0x49c39887f1082e 0xa9c0f18025101a) (w 0x2c1d58071073a 0x1c8a024c049026e 0x1de2026c7e90896 0x13e018875d0f6a))) (q (q (w 0x80c39187930e81 0x107c17f404f809e 0x17042c387310e1e 0x170400f405d843e) (w 0x203441987f1102e 0x941da804f003f 0x124093839d03c6 0x2352027c00b039a)) (q (w 0x13a03dc5870b82 0x78c3f4404f854e 0x2044393880d0f6a 0x2fc178409d8016) (w 0x326391885104f6 0x12ea066c41700f5 0x23dc38f80850042 0x1cb439883f905fa))))) (q (q (q (q (w 0x2c0a385c100e2 0xd4c25482ae8043 0x7c36e81a50456 0xa449a802104fa) (w 0x105c06685550d5e 0x78c0b380c90716 0xf74213847503d6 0x2c1d5860d11b2)) (q (w 0x48c093809d0b82 0x17200fc049009e 0x27400f8109025e 0x1240278123024e) (w 0xd3405f8a82803f 0x20cc10187351276 0xeac04e860d003e 0x48c093800b11b2))) (q (q (w 0x7e2c88049009e 0xf441e481e30fe1 0x20f2010c1230016 0x7c010880d03c6) (w 0x13c091800b0756 0x72c00fc1370112 0x256c0f182388043 0x1440128253046e)) (q (w 0x2722014c00b07a2 0x1c4c39a841f017e 0xeac30683d10052 0x9412982370016) (w 0x9404e8051069a 0x4dc093802100a2 0x2c1d58717003e 0x20cc13d833a8053)))) (q (q (q (w 0xa4398880d0e1e 0x9412982370016 0x8409b801f00a2 0x1a00fc2a7024e) (w 0x42a010c031104a 0x192442780298612 0x23c40683c901ae 0x4dc17480f3003e)) (q (w 0x132401840498016 0x13e084800b0092 0x3cc027821f1189 0x13e174801f0212) (w 0x9405184c100c9 0x1fac1cc804d00ae 0xeac46287e90196 0x2bc053808f0016))) (q (q (w 0x3cc1da8137094e 0x146174801f024e 0x11c17e87b50dd1 0x1412580490042) (w 0x23ac100812700a2 0x29c00580f309de 0x4dc253801f015e 0x13c1da806305d2)) (q (w 0x17d4100803e8043 0x26f4084816700a6 0x7e4353868502d2 0x4dc3f480570af2) (w 0x8445f88c50016 0xfe00f80af064e 0x7c05783b50fd5 0x684044403f807e)))))) (w 0x131c01f87f50892 0x22fc0548071118a 0x7c05787e90042 0xfe153800b026e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69288605738234452908259457786001784884),(1,14362280022),(2,8322211925),(3,6235476935654773530676),(5,12952715316),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,74960337458485693562667060),(15,12953223220),(16,110513871446068),(17,173623838849741563235277568592424791984964719348080662),(18,16912449588),(19,574473094970082794893888102536),(20,846825947392999912779224375381),(21,44130736737887397350023220),(23,871548477969045276132096204873),(24,66527433515093),(25,130868802688602808906743815),(26,2072697),(27,8560329700476370624647),(28,12953460776),(29,122607224676495),(30,7822320292946741272648),(31,106109784981556),(38,8265096195010676318292),(44,9298118361792853803060),(48,8560329699926614810769),(54,1207024624592855044),(56,67),(57,1044931881580167208),(61,314474553264218049228617482302),(62,6896281736338437305702642129993734),(64,31133566511758590756855830),(67,572010484829167689),(68,1015860),(69,123709488275657),(74,119311306784854),(77,1032480683002357733374919475260),(79,10000425012),(80,13134550210374361554989),(82,1720444885033271361),(83,10537312308),(84,81919253839900),(85,10000310324),(87,14295408692),(88,9408956492909435781240),(89,136347495727156),(94,140202833797267),(103,14899929286),(104,2040039),(107,1531277205459083284),(114,106390194929467784688115743),(115,127008090284167),(117,316950432567985021337360310301),(121,16711688264),(122,38388006895683750492282909),(124,4706088545755149238312969694134405),(126,9408843898516745183378),(128,1032478869355378394698168442901),(129,138552828133500),(132,1376296),(133,136352394838046),(135,13245293703767703994390),(137,1148545462221480112),(138,113643713061762600675221577),(139,118761685573767),(140,122060287959175),(141,136352394838112),(142,115159334772618544288825441),(144,102763306790159455309414420),(145,2040009),(149,126456656355462),(153,7822288774898121637972),(157,70126220901794977823129734),(158,1044958822098567304),(159,16712007893),(160,140204712665277),(162,126034243374027727887212564),(163,4686035998007800537108),(166,10773132750418941878276),(167,95119098552372),(170,92919806599220),(171,125905424130100),(172,123616576058105324443631633),(173,74961333573656825356271688),(175,316943179013085347960351522833),(176,1148538315999994006),(178,1026915284114505781),(189,59489605696771159777096836939048624165),(190,63140905975324750946952262498361131036),(196,1117010915222388856),(197,1032480380771010924905849700397),(199,1013427027905683604),(202,15237573619715274326075),(203,12483674284),(206,114852675792878126175232045),(207,4706083593995028985776417889378436),(211,125907840344240),(212,1139547059529613432),(218,108203214755541699464142895),(219,115457138711704186634248239),(220,1648378493358686257),(224,126455716831366),(228,113260906135695),(230,1117015866312695895),(232,20771378191899166632398626289141383188),(235,59485508650031222213458178638443257922),(239,106115624304815),(240,136904231616608),(241,1744948),(244,9408974512256620175567),(249,316949224417000721996034252829),(251,136354877857879),(258,11074183220),(259,103365100077108),(272,1008911876090142761),(278,9150598488138068492316),(284,954848891298914397),(285,118207835955252),(287,2576175538225075449395465035399212),(291,1135026966690889852),(294,103915527053364),(300,9298230997419579277477),(301,14020102025497214083132),(302,139099228053556),(304,37782510954694210417598493),(305,1135011021691519029),(307,1819512527936544812),(308,1116998818513739799),(311,945824880326294207709663911983),(316,316951037953331121976131756079),(321,255046177048798320916397604895),(322,140200551743647),(323,15638257889),(325,139650795937950),(332,80273342496835),(333,981897982156275784),(334,70126110207819738898407560),(335,32039670540121858879045636),(337,108311694327940),(338,109411205955716),(339,2039860),(341,107599010100150317097787465),(344,1032473428561973812063675949092),(345,16711950505),(346,140203706245335),(347,16711876777),(349,584376917737195180433704517769),(351,106390194929471083827028041),(353,8560329699926681919665),(354,812120101642945080629511397444),(360,940906369503238031822543355964),(361,4686035998008136040479),(362,136354743484481),(366,1148545463832207567),(369,9408879935014238273736),(371,1035945575865442438),(373,943345977305908542641271349321),(384,4706058835194243242142126646034496),(385,1148544913673625776),(386,1745017),(387,255046177048816334215395442708),(388,12618009843965539033119),(393,15053020595190753755202),(395,112709740839044),(397,123703179010133),(398,113809252466820),(399,14093889002893577404481),(400,116556286443604),(401,120406322233476),(402,1139528367697559616),(403,81922609545268),(406,136902620020800),(407,9408875427566454497480),(408,59489605733910268203474826212166672452),(409,9298230997419579539653),(411,9408875429215721939144),(412,1144052856703164537),(415,130857454641328),(416,127008694149255),(417,95668518756404),(421,106390194929467785090801737),(423,1148524020469432489),(424,9150598488138068787264),(426,38689205310397983312461855),(427,8265042131474249883733),(428,1008924524165496928),(430,2596457950851595089188197442682909),(431,12544177830024219697172),(435,140203236565127),(436,4259615216634865371870020713575019373090258988),(437,21270183525942279616141571412040663100),(439,812120101421584154493641629766),(442,1032501537083552653159231561788),(443,255042247670936173401589596180),(445,1022577162761920219213724311574),(446,12544240881519320178708),(455,38690238350587407987572796),(456,103367843581520306378563606),(457,15052948535398095282194),(459,2596457944806191187333208657592337),(462,2072628),(463,109964115378206),(465,257522661627172376928806289415),(467,1069618884180896623623756283924),(470,316950432235930103464388100108),(471,12617996333166656798742),(474,1876020),(475,126456790040606),(489,13134568225872584286281),(498,16711950551),(500,9335034403677772824780),(504,954848892909838389),(507,255046177048825345263880806473),(509,309521584181274929547153317940),(512,53199082504204645391433781),(513,9408623198495705374772),(516,1117010368284770344),(517,38388007003778938716274776),(518,70126220946838673564442760),(519,106390195064580722116984861),(520,314474553374930040517198102557),(521,4685864854623413854237),(522,6937198167393267421107041015103510),(525,13135108711154585501781),(526,106390194929467784553898013),(529,10773132750418941878293),(532,139102986444973),(533,136353804714070),(535,9298199461219823001693),(536,136352394838044),(537,1144053407936053374),(538,140203236532439),(540,16711860310),(545,122408425186410819356295234),(554,117660630065238),(556,136352327729205),(560,140203236532443),(566,1148548761561579679),(570,110513871986854),(571,544992185599828041),(597,103366958002694580072947734),(600,125357278396444),(605,12952256540),(636,103366958029716727928602697),(637,140203236565190),(642,1918587496001439842308),(645,1044961021591658672),(655,1648378493358686254),(656,1648386740299874350),(658,127558852403366),(667,126456790040604),(672,309521584181288440345229762577),(676,15975416329177034686484),(680,2535551290943898797158613677056029),(709,118211795378312),(715,9150287688079015387221),(727,14020097521897922011165),(739,2040033),(748,1787965337157812228),(750,1823994134176776196),(751,1842008532686258180),(752,9924825742699498405954),(753,1032480683002335215376782622780),(754,3514653),(756,2596440612436604691930289309106246),(759,1032474637598514425730978979908),(760,3547409),(763,38365811920806453636391324482660539411576364630033),(764,16979525716),(765,3547421),(766,3383583),(768,3547423),(769,3219749),(770,16979525732),(772,3350821),(773,14942340130748496445506),(775,1819512527466643500),(779,3449141),(788,3547457),(791,136354542321694),(794,3449161),(795,3481929),(800,11275280437),(801,1026900988382969956),(803,900800198816596040),(806,3449173),(810,77078171553884201188122744),(812,871548476862227120910640980041),(816,954843394345042004),(817,864771401797632064),(818,1134987379439861884),(823,3514721),(824,1143994578694602878),(826,963850593599782998),(827,1035908187637710950),(830,3449189),(834,3383655),(837,3481959),(846,136349978918942),(847,15237560108916392214578),(848,1008886589873487968),(854,1843241),(858,38388006895679902000398401),(862,1117012568181407864),(867,250091696365813772688004620293),(875,77078319204407881946759340),(889,314474553264218049226603929629),(900,136354542321717),(901,1008916273667170389),(907,16644751479),(911,711649014467035166),(924,1035937876733272169),(929,1376377),(933,2150128559605231334346751075393563),(934,1035953272043544681),(937,389300641935232441916208542080267184160785),(940,1144050657679908961),(943,1376309),(964,140200686117036),(987,107598235323386772274618404),(989,136903760986196),(992,16712015912),(996,1116972980930379896),(998,1008926177124515936),(999,2072663),(1000,2596405950115430896287499799789576),(1038,8412580055267511181376),(1041,8486529200182671515712),(1043,140202632290476),(1045,8412616123098266935360),(1053,8265105220903373578304),(1054,1008923978503233625),(1059,140203236270257),(1062,3416421),(1063,3383639),(1065,3416445),(1071,31133234447846165530722324),(1072,140202229817503),(1073,3383679),(1076,8781695141207252517064),(1082,108203214782563847118823494),(1084,119305065463880),(1088,227799103071384261606796066828),(1092,2596440612436604691930289309106198),(1094,981902929958609095),(1099,106115624304794),(1101,17114652862),(1104,3416405),(1113,13134550211474074664996),(1116,1035946675980845223),(1119,900801844728102964),(1126,9150166094738910617687),(1129,968384434159108228),(1130,2596462902913983667603504901062718),(1131,7896071221203576725568),(1132,139654620700759),(1134,123158255108124),(1141,1044941227764777096),(1145,2941285),(1151,69521204589664904475230342),(1155,864771401797632121),(1161,106390195055573523063562325),(1163,8560262144832491298952),(1164,274854729019115366590001463342),(1168,106390194929469434559635487),(1177,7221260807318735326679160785797124),(1180,102762273731957281459183645),(1183,8412616123095850721344),(1186,1071984268556165296),(1187,102762421323925919114084425),(1192,106115489980583),(1194,126034243351507530727178313),(1204,1148548761762881695),(1207,16712007905),(1210,16711950537),(1212,102763306749625409193877524),(1215,10537082976),(1217,292182262422707962826025254932),(1221,8560302678878136598664),(1225,17114652894),(1226,309517654471344368206515503124),(1227,16711122985),(1228,123158188204128),(1230,2535603290470878943056945564057636),(1231,3481957),(1234,38388007003775639510253630),(1240,16644571177),(1241,108203214782563847118823462),(1246,13208332683068834390054),(1251,1008911877768216629),(1261,7969898772232433639560),(1263,1010191111469124477347149619227),(1272,1148545463832150192),(1277,140203236450505),(1278,108312969494662),(1279,140203236507838),(1290,102762421346446116274118676),(1292,12987449133546267705432),(1294,8523368657784785150088),(1295,1117012568382709880),(1298,38388006895682650980712479),(1309,574473094970082794893887996036),(1326,140203236335814),(1347,106390194929469984315351057),(1358,140202162692255),(1361,14020097521897586565149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ce4029815711d5 0x191c01884bf0e9a 0x27c055800b0fc2 0xfc01084a7003e) (w 0x130c0594047854e 0x12602382a7098e 0x112c02480310215 0x35c324884f09f2)) (q (w 0x1c2c1c5801f011e 0x4dc0058021007e 0x2032010c047054e 0xa9c023802108ee) (w 0x860058137007e 0x61c0ab81731025 0x14c01081eb11d6 0x1334269802b0212))) (q (q (w 0x12fc00f809f0156 0x172c1aa83b68057 0x2bc05388070472 0xe2c0028021003e) (w 0xfe005831b079a 0x11e3a1817308e9 0x14c084403f807e 0x172c1aa839e8093)) (q (w 0x29c01f87d7007a 0x141c5801f015e 0x2c18d802b079a 0xd54093871e807b) (w 0xf435082390b96 0x29c055831b079a 0xe2c00f809f015e 0x42a01ec00b000a)))) (q (q (q (w 0x1c3c212838b06aa 0x1400f80a7007a 0xa7201fc00b0792 0xfc466883306ce) (w 0x15425f80af0016 0x27c05587c905b6 0x8401e881f003e 0xfc1a0880c807f)) (q (w 0x7c04f80ab0f92 0xfe010803d103e 0x213c09b80291019 0x1f841e5835f0c92) (w 0x23c01e870f007e 0xf6005801f014e 0x192442783cb0051 0x1c3c04787e106be))) (q (q (w 0x7c053803d0062 0xf4018811b0016 0x35451d40298016 0x154057836709b2) (w 0x2ac3e4802905b6 0xc440f801f013e 0xfe010800b007a 0x23c1a081471019)) (q (w 0x1f24010881f000a 0xa400f809f0156 0xf4018803f1066 0x4d437040298016) (w 0x9409b87e90a82 0x2a445f802b0f9e 0x8400583210ade 0x11c014801f015e))))) (q (q (q (q (w 0xa419383210fda 0xa9c010801f015e 0x49c184872a8017 0x25e4324884f01a2) (w 0x2c04c83cb0716 0x204c2a887c0803f 0x7c403896f0ab2 0xf2c1c580d10016)) (q (w 0x7e07980d10a6e 0x15644de81270e51 0x217c324820f0d0a 0x7c1c5809912f2) (w 0x8600580f30796 0x12c2014c4170976 0xfdc42f80990ab2 0x2c014844b017e))) (q (q (w 0xa620b80f3003e 0x109442f80bf0041 0x3cc00f800b0132 0x861598108803f) (w 0x7c005821711ba 0xadc3af401f8052 0xfb4015c00b0053 0x7e2bf801f0006)) (q (w 0xfb415b89970211 0x7c00280030063 0xfd4014401f8afe 0x1584018800b0206) (w 0x2fc0118282807b 0x13b40f58723009a 0x1244261875f024e 0xb1c1e785590fd6)))) (q (q (q (w 0xc8409b87e901e6 0x2c0188003007a 0x3d2011c01f0afe 0x4bc3f487010892) (w 0xadc15983c70f76 0x7c011800b0266 0x7e005875f0afe 0x7e00f83f50055)) (q (w 0xe4a011c2190015 0x164c34f85df01c6 0x127c07d8485016e 0x267c2f2866f0bee) (w 0x186c30b806704ca 0x220444b86150c32 0x6040a181ad03fe 0x3f419481eb0802))) (q (q (w 0xb4c08488330162 0xdcc24884c3042e 0x20c4121841f0af6 0x1cc4375880d102e) (w 0x2094387881f02b6 0x46408b843f0046 0x7c03885610aca 0x49c2c583ab072a)) (q (w 0x39c016800b03de 0x23c09b8135025e 0x1202015c0c701b6 0x614084402d85da) (w 0xa8c15289da8063 0xb8c4238944807b 0xfe26a84fb0a46 0x6c2023c0231019)))))) (q (q (q (q (q (w 0xfac01e404d83ce 0x87c3e4403d80c6 0x1992027c1090aae 0xf402740518ac2) (w 0xc5c191805107d2 0x42201ec665063a 0xf414d404f89de 0xf618e83170646)) (q (w 0x14e266855f0c85 0x542b8843f03e5 0x1984152812f019e 0x1994191805107d2) (w 0x198a00ac31d062e 0x14c00a80558446 0x10a200ac665007a 0x1904097834f086e))) (q (q (w 0x171433186710282 0x14423c80150ba2 0x5618b86650646 0x54350813700a9) (w 0x542ab86bc802b 0xc7418b86650646 0x233201ec2a7002b 0x1ad400240518b8a)) (q (w 0x15614081de80a7 0x9ba02bc9130009 0xf541a5405d8aea 0x2161ea836e80cb) (w 0xdda047c51b04f1 0x5b41d1409d8796 0x2a627a89188147 0x2041e985950201)))) (q (q (q (w 0x42400384910af2 0x196c345863702f6 0x27417484950836 0x12ac32b884d1166) (w 0x14261838b0796 0x7940844007855a 0x2760a881088103 0x422057c14f0211)) (q (w 0x136c08440b389ce 0x3260f68108817f 0x422065c1dd0211 0x17c08440cd82fe) (w 0x18e031810880bf 0x42202dc05b0211 0x5c408440d382aa 0x3660b9810881ab))) (q (q (w 0x42206ec1530211 0x60408440e78306 0x3c60c3810881df 0x241a079c17902e9) (w 0x1f2400a80f58016 0x86407a4015807a 0x18c027830c807b 0x26f447987b681eb)) (q (w 0xfcc07a40f78922 0x26c0fe8a1481eb 0xab420b88a10562 0x4063e0858481fb) (w 0x75a083c03d0f92 0x111c2208085810a 0x3f41fb86330d0e 0x156432182a70986))))) (q (q (q (q (w 0x19d432382c700a6 0x41c1e383ed07fa 0x156c2e78661082e 0x5414c80210d42) (w 0x34400f86630cee 0x198a00ac03d0f92 0x1f2400a801f0436 0xe142064015807a)) (q (w 0x34400f879e807b 0x206040807280a7 0x3e600483f301f1 0x3f6031804f061d) (w 0x232015c0490055 0xa4153408d81d2 0xf1c4bf8029901a 0x1f3423783be81d3))) (q (q (w 0x882083c161111a 0x426112880d003e 0x1e6c15382271019 0x2032084c1090016) (w 0x1d2c07d410b843a 0x2034430883c822f 0x4661ca83c70b0a 0x1f0402783571019)) (q (w 0x42a08cc1090232 0x4643f4810b8ab6 0xd1404141198e4e 0x32407883110392) (w 0x4e41bf8315009e 0x41e03181070267 0x34c09c80c900e5 0x18c027810706b2)))) (q (q (q (w 0xa9c40683d90fae 0x41414680e9078e 0x42408587e90232 0x48c40640e9842a) (w 0x3a43fb883d0e16 0x11a074c10b0fd2 0x3a4023c79b003e 0x41647f83c281d3)) (q (w 0x11a015c0090055 0x34c1034047843a 0x43c4d941078156 0xf1c02380288213) (w 0x42e1e381008053 0x43e03981c10061 0x203208cc01f03c1 0x1682023c119008e))) (q (q (w 0x52424f41198936 0x271c1ce41478a06 0x8c3cd85cd101e 0x172c10c8024829f) (w 0x1520a7c14f006a 0x49c145405584c6 0x14920a8c257052e 0x520a9c0bf01aa)) (q (w 0x3600680110026 0x38c00d85e100d9 0xcda008c0fb01fe 0xce40a7801387ce) (w 0x27f4087401b806a 0x3f403182d91316 0x2f41c283e3009e 0xce400d86ad00db))))))) (q (q (q (q (q (q (w 0xd4200dc14f006a 0x15fc00d81030b9a 0x6e1828035029e 0x2f601a83391326) (w 0x119c232852310d1 0x53c19c801b017a 0x53c00d8287006a 0xdc10a8058817b)) (q (w 0x40c12383ef031e 0x13642da846508ce 0x11842e680bd070a 0xce400d8523029e) (w 0x3cc0664059806a 0xccc01b8311096e 0x11941a8856507de 0xc0c44d85b50386))) (q (q (w 0x16405e838509b2 0x15fc19c801b0a46 0x6e0118035029e 0xcfc01bc3790019) (w 0x118405f803913e2 0x16c00a40598a46 0x6bc03940bd8092 0x235c3cb40cd8356)) (q (w 0x53e057834281e7 0x5561fd83b50f39 0x1e5c3cf856d0432 0x87401a87a70f2a) (w 0x53c20140359332 0x15fc0098350829f 0x4e011821d006a 0x5201ac3d701d1)))) (q (q (q (w 0x31c061810f01a6 0x206057808081d3 0xc020abc3eb10c1 0x36c0b080a70266) (w 0x18c1f580e902ae 0x864009821d009e 0x4ce10e80f281d3 0x1b400940e981d2)) (q (w 0x482009c13301d2 0x105c450885304b6 0x8741da882280db 0xd42009c0130432) (w 0x11408740e9843a 0xaec25240318062 0x209c06e850d00e6 0x44c0d3800d08d6))) (q (q (w 0x4a090c04f0072 0xb7400640138046 0x1e52006c523056a 0x22410e89fb02aa) (w 0x8e00985710432 0x2fc06580d501e1 0x8e01189988113 0x32e011800508a9)) (q (w 0x3563ca83b51039 0x10fc22589690e35 0x297416085e88267 0x148c099838b082e) (w 0x18c0408089032e 0x3cc2b780d5017e 0x6c065821d0f32 0x8c01a82190026))))) (q (q (q (q (w 0xcfc0064023808e 0x3601c8523017e 0x8e10c800b0045 0x4c2bf843501d1) (w 0x4c01180590046 0x87400587968027 0x182a009c0130432 0x8e490806501ca)) (q (w 0x1e72009c21f0025 0xe1c03040358016 0x186182801280b3 0x1960278063122d) (w 0x1e9a065c0b30a15 0x3563cb879b082e 0x20c409785970bf1 0x39640682150f4a))) (q (q (w 0x2034072841f0861 0x39638482150f4a 0x7c2ad855701a9 0x3942e3821501ca) (w 0xe0c037808281cb 0x16ba01dc0b10076 0x17e4037c831023a 0x20e40687a50e1e)) (q (w 0xcd4034854d06d1 0xe8449c80e301c2 0x228443180fb01fe 0x19cc33486670bf6) (w 0xf5404c83730902 0xc1c30240e988a2 0x1c3c04c880d03f6 0x9ec09a86eb01d2)))) (q (q (q (w 0x1f1c07281270e62 0x2034387857b0f4a 0x12bc17980ea81d3 0x1f42a7816d0596) (w 0x193401783a11272 0x1b435f86690d0e 0x20c412185c10b5e 0x15ec41280e501d2)) (q (w 0x20341ea870f0132 0xbe40f87e10106 0x19bc43a802d1165 0x186430d8685133e) (w 0x422016c4c30c2a 0x1e44ef406d8af6 0x1a0c3008111021a 0x17742ef860f028e))) (q (q (w 0x7bc036816d02d6 0x1d4019406d8922 0xbd430782ed0bba 0x19bc45981470902) (w 0x1a3c343868d109a 0x1b413b820b1366 0x145c01681ff0122 0xd1c0cb853d0452)) (q (w 0x50c04e8373067a 0xaf407786eb0752 0x5c056803b0652 0x130c21f80b1017a) (w 0x2d406181890922 0x41440b8177065e 0xe4015856500aa 0x1f843e3882501ca)))))) (q (q (q (q (q (w 0x1e9440f857b03de 0x20c412183ab012a 0x20cc54e87310ac2 0x85c387880d005e) (w 0x2c416080ce802f 0x13431b834905ee 0x10a428881430c9e 0xc1c50a82ad0986)) (q (w 0x1bac40b878906e6 0x50409a855f052e 0x5da015c03907aa 0xb607380730092) (w 0x2c43378a190195 0x7fc413861b087e 0x2cc016814301ba 0xb601c81ef01ca))) (q (q (w 0x2ec165804b0065 0x442ef807702d6 0x38c06f83130e96 0x18dc28080fb0662) (w 0x193c0e885fb0d0a 0x52c0a486530c92 0x124450a82ad0986 0x90c0168817060e)) (q (w 0x1cc4015883100aa 0x1f1c41280e5024e 0x2643d2881f0af6 0x1fc410b83d50e1e) (w 0x1f840178833002e 0x5143344011901a 0xf542af8481102e 0x11441b985f90132)))) (q (q (q (w 0x49c09a87310dd6 0x20cc406870f01ca 0x20cc03787a5001a 0x20343d2870f001a) (w 0x4dc3f08011042e 0xb12006c2150f4a 0x6cc0bb401186da 0x36c2ee83f10c1e)) (q (w 0x2d405d80b701c2 0x17f42f2875301f6 0x186c034806b00ce 0x7bc0ff88810c2a) (w 0x594004812a802f 0x5c11b855f052e 0x5441ca80990dd6 0x1bcc41885f9026a))) (q (q (w 0x20943e380e504f6 0xe4039814301e2 0x207c2b9870f009e 0x49c398883308a2) (w 0x5e00683eb00c6 0xae0a089511171 0x5dc0048655033d 0x5c090802b00aa)) (q (w 0x13c01c806301e2 0x85c3d2800d07d6 0x4ea004c215101a 0x18c03980f101b2) (w 0x1e9410b84d90072 0x4dc10a800d0012 0x8543d2812f08b2 0x362e788308013))))) (q (q (q (q (w 0x2410b83ed0201 0x5e09a86ea8013 0x1ffc41880050bf1 0x1964054402b8012) (w 0xebc1c8805d06a6 0x218c1bd866f082a 0x16bc35c86c1109e 0x7343f087c7083e)) (q (w 0x14422488d908f2 0xb600487ff1066 0x148c01f825900e5 0x5a017c039017e) (w 0x213c333848106e6 0x1f84017881f082a 0x5e23c87ff039a 0x153405f852305a1))) (q (q (w 0x213c20a83b1103e 0x1204334866710a6 0x17c375871706e6 0x164420f802d002e) (w 0x11e40e687e10072 0x1ffc09387310896 0x1bca00bc4310012 0x20cc225870f04f6)) (q (w 0x4bc00487ff11b2 0x14e2016c1270e62 0xe429186d7019a 0x3d41d28406805f) (w 0x10402280ed01b6 0xa5c2d98177001e 0x64406681ad0a72 0x1af401780f902ca)))) (q (q (q (w 0x241f9856500ca 0x44c031807301e2 0x4bc02a804f0072 0x194c2a48982801f) (w 0xe2c1e489390132 0x1c3c20f800f0fe2 0x1cc4225802d025e 0x13c0398143024e)) (q (w 0x1ffc01c801700c6 0xac2c887a50012 0x9a43d2400f842e 0x3e00487ff001e) (w 0x1e9400782430861 0x32007c2150056 0x9842f4400d8f9e 0x3c08d4017883e))) (q (q (w 0x1e72007c2150f4a 0x7c3cb402b803e 0xb6220838e803f 0x3c3e0813f003d) (w 0x21200fc217042a 0x110422386850c6e 0x251c1fb86490c9e 0x14c01582c70986)) (q (w 0x1420b838b00e2 0x21c0078559042a 0xe00f80090006 0x3c0018021008d) (w 0xe00180470d5a 0x3c00181230659 0x85c007810b042a 0x2603088108007)))))))) (q (q (q (q (q (q (q (w 0x182a007c381006d 0x10742078443057e 0xe10c8002803f 0x1fd2015c0130865) (w 0x10243cc402f8026 0x2fc031803c8067 0xe600183b4806f 0xee00a805b021d)) (q (w 0xf24224826d00f5 0x10e201ec005082e 0x8743f8403f800a 0x11600182068083) (w 0x2aa024c003013d 0xc0a6404d8006 0x15600182a680a7 0x78a02ec0030739))) (q (q (w 0xc10240618006 0x19e001824c80cb 0x1412036c0030475 0xc1fd406f8006) (w 0x1de001825c80eb 0x5f203cc0031265 0xc1ae407d8006 0x9600180248107)) (q (w 0x29a000c0030001 0xc00540858006 0x21e00180d28017 0x2ba00cc0030031) (w 0xc08340918006 0x266001814e812b 0x108a040c0030101 0xc01a409d8006)))) (q (q (q (w 0xd6209862e8007 0x6a204fc5c70fc1 0x1fc201fc103007e 0x24406402f805e) (w 0xa61eb80288013 0xae081802b007d 0x1c3a01fc00b0f2d 0x162053c21d1546)) (q (w 0x1043cb405989b2 0x1843f8404180c2 0x2b603087968157 0x12402688d3004d) (w 0xfac027806301b6 0x181c03c40278072 0x1cc1618a1c80f3 0x30c0c480870076))) (q (q (w 0x18c013804f018e 0x15344aa403b87d6 0xf5446a84830cd2 0x2c601d87e0815f) (w 0x105c059c05d0049 0x114434e40b5901a 0xe5405880b5015e 0x9b440b85770082)) (q (w 0x8742d2880d0eb2 0x2c205ac0391362 0x10410e89b1072a 0x177424c80788163) (w 0x12c42682b10bde 0x1f4433480970126 0x10641b98a8702be 0x1fa03cc2ad07aa))))) (q (q (q (q (w 0x1ac28f81b9037e 0x12c2ec829f0d2e 0xc7c1e282c105f2 0x218c31a89470a9a) (w 0x24c26185f11142 0x19a4333866b012e 0x2a1c0af80790ce6 0x209409286eb06e6)) (q (w 0x205c15683d50832 0x11343988039018a 0x2c4057843f08a2 0x26c405a870f0832) (w 0x205c136857700e2 0x87440687590082 0x2892025c0390b4a 0x1dc11b802501aa))) (q (q (w 0x30c00a8087012a 0x47c06d871b018e 0x2143cd83eb00c6 0x1e5403a80b280d7) (w 0x1e743cd839500d6 0x15dc4d880390052 0x1ae02580410f4a 0x9c02c80c50271)) (q (w 0x234a02cc0391046 0x36c1df8049009a 0x10fc228871b018a 0xfac031805903e6) (w 0x1be400d879b072a 0x14c00f8606809b 0x19bc50a801d0346 0x1ac445082b10bde)))) (q (q (q (w 0x1e5449f81150d52 0x1e843ce804d1056 0x1be420c80290036 0x1ac4d880390f36) (w 0x12c3d2857700e2 0x2440cb401f8082 0x12403680450466 0x10aa014c095002a)) (q (w 0x21c00a401f803e 0x91403483ac8083 0x12e04380728093 0x7e02a800b003d) (w 0xe440b821d0f39 0x14e09286ea809b 0xeac3f8821d0649 0x940028061003e))) (q (q (w 0x8fc03e4005803e 0x1aa413988530316 0x2694208840b011e 0x1e9441d88230b06) (w 0x14422485750756 0x12442538071003e 0x2aa02cc0390b0e 0x1402c821d007a)) (q (w 0x13600f804d0aea 0x15d403d820d1111 0x3541c583d10892 0x164400f821d0f2e) (w 0x1e9401e832080b3 0x1442ba806100b2 0x1540268005003e 0x20f43f840058016)))))) (q (q (q (q (q (w 0x11a00fc3ab0792 0x30c0204005800a 0x18c01382d90062 0x22c1c280fd009e) (w 0x874001402787ce 0x171c40b40038072 0xe01c80050006 0x1e92013c037004d)) (q (w 0x1201bc00b00aa 0x182404e403d8262 0xaac05081170626 0x10612084911166) (w 0x2654301819b0139 0x14041558695133a 0x115c02080a90372 0x29418f81b708ba))) (q (q (w 0x17ec431867d051e 0x1b0c35c86bf0c52 0x2ac21282ad014e 0x9c1388241013e) (w 0x87441287310e1e 0xf400286ad0aee 0x170c2c380710006 0x2b2020c05d004a)) (q (w 0x9c37c87950106 0x6e00d86ad0016 0xdc2b580050166 0x4a4001803d0082) (w 0x874019403d800a 0x1ab401e80338ffe 0x9201ec055000a 0x1402e821d0036)))) (q (q (q (w 0xc00281310ad6 0x1060c483c08037 0x10fc020805b0095 0x218c14780a503a6) (w 0x29c36186b90c52 0x1cc413880ab084a 0x4a401285c30482 0x17401b870f07ce)) (q (w 0x12fc00286ad0262 0x141f2803d0036 0x1fec26187d48037 0x6c01980d112ea) (w 0x143568003007a 0x87401a87f08007 0xeac0308131045a 0x1ab40108003000a))) (q (q (w 0x2c3d2401b800a 0xc6c030803e804b 0x6c0018005004a 0xe00286ad0042) (w 0xea002c03905a9 0x6e10e87ff00c2 0x148428182eb0339 0x184c34c81b503b2)) (q (w 0x1cc41358023051e 0x1c3c1208489024a 0x4454386eb025a 0x189c31986690d0e) (w 0x105c15683d50002 0x1f842618061005e 0x2cc03885cf0036 0x8742bd8825000a))))) (q (q (q (q (w 0x9c19b40018006 0x1ffc000800907ce 0xc253821d1066 0x111c16680168003) (w 0x19406d40118b9e 0x7a401882e70086 0x18c1c2804f01fa 0xc41985910072)) (q (w 0xbc1e48009002f 0xeac05984a700c2 0xc1e3821d0002 0x86030802e8037) (w 0x400d87e10796 0xa3a00dc003043a 0x99c314819502b2 0x35c02483a70c92))) (q (q (w 0xc4c30585df0126 0x105c1c583970d8e 0x8e2e78241005a 0x195c42981190135) (w 0x30416780a30766 0x9e20b838b0922 0x44013802300a5 0x1cc408f870f0482)) (q (w 0x1c42e7841706aa 0x7dc00280b30922 0x6c10e8825094e 0x4030802f0716) (w 0x21e400b40118006 0x129c17480110012 0x87400083ab0166 0x2a1c02940118006)))) (q (q (q (w 0x74212806e802f 0x1a1c450837d128e 0x2e410789bd01ee 0xbc1c580070146) (w 0x443f084c300c2 0x2cc00284910036 0x6001821d0002 0x2440a9808d032d)) (q (w 0x2540228189002a 0x1604287ff0032 0x19a402f8a870dd5 0x8dc03385e30112) (w 0x10bc1ea82ad000a 0x1f8440b80610642 0x17441885cf13f6 0x20cc3ff84350012))) (q (q (w 0xe40018001103e 0x241ea8020800b 0x20cc4fd87e1086a 0x8bc01440078006) (w 0x3c40cb89ff01b2 0x17c06480890102 0x2a1c24186eb087e 0xc8415685e30cd2)) (q (w 0x90420f800700c2 0x20c42e780050e1e 0x27ec00487e100ba 0x207c40b80bf086a) (w 0xc3ff88330002 0xc2a002c21d0072 0x15c160866906ea 0x90421f8a1f06d6))))))) (q (q (q (w 0xa1438789ff08da 0x18c04480810132 0x105c1aa87310afa 0x7c00683ab0056) (w 0x184190838b08f2 0x207c29180bf000a 0xc10e88330002 0x22843348016800f)) (q (w 0x1cc440b87e1128e 0xeac015841706aa 0xe2c23c801f001a 0x1400080610642) (w 0x1c01c8003043a 0x21a4031813c800f 0x118400781e90666 0x20cc40f80bf0a46))) (q (q (w 0x6a40008007101a 0x87400283ab00c2 0x602a80030072 0xc000800b0f51) (w 0xe0018020800b 0xe5400980010049 0x26c402a80050006 0xb00aa)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h27 h28 h76 h80 h81 h91 h120 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4131,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1331,Z2299,Z3467⟩,⟨(R Z378 u16 16),Z1588,(R Z2457 u16 16),Z3782⟩,⟨(R u80 Z698 80),Z1848,Z2770,Z3950⟩,⟨(R Z1036 u92 92),(R u120 Z2051 120),(R u28 Z3070 28),Z4041⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4152,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z1405 28),Z2346,Z3589⟩,⟨(R u76 Z489 76),(R u37 (R u1 Z1678 1) 37),(R Z2565 u58 58),Z3835⟩,⟨(R u80 Z806 80),(R u101 Z1896 101),(R Z2830 u56 56),Z3969⟩,⟨(R u21 Z1081 21),(R Z2143 u58 58),(R Z3184 u58 58),Z4073⟩⟩,⟨⟨(R u65 Z128 65),Z1516,Z2383,Z3668⟩,⟨(R u27 Z532 27),Z1765,Z2649,Z3878⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1936 101),(R (R u120 Z2911 120) u128 128),Z3993⟩,⟨(R u85 Z1156 85),(R (R Z2219 u105 105) u123 123),Z3267,Z4090⟩⟩,⟨⟨(R u76 Z185 76),Z1550,Z2411,Z3735⟩,⟨Z621,Z1811,Z2683,Z3907⟩,⟨(R Z931 u81 81),(R u101 Z1995 101),(R u122 (R u121 Z2978 121) 122),Z4023⟩,⟨(R u120 Z1218 120),(R u76 Z2253 76),Z3328,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4135,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u28 (R u27 Z1342 27) 28),Z2329,Z3496⟩,⟨(R u65 Z437 65),(R Z1600 u91 91),(R Z2461 u16 16),Z3787⟩,⟨Z737,Z1866,(R u120 Z2790 120),Z3954⟩,⟨(R Z1041 u92 92),Z2059,(R u57 Z3111 57),Z4045⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4158,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1447,Z2358,Z3619⟩,⟨(R u76 Z498 76),Z1723,Z2600,Z3859⟩,⟨(R u80 (R u76 Z810 76) 80),Z1905,(R u120 Z2841 120),Z3973⟩,⟨(R u85 Z1103 85),(R Z2165 u105 105),Z3233,Z4078⟩⟩,⟨⟨Z141,Z1527,Z2388,Z3707⟩,⟨(R Z564 u91 91),Z1774,Z2656,Z3882⟩,⟨Z901,(R u101 Z1940 101),(R u57 Z2922 57),Z4001⟩,⟨(R u85 Z1167 85),Z2224,Z3274,Z4098⟩⟩,⟨⟨Z261,(R u27 Z1558 27),Z2418,Z3759⟩,⟨Z650,Z1818,Z2687,Z3913⟩,⟨(R u27 Z945 27),(R u101 Z2000 101),(R u122 (R u121 Z2982 121) 122),Z4027⟩,⟨(R u120 Z1224 120),Z2257,Z3341,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4140,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z1353 27),Z2335,Z3525⟩,⟨Z465,(R u80 Z1635 80),(R u57 Z2490 57),Z3810⟩,⟨(R Z749 u16 16),Z1870,(R u120 Z2794 120),Z3959⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),Z3158,Z4065⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4165,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1481 85),Z2369,Z3652⟩,⟨Z505,Z1729,Z2630,Z3863⟩,⟨(R u80 (R u76 Z816 76) 80),(R u37 Z1910 37),(R u120 Z2891 120),Z3978⟩,⟨Z1128,Z2193,Z3237,Z4082⟩⟩,⟨⟨(R Z165 u12 12),Z1537,Z2392,Z3713⟩,⟨(R u76 Z600 76),Z1787,Z2663,Z3886⟩,⟨Z921,(R u37 Z1969 37),(R u57 Z2927 57),Z4011⟩,⟨Z1180,Z2229,Z3283,Z4102⟩⟩,⟨⟨Z291,Z1563,Z2426,Z3763⟩,⟨(R Z668 u69 69),Z1824,Z2693,Z3940⟩,⟨Z969,Z2026,(R u57 (R u27 Z3003 27) 57),Z4032⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u76 Z2262 76),Z3399,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4146,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u28 (R u27 Z1398 27) 28),Z2342,Z3568⟩,⟨Z478,Z1659,Z2548,Z3824⟩,⟨Z763,(R u101 Z1891 101),Z2823,Z3964⟩,⟨Z1076,(R Z2138 u58 58),(R Z3179 u58 58),Z4069⟩⟩,⟨⟨(R u65 Z118 65),Z1504,Z2378,Z3658⟩,⟨(R u27 Z528 27),Z1752,(R (R Z2644 u113 113) u123 123),Z3873⟩,⟨(R u80 Z827 80),(R u37 Z1915 37),(R (R u120 Z2907 120) u128 128),Z3983⟩,⟨(R u21 Z1133 21),Z2201,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4086⟩⟩,⟨⟨(R u76 Z178 76),Z1542,Z2400,Z3719⟩,⟨(R u80 (R u76 Z609 76) 80),Z1800,(R u120 Z2679 120),Z3900⟩,⟨Z925,(R u37 Z1974 37),(R u122 (R u121 Z2974 121) 122),Z4019⟩,⟨(R Z1205 u56 56),Z2237,Z3321,Z4106⟩⟩,⟨⟨Z309,(R u27 Z1571 27),Z2435,Z3775⟩,⟨Z677,Z1840,(R u37 (R u21 Z2720 21) 37),Z3946⟩,⟨Z989,(R u120 Z2045 120),(R u57 Z3013 57),Z4037⟩,⟨Z1296,(R u76 Z2267 76),Z3456,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4132,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u122 Z1332 122),(R u101 Z2304 101),Z3489⟩,⟨Z402,Z1589,(R Z2458 u16 16),Z3783⟩,⟨(R u80 Z700 80),Z1854,Z2771,Z3951⟩,⟨(R Z1037 u92 92),(R u120 Z2053 120),(R Z3073 u58 58),Z4042⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4153,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z1407 28),Z2347,Z3598⟩,⟨Z495,(R u101 (R u65 Z1692 65) 101),(R Z2567 u58 58),Z3840⟩,⟨(R u80 Z807 80),(R u101 Z1898 101),(R u120 Z2837 120),Z3970⟩,⟨(R u21 Z1083 21),(R u122 Z2160 122),(R (R Z3208 u125 125) u128 128),Z4074⟩⟩,⟨⟨(R u65 Z129 65),Z1519,Z2385,Z3670⟩,⟨(R u76 Z542 76),Z1770,Z2650,Z3879⟩,⟨Z883,(R u101 Z1937 101),(R u57 Z2919 57),Z3995⟩,⟨(R u85 Z1157 85),(R (R Z2220 u105 105) u123 123),Z3268,Z4092⟩⟩,⟨⟨(R u76 Z187 76),Z1551,Z2413,Z3739⟩,⟨Z622,Z1813,(R u120 Z2684 120),Z3908⟩,⟨(R Z932 u81 81),(R u101 Z1996 101),(R u122 (R u121 Z2979 121) 122),Z4024⟩,⟨Z1219,Z2254,Z3331,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4136,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 (R u27 Z1346 27) 28),Z2330,Z3517⟩,⟨(R u65 Z443 65),(R Z1605 u91 91),Z2472,Z3789⟩,⟨Z740,Z1867,(R u120 Z2791 120),Z3955⟩,⟨(R u21 Z1049 21),(R u57 Z2067 57),(R u57 Z3112 57),Z4047⟩⟩,⟨⟨⟨Z87,Z4159,Z87,Z87⟩,(R u21 Z1449 21),Z2361,Z3620⟩,⟨(R u76 Z499 76),Z1724,Z2615,Z3860⟩,⟨(R u80 Z811 80),(R u37 Z1906 37),Z2849,Z3974⟩,⟨(R u85 Z1106 85),Z2170,Z3234,Z4079⟩⟩,⟨⟨Z148,Z1530,Z2389,Z3708⟩,⟨(R u76 Z593 76),Z1775,Z2657,Z3883⟩,⟨Z903,(R u37 Z1959 37),(R u57 Z2923 57),Z4003⟩,⟨(R u85 Z1168 85),Z2225,Z3276,Z4099⟩⟩,⟨⟨Z262,(R u27 Z1559 27),Z2420,Z3760⟩,⟨Z654,Z1819,(R u120 Z2690 120),Z3915⟩,⟨(R u27 Z954 27),Z2011,(R u57 Z3000 57),Z4028⟩,⟨(R u120 Z1226 120),(R u76 Z2258 76),Z3349,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4141,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z1367 27),Z2336,Z3550⟩,⟨Z466,(R u80 Z1640 80),Z2511,Z3817⟩,⟨(R u80 Z753 80),(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120),Z3960⟩,⟨(R u85 Z1066 85),Z2086,Z3160,Z4066⟩⟩,⟨⟨⟨Z113,Z4166,Z113,Z113⟩,(R u85 Z1487 85),Z2372,Z3653⟩,⟨Z510,Z1732,Z2639,Z3864⟩,⟨(R u80 Z819 80),(R u37 Z1911 37),(R u120 Z2892 120),Z3979⟩,⟨Z1129,Z2194,Z3257,Z4083⟩⟩,⟨⟨(R u76 Z175 76),Z1538,Z2394,Z3715⟩,⟨(R u80 (R u76 Z602 76) 80),Z1791,Z2667,Z3896⟩,⟨Z922,(R u37 Z1970 37),(R u57 Z2928 57),Z4013⟩,⟨Z1182,Z2231,Z3317,Z4103⟩⟩,⟨⟨(R Z297 u69 69),(R u27 Z1566 27),Z2427,Z3764⟩,⟨(R Z669 u69 69),Z1830,(R u37 (R u21 Z2710 21) 37),Z3941⟩,⟨Z972,Z2029,(R u57 Z3010 57),Z4033⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u76 Z2264 76),Z3412,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4147,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u28 (R u27 Z1399 27) 28),Z2343,Z3569⟩,⟨Z479,(R u37 (R u1 Z1666 1) 37),Z2553,Z3825⟩,⟨Z768,(R u101 Z1892 101),Z2824,Z3966⟩,⟨(R u21 Z1077 21),(R Z2140 u58 58),(R Z3180 u58 58),Z4070⟩⟩,⟨⟨(R u65 Z125 65),Z1507,Z2379,Z3661⟩,⟨(R u27 Z529 27),Z1753,(R Z2645 u123 123),Z3874⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R u120 Z2908 120),Z3987⟩,⟨(R u21 Z1142 21),Z2214,(R (R Z3261 u125 125) u128 128),Z4087⟩⟩,⟨⟨(R u76 Z181 76),Z1543,Z2401,Z3721⟩,⟨(R (R u76 Z615 76) u92 92),Z1801,(R u120 Z2680 120),Z3901⟩,⟨Z926,(R u101 Z1985 101),(R u122 (R u121 Z2975 121) 122),Z4020⟩,⟨Z1213,Z2240,Z3322,Z4107⟩⟩,⟨⟨(R Z350 u69 69),(R u27 Z1572 27),Z2437,Z3776⟩,⟨(R Z694 u16 16),Z1842,(R u101 (R u85 Z2736 85) 101),Z3947⟩,⟨Z992,Z2048,(R u57 (R u27 Z3014 27) 57),Z4038⟩,⟨(R u28 Z1299 28),(R u76 Z2268 76),Z3458,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4133,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u122 Z1334 122),(R u101 Z2317 101),Z3491⟩,⟨Z406,Z1595,(R Z2459 u16 16),Z3784⟩,⟨Z724,Z1859,(R Z2776 u56 56),Z3952⟩,⟨(R Z1039 u92 92),(R u120 Z2054 120),(R (R (R Z3103 u92 92) u123 123) u128 128),Z4043⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4156,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1409 28),Z2348,Z3613⟩,⟨(R u76 Z496 76),(R u101 (R u65 Z1698 65) 101),(R Z2590 u113 113),Z3854⟩,⟨(R u80 (R u76 Z808 76) 80),(R u101 Z1901 101),(R u120 Z2839 120),Z3971⟩,⟨(R u21 Z1085 21),Z2161,Z3211,Z4076⟩⟩,⟨⟨(R u65 Z130 65),Z1520,Z2386,Z3689⟩,⟨(R u76 Z545 76),Z1771,Z2651,Z3880⟩,⟨Z898,(R u101 Z1938 101),(R u57 Z2920 57),Z3997⟩,⟨(R u85 Z1159 85),(R (R Z2222 u105 105) u123 123),Z3270,Z4094⟩⟩,⟨⟨Z247,Z1553,Z2414,Z3756⟩,⟨Z647,Z1814,(R u120 Z2685 120),Z3909⟩,⟨(R Z934 u81 81),(R u101 Z1998 101),(R u122 (R u121 Z2980 121) 122),Z4025⟩,⟨(R u120 Z1221 120),Z2255,Z3337,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 (R u27 Z1347 27) 28),Z2332,Z3521⟩,⟨(R (R Z455 u89 89) u105 105),Z1606,(R u80 Z2476 80),Z3791⟩,⟨(R Z747 u16 16),Z1868,(R u120 Z2792 120),Z3956⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),(R u57 Z3117 57),Z4048⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,Z1470,Z2365,Z3644⟩,⟨(R u76 Z500 76),Z1726,Z2616,Z3861⟩,⟨(R u80 (R u76 Z814 76) 80),(R u37 Z1907 37),Z2850,Z3975⟩,⟨(R u85 Z1107 85),Z2191,Z3235,Z4080⟩⟩,⟨⟨Z160,Z1532,Z2390,Z3710⟩,⟨(R u80 (R u76 Z596 76) 80),Z1782,Z2661,Z3884⟩,⟨Z904,(R u37 Z1960 37),(R u57 Z2924 57),Z4005⟩,⟨(R u85 Z1169 85),Z2226,Z3277,Z4100⟩⟩,⟨⟨(R Z270 u5 5),(R u27 Z1560 27),Z2424,Z3761⟩,⟨(R Z665 u69 69),Z1820,(R u120 Z2691 120),Z3916⟩,⟨(R u27 Z956 27),Z2016,(R u57 Z3001 57),Z4029⟩,⟨(R u120 Z1227 120),(R u76 Z2259 76),Z3352,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4142,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u28 (R u27 Z1395 27) 28),Z2340,Z3563⟩,⟨Z469,(R u80 Z1646 80),Z2541,Z3820⟩,⟨(R u80 Z754 80),(R u101 Z1889 101),Z2804,Z3961⟩,⟨(R u85 Z1073 85),Z2117,Z3166,Z4067⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1496 u89 89) u125 125),Z2375,Z3654⟩,⟨Z512,Z1749,(R (R Z2641 u113 113) u123 123),Z3866⟩,⟨(R u80 (R u76 Z820 76) 80),(R u37 Z1912 37),(R u120 Z2895 120),Z3980⟩,⟨(R u21 Z1130 21),Z2195,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4084⟩⟩,⟨⟨(R u76 Z176 76),Z1539,Z2395,Z3716⟩,⟨(R u80 (R u76 Z604 76) 80),Z1796,(R u120 Z2674 120),Z3897⟩,⟨Z923,(R u37 Z1971 37),(R (R u57 Z2929 57) u58 58),Z4015⟩,⟨Z1190,Z2234,Z3318,Z4104⟩⟩,⟨⟨Z305,Z1569,Z2430,Z3769⟩,⟨(R Z670 u69 69),Z1833,(R u37 (R u21 Z2716 21) 37),Z3943⟩,⟨(R (R Z983 u81 81) u91 91),(R Z2034 u56 56),(R u57 Z3011 57),Z4035⟩,⟨Z1288,(R u76 Z2265 76),Z3415,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4148,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u28 (R u27 Z1401 27) 28),Z2344,Z3570⟩,⟨(R Z480 u12 12),(R u37 (R u1 Z1672 1) 37),(R Z2562 u58 58),Z3830⟩,⟨Z770,(R u101 Z1894 101),Z2826,Z3967⟩,⟨(R u21 Z1078 21),(R Z2141 u58 58),(R Z3181 u58 58),Z4071⟩⟩,⟨⟨(R u65 Z126 65),Z1510,Z2381,Z3663⟩,⟨Z530,Z1756,(R (R Z2646 u113 113) u123 123),Z3875⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),(R (R u120 Z2909 120) u128 128),Z3989⟩,⟨(R u21 Z1144 21),(R (R Z2217 u105 105) u123 123),(R (R Z3263 u123 123) u125 125),Z4088⟩⟩,⟨⟨(R u76 Z182 76),Z1545,Z2402,Z3722⟩,⟨Z618,Z1808,Z2681,Z3904⟩,⟨Z927,(R u101 Z1986 101),(R u122 (R u121 Z2976 121) 122),Z4021⟩,⟨(R u120 Z1215 120),Z2251,Z3325,Z4108⟩⟩,⟨⟨(R Z352 u69 69),Z1573,Z2443,Z3778⟩,⟨(R Z695 u16 16),Z1843,(R u101 (R u85 Z2742 85) 101),Z3948⟩,⟨(R u28 Z1003 28),(R u120 Z2049 120),(R u57 (R u27 Z3015 27) 57),Z4039⟩,⟨Z1305,(R u76 Z2269 76),Z3460,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4134,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1335 u89 89) u92 92),(R (R Z2325 u105 105) u125 125),Z3495⟩,⟨(R u1 Z411 1),Z1599,(R Z2460 u16 16),Z3786⟩,⟨Z736,Z1865,(R Z2777 u56 56),Z3953⟩,⟨(R Z1040 u92 92),(R u120 Z2056 120),(R u57 Z3106 57),Z4044⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4157,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z1412 28),Z2356,Z3615⟩,⟨(R u76 Z497 76),Z1712,Z2594,Z3858⟩,⟨(R u80 (R u76 Z809 76) 80),(R u101 (R Z1904 u69 69) 101),(R u120 Z2840 120),Z3972⟩,⟨(R u21 Z1086 21),(R u122 Z2162 122),Z3232,Z4077⟩⟩,⟨⟨Z139,Z1521,Z2387,Z3706⟩,⟨(R u76 Z547 76),Z1773,Z2655,Z3881⟩,⟨Z899,(R u101 Z1939 101),(R u57 Z2921 57),Z3999⟩,⟨(R u85 Z1166 85),Z2223,Z3271,Z4097⟩⟩,⟨⟨Z258,(R u27 Z1554 27),Z2416,Z3758⟩,⟨Z648,Z1817,(R u120 Z2686 120),Z3910⟩,⟨Z936,(R u101 Z1999 101),(R u122 (R u121 Z2981 121) 122),Z4026⟩,⟨(R u120 Z1223 120),(R u76 Z2256 76),Z3339,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4139,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 (R u27 Z1349 27) 28),Z2333,Z3524⟩,⟨Z459,(R Z1630 u16 16),(R Z2482 u128 128),Z3792⟩,⟨(R Z748 u16 16),Z1869,(R u120 Z2793 120),Z3958⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),(R u57 Z3118 57),Z4049⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4161,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1475 85),Z2366,Z3645⟩,⟨(R u76 Z501 76),Z1727,Z2618,Z3862⟩,⟨(R u80 (R u76 Z815 76) 80),(R u37 Z1908 37),Z2852,Z3976⟩,⟨(R u85 Z1109 85),Z2192,Z3236,Z4081⟩⟩,⟨⟨(R Z162 u12 12),Z1536,Z2391,Z3712⟩,⟨(R u80 (R u76 Z598 76) 80),Z1785,Z2662,Z3885⟩,⟨Z920,(R u37 Z1961 37),(R u57 Z2926 57),Z4006⟩,⟨(R u85 Z1171 85),Z2228,Z3280,Z4101⟩⟩,⟨⟨Z286,Z1562,Z2425,Z3762⟩,⟨(R Z666 u69 69),Z1821,(R u120 Z2692 120),Z3917⟩,⟨Z968,Z2022,(R u57 Z3002 57),Z4031⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2260,Z3372,Z4119⟩⟩⟩,⟨⟨⟨⟨Z35,Z4145,Z35,Z35⟩,(R u28 (R u27 Z1396 27) 28),Z2341,Z3566⟩,⟨Z477,(R (R Z1654 u92 92) u128 128),Z2547,Z3821⟩,⟨Z762,(R u101 Z1890 101),Z2806,Z3963⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2135,Z3172,Z4068⟩⟩,⟨⟨(R u65 Z117 65),Z1500,Z2377,Z3656⟩,⟨(R u27 Z524 27),Z1751,(R (R Z2642 u113 113) u123 123),Z3868⟩,⟨(R u80 (R u76 Z822 76) 80),(R u37 Z1913 37),(R (R u120 Z2906 120) u128 128),Z3981⟩,⟨(R u21 Z1131 21),Z2196,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4085⟩⟩,⟨⟨Z177,Z1541,Z2398,Z3718⟩,⟨(R u76 Z606 76),Z1799,(R u120 Z2678 120),Z3898⟩,⟨Z924,(R u37 Z1972 37),(R u122 (R u121 Z2973 121) 122),Z4017⟩,⟨Z1196,Z2235,Z3319,Z4105⟩⟩,⟨⟨Z308,(R u27 Z1570 27),Z2432,Z3774⟩,⟨Z671,Z1839,(R u37 (R u21 Z2719 21) 37),Z3944⟩,⟨(R (R Z988 u81 81) u91 91),(R u120 Z2043 120),(R u57 (R u27 Z3012 27) 57),Z4036⟩,⟨Z1294,Z2266,Z3454,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4151,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u28 (R u27 Z1403 27) 28),Z2345,Z3579⟩,⟨(R u76 Z488 76),(R u37 (R u1 Z1677 1) 37),(R Z2563 u58 58),Z3833⟩,⟨(R u80 (R u76 Z804 76) 80),(R u101 Z1895 101),(R Z2829 u56 56),Z3968⟩,⟨(R u21 Z1080 21),(R Z2142 u58 58),(R Z3183 u58 58),Z4072⟩⟩,⟨⟨(R u65 Z127 65),Z1515,Z2382,Z3665⟩,⟨(R u27 Z531 27),Z1763,Z2647,Z3876⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),(R (R u120 Z2910 120) u128 128),Z3990⟩,⟨(R u21 Z1145 21),(R Z2218 u105 105),Z3265,Z4089⟩⟩,⟨⟨(R u76 Z184 76),Z1546,Z2409,Z3724⟩,⟨Z619,Z1810,Z2682,Z3905⟩,⟨Z929,(R u101 Z1987 101),(R u122 (R u121 Z2977 121) 122),Z4022⟩,⟨(R u120 Z1217 120),Z2252,Z3327,Z4109⟩⟩,⟨⟨(R Z377 u16 16),Z1583,Z2456,Z3780⟩,⟨(R Z697 u16 16),Z1844,Z2753,Z3949⟩,⟨Z1021,Z2050,Z3052,Z4040⟩,⟨(R Z1313 u58 58),Z2276,Z3463,Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
