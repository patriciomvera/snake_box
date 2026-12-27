import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2506352 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 6510338081) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 118209782145171) (lf 1711436586065559612) (lf 118209782145171) (lf 118209782145171)) (node (lf 7315234853) (lf 3285391) (lf 7315234853) (lf 7315234853)) (node (lf 1630403) (lf 589876) (lf 1630403) (lf 1630403))) (node (node (lf 13221601413) (lf 127558852591782) (lf 13221601413) (lf 13221601413)) (node (lf 8117414157133615939732) (lf 3383707) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1387141674136125460) (lf 3416479) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1925327) (lf 1597512) (lf 1925327) (lf 1925327))) (node (node (lf 92919001325701) (lf 909419) (lf 92919001325701) (lf 92919001325701)) (node (lf 88521357631633) (lf 3391797) (lf 88521357631633) (lf 88521357631633)) (node (lf 33539064504349) (lf 10201137176) (lf 33539064504349) (lf 33539064504349)) (node (lf 14765555860) (lf 1015880) (lf 14765555860) (lf 14765555860))) (node (node (lf 10537312389) (lf 62129856913457) (lf 10537312389) (lf 10537312389)) (node (lf 30239321546759) (lf 3195211) (lf 30239321546759) (lf 30239321546759)) (node (lf 4362592303) (lf 10604216350) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 983147) (lf 1810525) (lf 1810525)))) (node (node (node (lf 1335431) (lf 59930430971941) (lf 1335431) (lf 1335431)) (node (lf 720660063086346376) (lf 210014103650366) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7449485359) (lf 3539315) (lf 7449485359) (lf 7449485359)) (node (lf 112163408068740) (lf 13087719478) (lf 112163408068740) (lf 112163408068740))) (node (node (lf 4764917767) (lf 57731273498665) (lf 4764917767) (lf 4764917767)) (node (lf 122608365609119) (lf 3309863) (lf 122608365609119) (lf 122608365609119)) (node (lf 1499191) (lf 3359103) (lf 1499191) (lf 1499191)) (node (lf 1679437) (lf 15436636262) (lf 1679437) (lf 1679437))) (node (node (lf 84672462880915) (lf 68727060930661) (lf 84672462880915) (lf 84672462880915)) (node (lf 88521223381137) (lf 3359031) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738221977629) (lf 86871887822876) (lf 35738221977629) (lf 35738221977629)) (node (lf 14899929238) (lf 819296) (lf 14899929238) (lf 14899929238))) (node (node (lf 30238650327047) (lf 9445818464106941382832) (lf 30238650327047) (lf 30238650327047)) (node (lf 127005875314855) (lf 3318163) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309023) (lf 1335368) (lf 4228309023) (lf 4228309023)) (lf 68725987057693))) (node (node (node (lf 873787397950718084) (lf 1892455) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87971199107208) (lf 3227907) (lf 87971199107208) (lf 87971199107208)) (node (lf 35737416622121) (lf 3424633) (lf 35737416622121) (lf 35737416622121)) (node (lf 40136939708425) (lf 12214796342) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 11208417415) (lf 66527500754985) (lf 11208417415) (lf 11208417415)) (node (lf 1318945) (lf 3522857) (lf 1318945) (lf 1318945)) (node (lf 104465886920854) (lf 3539327) (lf 104465886920854) (lf 104465886920854)) (node (lf 6376005711) (lf 14362001480) (lf 6376005711) (lf 6376005711))) (node (node (lf 29139004465157) (lf 7584211047) (lf 29139004465157) (lf 29139004465157)) (node (lf 319523) (lf 3375425) (lf 319523) (lf 319523)) (node (lf 68723570810925) (lf 10469965852) (lf 68723570810925) (lf 68723570810925)) (node (lf 8120885321) (lf 16107044960) (lf 8120885321) (lf 8120885321))) (node (node (lf 118207768879251) (lf 1666398938913718322) (lf 118207768879251) (lf 118207768879251)) (node (lf 10920940892388331929636) (lf 3375461) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1441187619047702576) (lf 15436374118) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1826911))) (node (node (node (lf 2483200005) (lf 13208364209916567142438) (lf 2483200005) (lf 2483200005)) (node (lf 102815008776339) (lf 3326211) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691421747) (lf 3187075) (lf 3691421747) (lf 3691421747)) (node (lf 1679555) (lf 12885721152) (lf 1679555) (lf 1679555))) (node (node (lf 40134926016521) (lf 57731139051561) (lf 40134926016521) (lf 40134926016521)) (node (lf 35736342732825) (lf 3309867) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228358203) (lf 9664659472) (lf 4228358203) (lf 4228358203)) (node (lf 14966972615) (lf 876616) (lf 14966972615) (lf 14966972615))) (node (node (lf 10537312403) (lf 110620845065368920025317422) (lf 10537312403) (lf 10537312403)) (node (lf 55528894308389) (lf 3547567) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557073053) (lf 10603790366) (lf 106115557073053) (lf 106115557073053)) (node (lf 8120770585) (lf 16107044964) (lf 8120770585) (lf 8120770585))) (node (node (lf 118207768879239) (lf 8255135803) (lf 118207768879239) (lf 118207768879239)) (node (lf 1925293) (lf 3359079) (lf 1925293) (lf 1925293)) (node (lf 565315) (lf 11274879016) (lf 565315) (lf 565315)) (lf 6375989279)))) (node (node (node (node (lf 1106053) (lf 6510321697) (lf 1106053) (lf 1106053)) (node (lf 118209782210711) (lf 210014909087838) (lf 118209782210711) (lf 118209782210711)) (node (lf 7315365933) (lf 3457393) (lf 7315365933) (lf 7315365933)) (node (lf 1613893) (lf 786484) (lf 1613893) (lf 1613893))) (node (node (lf 1105927) (lf 130857387475110) (lf 1105927) (lf 1105927)) (node (lf 8117414155484147122316) (lf 3178773) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1387137825643986964) (lf 3441021) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794243) (lf 14362894422) (lf 1794243) (lf 1794243))) (node (node (lf 756683911430455428) (lf 876643) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 106113677910173) (lf 3424565) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860085) (lf 10201333784) (lf 68723570860085) (lf 68723570860085)) (node (lf 1761367) (lf 14362083414) (lf 1761367) (lf 1761367))) (node (node (lf 1237015) (lf 13577312605488510992464) (lf 1237015) (lf 1237015)) (node (lf 56628540153895) (lf 3244363) (lf 56628540153895) (lf 56628540153895)) (node (lf 4362592287) (lf 1335348) (lf 4362592287) (lf 4362592287)) (node (lf 68725987057755) (lf 1925240) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 1597575) (lf 13134568226422340206660) (lf 1597575) (lf 1597575)) (node (lf 720660063086346376) (lf 2105536) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7449600047) (lf 3252619) (lf 7449600047) (lf 7449600047)) (node (lf 1630279) (lf 12214403126) (lf 1630279) (lf 1630279))) (node (node (lf 10134560903) (lf 66528037642343) (lf 10134560903) (lf 10134560903)) (node (lf 122608365592731) (lf 3375401) (lf 122608365592731) (lf 122608365592731)) (node (lf 1396149973036711974) (lf 3383707) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 7315497029) (lf 16107724912) (lf 7315497029) (lf 7315497029))) (node (node (lf 1220629) (lf 110016382146554406048989228) (lf 1220629) (lf 1220629)) (node (lf 106113677893785) (lf 3424567) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311925) (lf 10469572636) (lf 68723839311925) (lf 68723839311925)) (node (lf 14430027926) (lf 15435874400) (lf 14430027926) (lf 14430027926))) (node (node (lf 84023517438318590189256710) (lf 1007715) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 127005875364007) (lf 3375457) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691372703) (lf 14362632278) (lf 106115691372703) (lf 106115691372703)) (lf 68725718491165))) (node (node (node (lf 1089541) (lf 61029942616103) (lf 1089541) (lf 1089541)) (node (lf 87971199090824) (lf 3252619) (lf 87971199090824) (lf 87971199090824)) (node (lf 35737416572945) (lf 3449251) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436416069) (lf 12885491776) (lf 5436416069) (lf 5436416069))) (node (node (lf 13355901063) (lf 66528037642341) (lf 13355901063) (lf 13355901063)) (node (lf 35736342749213) (lf 3162411) (lf 35736342749213) (lf 35736342749213)) (node (lf 12752183446) (lf 85771570872336) (lf 12752183446) (lf 12752183446)) (node (lf 7449731143) (lf 786504) (lf 7449731143) (lf 7449731143))) (node (node (lf 10182728842672787832836) (lf 7584211023) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1368227) (lf 3408193) (lf 1368227) (lf 1368227)) (node (lf 68723570810909) (lf 10469998620) (lf 68723570810909) (lf 68723570810909)) (node (lf 8120967241) (lf 983136) (lf 8120967241) (lf 8120967241))) (node (node (lf 87421443301511) (lf 25233924200) (lf 87421443301511) (lf 87421443301511)) (node (lf 10920940888539839889416) (lf 3391845) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1441187619047702560) (lf 16107462768) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 6510338135))) (node (node (node (lf 4630683653) (lf 128108608413863) (lf 4630683653) (lf 4630683653)) (node (lf 51129505521685) (lf 3350935) (lf 51129505521685) (lf 51129505521685)) (node (lf 3959857203) (lf 3219847) (lf 3959857203) (lf 3959857203)) (node (lf 1794253) (lf 126456722931776) (lf 1794253) (lf 1794253))) (node (node (lf 84122371432583) (lf 66528037642313) (lf 84122371432583) (lf 84122371432583)) (node (lf 53330676293661) (lf 3326251) (lf 53330676293661) (lf 53330676293661)) (node (lf 94905178124558541550665754) (lf 9664692240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13893165199) (lf 1925192) (lf 13893165199) (lf 13893165199))) (node (node (lf 86321931657349) (lf 1080995317913600174) (lf 86321931657349) (lf 86321931657349)) (node (lf 88255274378863047984037892) (lf 3227973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 117658348077086) (lf 1564735) (lf 1564735)) (node (lf 6376104027) (lf 983140) (lf 6376104027) (lf 6376104027))) (node (node (lf 118209782161559) (lf 68726792364093) (lf 118209782161559) (lf 118209782161559)) (node (lf 1053944579064430754) (lf 3457383) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 680003) (lf 11275075624) (lf 680003) (lf 680003)) (lf 122610245099679)))) (node (node (node (node (lf 1335429) (lf 12986944728738600452128) (lf 1335429) (lf 1335429)) (node (lf 118209782145159) (lf 210014909087806) (lf 118209782145159) (lf 118209782145159)) (node (lf 3288719399) (lf 3482023) (lf 3288719399) (lf 3288719399)) (node (lf 11953832472922519257092) (lf 983092) (lf 11953832472922519257092) (lf 11953832472922519257092))) (node (node (lf 4764803079) (lf 1908841) (lf 4764803079) (lf 4764803079)) (node (lf 8117414157133615890572) (lf 3277079) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11363464594523139899412) (lf 3506557) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1925339) (lf 786499) (lf 1925339) (lf 1925339))) (node (node (lf 96217938927759) (lf 1007723) (lf 96217938927759) (lf 96217938927759)) (node (lf 88521357598865) (lf 3473717) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570860061) (lf 10201366552) (lf 68723570860061) (lf 68723570860061)) (node (lf 14899929286) (lf 15772336214) (lf 14899929286) (lf 14899929286))) (node (node (lf 30238650343447) (lf 13577312605488510992432) (lf 30238650343447) (lf 30238650343447)) (node (lf 56628540137479) (lf 3293515) (lf 56628540137479) (lf 56628540137479)) (node (lf 4228341815) (lf 12215148598) (lf 4228341815) (lf 4228341815)) (node (lf 68725718605853) (lf 1015915) (lf 68725718605853) (lf 68725718605853)))) (node (node (node (lf 1335443) (lf 13134568226422340206628) (lf 1335443) (lf 1335443)) (node (lf 87971199107220) (lf 3162371) (lf 87971199107220) (lf 87971199107220)) (node (lf 16040452263) (lf 3375481) (lf 16040452263) (lf 16040452263)) (node (lf 127008023044231) (lf 12214599734) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 13355786375) (lf 62129454243881) (lf 13355786375) (lf 13355786375)) (node (lf 7010483411371519295630) (lf 3408169) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1396149973036711958) (lf 3408255) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 7315628109) (lf 983107) (lf 7315628109) (lf 7315628109))) (node (node (lf 29139004465171) (lf 132507057627309) (lf 29139004465171) (lf 29139004465171)) (node (lf 106113677861009) (lf 3522871) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723839311901) (lf 10469769244) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510272585) (lf 876640) (lf 6510272585) (lf 6510272585))) (node (node (lf 87421443301523) (lf 1007667) (lf 87421443301523) (lf 87421443301523)) (node (lf 1384489) (lf 3490145) (lf 1384489) (lf 1384489)) (node (lf 106115691307167) (lf 786467) (lf 106115691307167) (lf 106115691307167)) (lf 14832853149))) (node (node (node (lf 1409359877) (lf 13208364209916567371814) (lf 1409359877) (lf 1409359877)) (node (lf 32437673631771) (lf 3260675) (lf 32437673631771) (lf 32437673631771)) (node (lf 62126769446953) (lf 3473785) (lf 62126769446953) (lf 62126769446953)) (node (lf 12175328519692063703106) (lf 117660629778496) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 13356032135) (lf 66527500738633) (lf 13356032135) (lf 13356032135)) (node (lf 35736342749201) (lf 3195179) (lf 35736342749201) (lf 35736342749201)) (node (lf 12282282134) (lf 86871082516496) (lf 12282282134) (lf 12282282134)) (node (lf 7449862223) (lf 819272) (lf 7449862223) (lf 7449862223))) (node (node (lf 86321931657363) (lf 7584210991) (lf 86321931657363) (lf 86321931657363)) (node (lf 29140078370853) (lf 3440961) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570745373) (lf 10940039198) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510157849) (lf 1015904) (lf 6510157849) (lf 6510157849))) (node (node (lf 118208171548823) (lf 1024123) (lf 118208171548823) (lf 118208171548823)) (node (lf 10920940892388331929608) (lf 3424613) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1441187619047604256) (lf 983075) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 6510338127))) (node (node (node (lf 10000343173) (lf 131407143297191) (lf 10000343173) (lf 10000343173)) (node (lf 103914386186381) (lf 3416479) (lf 103914386186381) (lf 103914386186381)) (node (lf 3557187603) (lf 3375485) (lf 3557187603) (lf 3557187603)) (node (lf 1925325) (lf 12885884992) (lf 1925325) (lf 1925325))) (node (node (lf 92919001325703) (lf 66527500509225) (lf 92919001325703) (lf 92919001325703)) (node (lf 53330676293649) (lf 3178801) (lf 53330676293649) (lf 53330676293649)) (node (lf 1548349) (lf 10939990040) (lf 1548349) (lf 1548349)) (node (lf 53331750363153) (lf 16107044936) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 10537345173) (lf 1974385) (lf 10537345173) (lf 10537345173)) (node (lf 1368103) (lf 3293509) (lf 1368103) (lf 1368103)) (node (lf 35738356211743) (lf 10603986974) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967087323) (lf 15436021862) (lf 14967087323) (lf 14967087323))) (node (node (lf 100615985488019) (lf 1711436586065690716) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094042157) (lf 3178861) (lf 4094042157) (lf 4094042157)) (node (lf 811075) (lf 11275272232) (lf 811075) (lf 811075)) (lf 122609976598687)))) (node (node (node (node (lf 1597573) (lf 6913040483) (lf 1597573) (lf 1597573)) (node (lf 1253401) (lf 210014908956734) (lf 1253401) (lf 1253401)) (node (lf 4228259887) (lf 3359091) (lf 4228259887) (lf 4228259887)) (node (lf 13758931077) (lf 105565330604086) (lf 13758931077) (lf 13758931077))) (node (node (lf 2617434119) (lf 66527500755045) (lf 2617434119) (lf 2617434119)) (node (lf 1302559) (lf 3178789) (lf 1302559) (lf 1302559)) (node (lf 1387141674136010772) (lf 3539325) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1053962173398220994) (lf 1597536) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 1543675923) (lf 1958123) (lf 1543675923) (lf 1543675923)) (node (lf 106113677910169) (lf 3522869) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977645) (lf 10201530392) (lf 35738221977645) (lf 35738221977645)) (node (lf 122060220711062) (lf 14362280022) (lf 122060220711062) (lf 122060220711062))) (node (node (lf 30238650327059) (lf 9445818464107210014896) (lf 30238650327059) (lf 30238650327059)) (node (lf 88859811084653856798556166) (lf 3342667) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 589859) (lf 4228309039) (lf 4228309039)) (node (lf 68725987057741) (lf 1015928) (lf 68725987057741) (lf 68725987057741)))) (node (node (node (lf 1597587) (lf 13134550210374361710628) (lf 1597587) (lf 1597587)) (node (lf 84122707067016) (lf 3187075) (lf 84122707067016) (lf 84122707067016)) (node (lf 1450033) (lf 3408249) (lf 1450033) (lf 1450033)) (node (lf 1035941177349128326) (lf 126456051843126) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 13355835527) (lf 66527500755017) (lf 13355835527) (lf 13355835527)) (node (lf 8191210140627843072142) (lf 3457321) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1396146124410372118) (lf 3441023) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 13758931085) (lf 1597560) (lf 13758931085) (lf 13758931085))) (node (node (lf 29139004497941) (lf 1957999) (lf 29139004497941) (lf 29139004497941)) (node (lf 303139) (lf 3391803) (lf 303139) (lf 303139)) (node (lf 33538661785629) (lf 10469802012) (lf 33538661785629) (lf 33538661785629)) (node (lf 8120967255) (lf 1925216) (lf 8120967255) (lf 8120967255))) (node (node (lf 100615582834835) (lf 811059) (lf 100615582834835) (lf 100615582834835)) (node (lf 26940786663461) (lf 3514795) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015642808479) (lf 1335392) (lf 105015642808479) (lf 105015642808479)) (lf 14832738461))) (node (node (node (lf 4630585349) (lf 13208337187768711561254) (lf 4630585349) (lf 4630585349)) (node (lf 87421711769747) (lf 3293443) (lf 87421711769747) (lf 87421711769747)) (node (lf 91882494649641645491191824) (lf 3539321) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1695949) (lf 12885688384) (lf 1695949) (lf 1695949))) (node (node (lf 1122313) (lf 66527500738601) (lf 1122313) (lf 1122313)) (node (lf 53330676293663) (lf 3244331) (lf 53330676293663) (lf 53330676293663)) (node (lf 104465886920854) (lf 9664462864) (lf 104465886920854) (lf 104465886920854)) (node (lf 14027448519) (lf 15435874376) (lf 14027448519) (lf 14027448519))) (node (node (lf 10268876947) (lf 7449927759) (lf 10268876947) (lf 10268876947)) (node (lf 29139809902597) (lf 3522881) (lf 29139809902597) (lf 29139809902597)) (node (lf 106115557187741) (lf 13087522846) (lf 106115557187741) (lf 106115557187741)) (node (lf 8120967193) (lf 15435874404) (lf 8120967193) (lf 8120967193))) (node (node (lf 100615582834823) (lf 1007675) (lf 100615582834823) (lf 100615582834823)) (node (lf 10994736881380318609442) (lf 3539301) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1441187618913386528) (lf 1335416) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 6510338079))) (node (node (node (lf 13221568645) (lf 130857454854342) (lf 13221568645) (lf 13221568645)) (node (lf 8117288054694580748428) (lf 3547567) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1387141674136125476) (lf 3391869) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1695939) (lf 589891) (lf 1695939) (lf 1695939))) (node (node (lf 84122371432581) (lf 893035) (lf 84122371432581) (lf 84122371432581)) (node (lf 88521357631641) (lf 3375413) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222026805) (lf 13087473688) (lf 35738222026805) (lf 35738222026805)) (node (lf 6107586579) (lf 983112) (lf 6107586579) (lf 6107586579))) (node (node (lf 10268876933) (lf 62129856946225) (lf 10268876933) (lf 10268876933)) (node (lf 30239724216359) (lf 3342661) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592311) (lf 10604183582) (lf 4362592311) (lf 4362592311)) (node (lf 14967070875) (lf 15436054630) (lf 14967070875) (lf 14967070875))) (node (node (lf 118208171532435) (lf 1711436586065690684) (lf 118208171532435) (lf 118208171532435)) (node (lf 7315267629) (lf 3211631) (lf 7315267629) (lf 7315267629)) (node (lf 1614019) (lf 1597492) (lf 1614019) (lf 1614019)) (lf 122610177917086)))))
set_option maxRecDepth 65536 in
private def p2506352 : Prog := (q (q (q (q (q (q (q (q (w 0x5a41f4c275050d 0xbce19082f287d7 0xfaa1f6c32b0591 0xc8418f43ef83ee) (w 0x59c06f812a87e3 0xa9c15b80db01ee 0xa34148828f0526 0x46409640db8002)) (q (w 0xfce1958328854f 0xa0414383f5863a 0x1b4039801087ef 0x1ce063809080db) (w 0xfe6194832b0619 0xb821fdc32105a5 0x31c1ae43fd8636 0xcac17543ff8122))) (q (q (w 0xc1c13842eb8652 0xc4c16143078542 0xffe1ff83968587 0xbb2200c2a1057d) (w 0xfec16042ed85de 0x100e00a812285df 0xa1a202c2750509 0xb42203c27502be)) (q (w 0xb24095440987da 0x103608c81228817 0x65415c82e905c9 0x56c09942e581ee) (w 0x3dc14d82ba881f 0xb04190830e8577 0x9be137820e8823 0xbae10282eb07d5)))) (q (q (q (w 0xb02209c2510511 0xebc00844158642 0x32c1cb43af86ee 0x106605f835c882f) (w 0xb54188c3130621 0xbe619582f885ab 0x3da20dc26d050d 0xd5c00842b98572)) (q (w 0x1d403c807106aa 0xe8c036835a86ab 0xd92036c35506d6 0x5ca069c0d3026a) (w 0xb0c19143558812 0x57c0b942c38502 0xb0414e82d306af 0xa02160c1190242))) (q (q (w 0x9d4140435b83d2 0x107613a827e8813 0xa021fac3f504fd 0xb4418e81730406) (w 0x57c09582c90656 0xfda101c14b04ea 0xd5409542c984ea 0xfec18f432b82be)) (q (w 0x7a4161811e86ab 0xbfa161c27502a6 0xfde12c819507fa 0xb2e19783130595) (w 0xa42197c2870256 0xfee00082b70616 0x102a1fec119023d 0x46409542a18542))))) (q (q (q (q (w 0xa6614d82988817 0xcba13ec27504f9 0xa6e13a81f702d2 0x484177c2ef02e5) (w 0x6dc12681a6865f 0x6de0c0826904ce 0x2126c35504fd 0xac2133c2930522)) (q (w 0xa7c1664269853e 0xa4e14f82c68523 0x3da14fc3fb01ed 0x9ac10542b1856e) (w 0xade17181948417 0x2163c3050605 0xaba146c28f051a 0xc7c204428f860a))) (q (q (w 0xa761ab82d3053a 0x722157c119025d 0x282166c06303e2 0x9b414040a1812e) (w 0x16404b804884db 0xc0e0ae840a85c7 0x5da177c2ef023d 0x60c0e041778226)) (q (w 0xd561288282863f 0x55e0ab815901f5 0x56601980350269 0xca217ac31305e9) (w 0xc1417d43138802 0x34e03d80d285f7 0x232182c24904fd 0x200ec091003a)))) (q (q (q (w 0x81c10a42998532 0x4c60ad81308653 0x34a16bc2d905ad 0xfd41f440d38252) (w 0x63e0c0818e85b3 0x96a0bfc17f0311 0x8fc1254189848e 0x34606880e6848f)) (q (w 0x962073c1790309 0x3e40db41798482 0x33e06780da81f3 0x206dc2970001) (w 0xacc07b4001852a 0x3de15a80f6830b 0x65209dc2cf0275 0xb9c0ca41b785c2))) (q (q (w 0x92e1848270832b 0x61209dc3210275 0xc6c07b41858632 0x6de18d81b681ef) (w 0x212cc30b05b5 0xba416e40018602 0x36e17480da84b7 0x420cfc19f0021)) (q (w 0x66400841818302 0x68e0d180108333 0x42138c3a10021 0xe8c00842958756) (w 0xace1c48010852f 0x4215ac3a90021 0xe9c00842cf867e 0x461bf801085b7)))))) (q (q (q (q (q (w 0x69a007c00f034d 0x2c0d34007800e 0x69e1b482708017 0xa5a138c3730529) (w 0xd94159429586d6 0xace1b882b4852f 0xb6a15ac33d059d 0xd8c00842cf86de)) (q (w 0x364137811e8023 0x5240a5835284df 0x8f411b83b485b7 0x47408d829e85bb) (w 0x476093812101ae 0xb8620a82f304dd 0x46413984110241 0x9cc16a817285cf))) (q (q (w 0xed2174c16305ab 0xefa180c2330476 0x38c194430983aa 0x1fe03f80488617) (w 0x4b2184c1d70611 0x9fc1f2406580ca 0xc1218cc23f048a 0x840bf431b84ea)) (q (w 0x42414241af835e 0x61415e4321820e 0xa6416f4117822e 0x90c10642bd81ce) (w 0xcf6083812a85bf 0xca2014c029042d 0xa2082c109020a 0x9041414029804e)))) (q (q (q (w 0x8fc16f4245848a 0x82e105827e85bf 0x4da194c01901e5 0x7c40e3433f8106) (w 0xc520c5c0630316 0x2c14a42fb85f6 0xa561e2800f000e 0x85a1b1c2d702e5)) (q (w 0x81c114830b0366 0x9340b941b381c6 0xa8615082aa849b 0xd9616883ed0259) (w 0x2321b4c14b04fd 0xb40c7436b80f6 0x7a40a982c886e3 0x11602280ac8593))) (q (q (w 0x63a056c07b0395 0x72c0e483738372 0xfe01f808886ff 0x2140e5405b80b6) (w 0x2260af812c810b 0xd5a1c4c1d3073d 0xe921abc1490176 0x2321c4c3ad0712)) (q (w 0xc3c13943a1818e 0xbda1d3c2f30747 0x6e40e543a98526 0x46403241b98392) (w 0xd961b2817280cb 0x192089c11302e9 0xcc0e4406582d2 0xc40e543ab838a))))) (q (q (q (q (w 0xeb608c81208063 0x9ca1e2c1490241 0x46404443e5861a 0xfd602f808e8113) (w 0x7fa1fdc07b0391 0x52417441dd83ba 0x104601680ac8803 0x6520cdc19b03fd)) (q (w 0x6414c81ad03b6 0x47c140812104fe 0x9d40a9835a84ff 0x9cc17d82148503) (w 0xbee20880908533 0xa121adc3ed07c9 0xc7a165c15f0596 0xd6c205431f8096))) (q (q (w 0xd9c0e9837487cb 0x2940d781c086cf 0x6be1b3836c814b 0x83a185c2290615) (w 0xa7a1b3c20701b2 0x41c09c80470052 0x4bc0788123023e 0xa4413482930816)) (q (w 0x41e0d780e30232 0x41c07880fd023d 0x38c08c82690526 0x42c15080f081fb) (w 0xc2c0718229020a 0xa402380da820b 0x48c107812f0036 0xaac20a82f307da)))) (q (q (q (w 0x81c1c48119055a 0x6bc071822901b2 0xa4c20180fc8037 0x39a014c3890232) (w 0x83400b81910356 0x3cc01482f7041e 0x85c15c825b0036 0x41410380e30452)) (q (w 0xc2c12080d90232 0x6fc125401b835e 0x96407340fd84f2 0xaf2073c1ab056e) (w 0x3fc00d80e701fa 0x83c10681910356 0x6cc1c4802905ee 0x94078830b0482))) (q (q (w 0x38c114821701e6 0x83a012c1af040e 0xef2073c1230752 0x3f618083d9046a) (w 0xf0c082c1d10765 0x73c0e983b0820f 0x4e608c82028217 0x4b4095802700d5)) (q (w 0xac01681c680d7 0x4ae1fc82728057 0x6bc08e419187d6 0x6ae0d7828c823b) (w 0x99a000c1af0001 0x6bc06d41b3835e 0x6fe0d782b881b7 0xac20e8c1af0575))))))) (q (q (q (q (q (q (w 0x6bc0c24203835e 0x3de0d780f6830b 0x45a107c1af05c9 0x6bc13f4117835e) (w 0x7dc1f483e6835f 0xaa4068421782c6 0x74c1e040d181b6 0x7dc1f482170497)) (q (w 0x7341df421782c6 0x85c1b1833084b3 0xb3a10bc0b702c6 0xf3c00780070016) (w 0x48e06c812284b7 0x94c14181b104c5 0xc54163830d07e6 0x94e03d81348363))) (q (q (w 0x98e03780570119 0x9ca133c0e30815 0x74c12d42798622 0xf8c0d281a1033a) (w 0x40c00d419d8776 0x464133811f02ca 0xaac17c83ed082a 0x36415682f3041a)) (q (w 0x3c400dc229040e 0x1c402b808e8343 0x9fe09583e8834b 0x8a407180d90341) (w 0x72c1b8808a8343 0xc601a8030851b 0x23214fc035031d 0xec04842a180ba)))) (q (q (q (w 0xaa606c811e8077 0xa0a017c02f031d 0xbf20c7c1f504ae 0x1f41714185830a) (w 0x80c07081b280fb 0x7e00f81c083eb 0x9441aa826b0429 0x102c077811e8407)) (q (w 0xb5c148829302e2 0x1ac00082a481df 0x1ae0af82668003 0x364103802901e5) (w 0x85606582a08053 0xca212bc0bd0225 0x354067426b802a 0x49a067c0d90232))) (q (q (w 0xc1a141c0d5029e 0x38c10c411b8236 0x3ee0ce80fa8433 0x1a0abc19d02ad) (w 0x6740054007833a 0x3e0ce800e8017 0x6fa0cec2070419 0xd3209fc13f028e)) (q (w 0x31419941478832 0x32419a42a5817e 0x992155c2a50692 0x602132c32104aa) (w 0x61412342ad82b2 0x5be0b78136830b 0x33a123c2f90049 0x9a412340cf81ae))))) (q (q (q (q (w 0x36410682f705e2 0x47206bc119040e 0x8cc1e4411d8506 0xfcc101420d87a2) (w 0x2c0d3420385f2 0x672123c00f000e 0x36c09f419d8452 0x3ae075816e827f)) (q (w 0xd9a06ac0d5023d 0x8a406b416f8452 0xa3c06c802481af 0x89c1db402585f2) (w 0x8bc1eb4283846a 0x6fa141c283076a 0x2820a7c141029e 0xa8c02940a180b2))) (q (q (w 0x102a029c3890356 0xb3a0b3c16701be 0x49a0d5c05700be 0x36a093c2e1063e) (w 0x36e0a7804d00a2 0x48a0a7c1190551 0xbdc134829304d6 0x8a406c80d7033a)) (q (w 0xa206bc0e30232 0x412014c26901c6 0xb7c0144105839e 0x4440ba402981b2) (w 0x38c101411182c2 0xe6c113839882c3 0xf2411a83b282eb 0x11e0238052833b)))) (q (q (q (w 0x6fe082825907a5 0x90c12082310531 0xf340e983b8839f 0x37c0fa420387c2) (w 0xadc0f2805283eb 0x4ea029c3890366 0xd409b4095812a 0x4ee07183e4806b)) (q (w 0x352099c16b0265 0x78c0ca40d582a2 0x656040804882d7 0x9e419183a70415) (w 0x78e0e981a68367 0x85a105c149042d 0x74c1b742178296 0x340048005034e))) (q (q (w 0x9d40958284800b 0xfec1b981ca801b 0x141bb412b80f6 0x89e0b48266800b) (w 0x8c618783f104f9 0x46415f80250589 0x6ce12481b2804b 0x90611582510019)) (q (w 0x90e00281810395 0x68c12381d504b5 0x1b40b48296848f 0x1b612181c300f6) (w 0x88410f810d0311 0xad40cc8246821b 0x1b6002819f00da 0xaca0b0c22d02c1)))))) (q (q (q (q (q (w 0x974112822b021a 0xebc002819f0302 0xa5c0418242821b 0x93c11180dd0816) (w 0x104c14480110566 0xc340ff829107e6 0x6040f88273062e 0xebc08681a3033e)) (q (w 0x6040e2800500da 0x8c41394011800a 0x440e6829480db 0x68c0cc819f04b6) (w 0x83a008c1a7000a 0x7940a2815504ca 0x9f40d8830503d6 0xc3c1f8824904ea))) (q (q (w 0xc54163830d07e6 0xfc413682a8821b 0x2f40bb4145882a 0x55607182ae817b) (w 0xbba0bbc1fb0391 0x7b400341898296 0x13c197419983de 0xa12027c1190172)) (q (w 0xfcc0298407036a 0xb4400c804d004e 0x624197836503d6 0x464195829d02e6) (w 0x5340af804f04ea 0x14e05a8112809f 0xe0a05ac18d0109 0xbaa05cc38103a6)))) (q (q (q (w 0x5fc0e0411383ee 0x65e0cb819a82e7 0x4d20c6c18d0395 0x17c00f40818102) (w 0x2e605c8384803f 0x24a089c1bd0225 0x1fa09ac05f0196 0x57c12b40998132)) (q (w 0x67e03a80728337 0xf4a008c01104e1 0x68e1a383bf03aa 0x3dc0bd817d0235) (w 0x3fc0bc82ff036e 0x76c0848261035a 0x10241b48319036a 0xa1c142817104e6))) (q (q (w 0xfcc169830f064e 0x9d415f84150526 0x76c1fb40f78296 0xa14084825f036a) (w 0xc5c16b8171050e 0x6b418c830d07e6 0x52c204827506d2 0x4ca07fc30f07e2)) (q (w 0x1dc17d40838106 0x4260dc828c80ef 0x432014c2290051 0x8bc1ef410d8466) (w 0x8bc1c7411b8782 0x4041fe41338716 0xc5c1498151083a 0xa5a080c30f07e2))))) (q (q (q (q (w 0x3c2056c181015a 0x1e416740f1867a 0x54073415180e2 0xff40798025002e) (w 0x81c08c80e30036 0x36c206401581b2 0x92c1ea401787fa 0x36e0c381c0804b)) (q (w 0x3c2017c1bb005d 0x39e06f829104d2 0x30404e804502ad 0x2760b68156808b) (w 0xe5a060c0790319 0x9d416c40f183a6 0x36420a812682af 0x49c0f08144824f))) (q (q (w 0x1c0cc80da828b 0x4603c801081b7 0x722077c11901dd 0x1c40e440118022) (w 0xb2c04440118022 0x26c090416d84ea 0x53408c804f0812 0x53603a83a08137)) (q (w 0x2320b8c169054d 0x31401f417980ea 0x9341048188807f 0x52c13a815f0232) (w 0x1405682b482f7 0xb9c0a9834882fb 0x1a409741818322 0x5241b2406981c2)))) (q (q (q (w 0x42c1e140e18232 0xce0198034825f 0xdf41bd81d306f1 0x102c01382a6806b) (w 0x6260e98342830f 0x51203fc09700fd 0x74c1ac418d8472 0x74c1c5419987de)) (q (w 0x6b619683ee834f 0x6c60388079075d 0xea0dac3ef06b1 0xf401a403b819a) (w 0x7cc1fd83c6807b 0x69c1c641b783e2 0x6f60e9834a8377 0x2b20e2c1bb0721))) (q (q (w 0x712056c29701a6 0x2403c81cb055a 0x6f2004c1a5015a 0x2e412582e702a6) (w 0x2b40c083d4815b 0x44a056c0b90506 0xce41e983e703d2 0x2b41a883bf06be)) (q (w 0x240cf83ab03e2 0x2c401d82150182 0x1e4047804b0122 0xee0e983b68013) (w 0x7ec12d40ad8796 0x6402340d383fa 0xd22023c1870033 0xeca05bc0bb016e)))))))) (q (q (q (q (q (q (q (w 0x32402d411383b2 0xb3c0f183ae80b7 0x18603080da8303 0x11206dc23f0309) (w 0x2cc2004045813a 0x561148014813b 0xd2020c0410069 0x3b4021403581d2)) (q (w 0x10404081808087 0x2ce0a583ac8103 0x4c0a181f501a1 0xd040338011035e) (w 0x194153840b030e 0x954148829307e2 0x7e418b830f0202 0x644139800d03e2))) (q (q (w 0x9d41dc839f04ba 0x3f40b482410232 0xeca006c3c104ba 0xed2008c34103ae) (w 0x9cc18783f10636 0x1dc02a818080cb 0x1ec065836b003a 0xe4c1a58011003b)) (q (w 0xc04032814b02a6 0xec4006838b0782 0xa9c1668190801b 0x461c683d502d2) (w 0x9cc18b829103a6 0x196082800d0476 0x103a03bc1d90311 0xfa41ea40d180f6)))) (q (q (q (w 0x1dc1fd81f101a2 0x9cc18683f303a6 0x41400680650476 0x1de01e800880cb) (w 0x340e980650785 0x414097400d820a 0x346078839280cb 0xe32074c1d70225)) (q (w 0x3b6031807b02e2 0x8340d940f186b6 0xe8a07ec3c907a2 0x40611b814b028a) (w 0x4f40a584170149 0x2e40e0818301fa 0x3f61ea805d03de 0xf4a0a1c04107e9))) (q (q (w 0xd720a2c3b303b2 0x361e980b9001a 0xd0c00680750391 0xf41ff4171828a) (w 0xd3408683d4830b 0xf341d2827301fa 0x340b883c901a6 0xf4c1e883b30476)) (q (w 0x22006c1450686 0x5fa004c0030822 0x65c0ee81c1003e 0x6ac047814d01a7) (w 0x1ec1fd81b90012 0x3f61cb81450686 0x7240cb81dd02e5 0x722086c1ab02a2))))) (q (q (q (q (w 0x7c11e81dd01e2 0xecc05c810d0082 0xd740a2834307a6 0x8f407881b8821b) (w 0xd0c1e980b90082 0x5440dc40f1828a 0x5341ae810d01e2 0x5141a183b30356)) (q (w 0x8d413940f1872e 0x3b41f6830d0792 0x5341ae80f1011e 0xf4c1d981ab0172) (w 0x3c60a28343072e 0x45a076c0ed06b9 0x6c07981030072 0x36400a81a101ae))) (q (q (w 0xbc057401581c6 0x541e4401b838e 0xf340b3826702ca 0x3f41c6800d04ba) (w 0x3041e5822f0172 0xd0c1e983b301e2 0x1e40c2835b028a 0x3c406083cb045e)) (q (w 0x5141a183d30766 0x560018076801b 0x8bc00681690276 0xecc07880c10796) (w 0xf4c05c80fd071a 0x41c1cb81450686 0x14c19b400d87a6 0xd340a380c902c6)))) (q (q (q (w 0x4041ea402f801a 0x50c1564039801a 0x1ec0e58039034a 0xf241b781050786) (w 0x52416a40538172 0x2e203bc0b1028e 0xe405c40af8112 0x18c05740398792)) (q (w 0xc5c14880390286 0x14c1c6819d04e6 0x19c09f40af801a 0xa44008835c8193) (w 0x14c0ce8273062e 0x12c05983d48023 0x4405380770116 0x9cc18b829302be))) (q (q (w 0x2bc0a8800d033a 0x41c05c8053071a 0x5141a1401187a6 0xd404040118022) (w 0x44095803900a7 0xe61d981d90686 0x18c1a6802f0541 0xa4407782a70292)) (q (w 0xd0c139831705ae 0xe41c6815f03b2 0xecc1e9823d001a 0x8d413f402f8172) (w 0x7241e483d503e2 0x57c017804102a2 0x7641a18039071a 0xf4c008800d0766)))))) (q (q (q (q (q (w 0xb7413f83d4805f 0xf4c01581f1007a 0xb4042838d02be 0x36006802f0022) (w 0xf4c00681130685 0x3408383d2801b 0x334021808e801b 0x460c0826300de)) (q (w 0x602015c293029d 0x1e003800b001e 0x2e01e80410301 0x37c15380c901dd) (w 0xa44034830302ba 0x1d401f400f8232 0x4640738016805b 0x5e13983170526))) (q (q (w 0x602017c11901a9 0xd4129403980be 0xd841408348806b 0xfe098841a807b) (w 0x17403a80bf0211 0x85c1af8309068e 0x18403f81808083 0x1d406081b902ee)) (q (w 0xc2402fc34700ba 0xd4410b835f0082 0xd3a020c3e703d2 0xf6a037c34500ba) (w 0xac17b40778472 0x106020800c8057 0x25c0508045013d 0x11600280c300b2)))) (q (q (q (w 0x24c04680710015 0x9ec01540598346 0x6b2015c0d702de 0x29411c813d024e) (w 0xf7402f835f077e 0x60c1ed80590056 0x32c00e81c10722 0xf9c0f4835100ba)) (q (w 0x68c04381e107a6 0x1a015c041073a 0x3ea020c1ef03da 0x15c0054005800a) (w 0x16603a8073029a 0x2ec1f0804f07cd 0xd41c8404f86a2 0xfbc02c835e80e7))) (q (q (w 0xf9c140831d07e6 0xf4c1ce83510346 0xf6c06c82c280ff 0xf9c08c83d306a2) (w 0x4aa03fc39100fe 0x106a040c1a30012 0x77400f4085881e 0x12c008814d011e)) (q (w 0xa4c1f98085024a 0xf4c1408327063a 0x7c403d81b90012 0xf9c0a981a307f6) (w 0xd41a883db01b2 0xe7403f81a30102 0x13402880008023 0x13c00840018232))))) (q (q (q (q (w 0x56c19f404d87a6 0xd44105835f0592 0xf9c0f880310022 0xe440d1812b07f6) (w 0x1ca018c3d3009a 0xc601881a3009a 0xf6c03b819304dd 0xbd417681b7040a)) (q (w 0xc9c19183250526 0x5241df802b0812 0xe4401883510176 0xf4c00881a3009a) (w 0x154005401187ce 0x4d2015c091011a 0xac03881b10016 0xe740d180110196))) (q (q (w 0xa6c0a6835e8063 0xe44071805d07ce 0xc408c83dd003a 0x68c008801d0722) (w 0x2fc0bc404d873a 0x1741f3821706be 0x134027c0110346 0x85c1f3404d87a6)) (q (w 0xf4c027803080a3 0x68c043805e8063 0x722026c04d0022 0x18c05281b903ba) (w 0xa440c6812d027a 0xfbc0b48331065a 0xe4402e811907b6 0xe7406583e7003a)))) (q (q (q (w 0xf4c1df80110346 0x144026835f0062 0x461e9804d06be 0x4600881bf078d) (w 0x3200ec0570071 0xe6008803183a6 0x26c059804707f9 0x11e0a5815f0112)) (q (w 0x5aa026c1d30021 0x3a4008404f83ce 0x14401c834080a3 0x5540c5821880a3) (w 0x4d40c0405582c2 0xac03880790016 0x27400083c48017 0xa4c02880870712))) (q (q (w 0xa440af81870232 0xae0088273062e 0x15e028807501d9 0x42005c00b00a1) (w 0x14c047405f8216 0x740dd805380f6 0x44028805f0182 0x64090405f801a)) (q (w 0x660288087023e 0x55a012c0250021 0xed40bd82090402 0x3dc08f827303a6) (w 0xe24012814b01fe 0x4408c8211001a 0x202fc05f02be 0xb04168802707da))))))) (q (q (q (q (q (q (w 0x82c1ab80e10656 0x21c1c480bb0292 0x60af811900a2 0xe4a013c1050021) (w 0x17c068407183a6 0x32c00540738022 0x74c085834b0017 0x1cc00680510022)) (q (w 0xfcc02c81b480ef 0xa0418e81d30216 0x1cc008800d00ee 0x194008407380a2) (w 0x1de125801080cb 0xe1a039c0730049 0x69a01ac395006a 0x19400a801d00a6))) (q (q (w 0x1cc01a800d0022 0xd6028805f004e 0x42013c027025d 0x11c1c5405380e2) (w 0xc5c1498291010e 0x74c028830f07e2 0x4413980530406 0xf0202fc00d00ee)) (q (w 0xd41ef8011045e 0xc4c00c407380be 0x394109816d080a 0xec0af81190296) (w 0x1940e181390002 0x1cc02f8011006a 0x4401a8133001a 0xd4008817500be)))) (q (q (q (w 0x18c1bf400180be 0x46401a8169025a 0x560288065002a 0x16400a803106b1) (w 0x19413983170522 0x5600880510002 0x2e032800b00a1 0xd4008811b0029)) (q (w 0x1640058348802b 0xfc41f9828107de 0x144032830f061a 0x2c14182728017) (w 0x440008035002a 0x600881bb001a 0xd409581590395 0x194028800100f6))) (q (q (w 0x4440a4811c8003 0xb5c00083890406 0x69a005c3170526 0x11c1ef40158112) (w 0xa44028808700d6 0xc3c1f883170526 0x4400082730406 0x440388011034e)) (q (w 0x77c02481808033 0xa9400781ff0026 0xe240cd802b0556 0x14400e831705ae) (w 0x70c00082730406 0x6e404681a70022 0x144060801d0392 0x18c00a400f8022))))) (q (q (q (q (w 0x9cc18b8291001e 0x3400c80530022 0x4e02e8172801f 0x5cc025800b0379) (w 0x65c0ee8013016e 0x8c001801100a2 0x42405480328007 0x1ec1bf81cb07f6)) (q (w 0x48c1e2806e8017 0xfc001800b0096 0x4043837f053e 0x72c18683f30526) (w 0xfec0f8807b0372 0xcd2001c31700a2 0x28c09e82e9017a 0xc5c16b805100b6))) (q (q (w 0x2e008800104e6 0x2c16d82e90079 0x7c010808b0162 0x7740ef81730382) (w 0xfc4028819703fe 0x2e0088273061e 0x4a403e806102f9 0x56140833a8027)) (q (w 0x29c02880c50556 0x45407c83d88033 0x3cc07a80d9021e 0x4dc06e821b043a) (w 0x2640ca80050156 0x14403d80eb0002 0xb400a8332800b 0x22c01b800502fa)))) (q (q (q (w 0x4c16d80bd0032 0x7400581770516 0x4a40438003016a 0xfc418b826905ae) (w 0x440008273061e 0x1ec0dc81cb07f6 0x34029800f00a2 0x9dc0a080948007)) (q (w 0x4b400b8067019e 0xe2408c816900d2 0x9cc18b8291061e 0xa002c0110002) (w 0xe008800105ba 0xf2c1c6822706b9 0xa4402a400b8002 0x9cc18682f9062e))) (q (q (w 0x3612880110002 0x9cc18683f30331 0xc5c148800b0022 0x2e012801104e6) (w 0x1c03681a901b5 0x7440fe81fb009e 0x73c0ad81650036 0x38c1338029031e)) (q (w 0xbe418782f30712 0x44017830d07e6 0xa4400081670526 0x31c03a8275062e) (w 0x44056800300a2 0xbcc01483c8800f 0x418682f9061e 0x1c1e58007062e)))))) (q (q (q (q (w 0x9cc012800b04ba 0x341ec40078022 0xc3c17983170052 0x4139830d05f2) (w 0x1c00880ad0022 0x1c01c838a800f 0x2e0d38010800f 0x6e40e480d30115)) (q (w 0xd82006c0c1003a 0xa4403182a702d2 0x3e0088273062e 0x9141b0800506a5) (w 0x72400681f10196 0x9cc18683f30006 0x3c02880070022 0xfbc0268358800b))) (q (q (w 0x9cc03b830d07e6 0x114021400d8022 0x3e03080410302 0x4e140804d0695) (w 0x4a00ac153029d 0x5dc0dc808b001e 0x1dc0068075018e 0x9cc18783f10006)) (q (w 0x30400e80110002 0xd72006c051000e 0x440e481f10322 0xa4402b8005001a) (w 0x340088273062e 0xf5400a83c8800b 0x6e4045800f069a 0x1403a80c702ee)))) (q (q (w 0x144060801d001a 0x9cc18b82930006 0x1600380110002 0x16002838d0016) (w 0x740b9801f011d 0x240dc819703ba 0xc028807b07f6 0xc0028083000a)) (w 0x9c000801105ba 0xb90022 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2506352 : (runProg 5 (evenMask 217) (s2506352,get4 s2506352 0) p2506352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h63 h64 h92 h100 h106 h112 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u44 Z2442 44),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z554,(R (R Z3181 u58 58) u64 64),Z554,Z554⟩,⟨(R u21 Z1083 21),Z3823,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4038 u90 90) u100 100),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z2644 u113 113) u123 123),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z720,Z3341,Z720,Z720⟩,⟨(R (R Z1311 u28 28) u58 58),Z3875,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 Z1896 101),(R Z4080 u100 100),(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z181,(R u37 (R u21 Z2716 21) 37),Z181,Z181⟩,⟨Z805,Z3564,Z805,Z805⟩,⟨Z1506,(R Z3928 u100 100),Z1506,Z1506⟩,⟨(R (R u106 (R Z2165 u105 105) 106) u108 108),(R (R Z4112 u100 100) u126 126),(R (R u106 (R Z2165 u105 105) 106) u108 108),(R (R u106 (R Z2165 u105 105) 106) u108 108)⟩⟩,⟨⟨(R u106 Z503 106),Z2866,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z944,Z3663,Z944,Z944⟩,⟨(R u63 Z1562 63),(R Z3979 u126 126),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2329,(R Z4156 u124 124),Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2554,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z612 u92 92),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u21 Z1133 21),Z3841,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R Z1761 u100 100) u114 114),Z4052,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z103 1),Z2651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z760,Z3505,Z760,Z760⟩,⟨Z1341,Z3880,Z1341,Z1341⟩,⟨Z1905,Z4090,Z1905,Z1905⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z2764,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z814,Z3572,Z814,Z814⟩,⟨Z1512,Z3940,Z1512,Z1512⟩,⟨(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z4133 u112 112) u114 114),(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R (R Z2219 u105 105) u108 108) u123 123)⟩⟩,⟨⟨Z529,Z2910,Z529,Z529⟩,⟨Z971,Z3756,Z971,Z971⟩,⟨(R u63 Z1572 63),(R Z3994 u100 100),(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2345⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2594,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z616 u92 92) u108 108),Z3321,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1187,Z3860,Z1187,Z1187⟩,⟨Z1822,(R Z4062 u124 124),Z1822,Z1822⟩⟩,⟨⟨(R u65 Z128 65),Z2656,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z777,Z3515,Z777,Z777⟩,⟨(R (R Z1388 u89 89) u92 92),Z3886,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u37 Z1960 37),(R Z4104 u100 100),(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z476,(R u63 Z2811 63),Z476,Z476⟩,⟨(R u21 (R u1 Z842 1) 21),Z3614,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1518,(R Z3958 u124 124),Z1518,Z1518⟩,⟨(R u44 Z2231 44),(R Z4137 u112 112),(R u44 Z2231 44),(R u44 Z2231 44)⟩⟩,⟨⟨Z542,(R (R (R u57 Z2929 57) u58 58) u59 59),Z542,Z542⟩,⟨(R Z1011 u28 28),Z3775,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),Z4004,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2382⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2619 u59 59),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z656,Z3327,Z656,Z656⟩,⟨(R u57 Z1239 57),Z3866,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u101 Z1890 101),(R Z4071 u114 114),(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z160,Z2663,Z160,Z160⟩,⟨Z789,Z3524,Z789,Z789⟩,⟨(R u21 Z1449 21),(R Z3915 u124 124),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1995 101),(R Z4108 u100 100),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u106 Z492 106),Z2829,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z898,Z3620,Z898,Z898⟩,⟨Z1540,(R Z3969 u100 100),Z1540,Z1540⟩,⟨(R u44 Z2243 44),(R Z4144 u114 114),(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨Z547,(R u57 Z3124 57),Z547,Z547⟩,⟨(R u85 Z1064 85),Z3784,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4022 u100 100),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u63 Z2402 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u44 Z2448 44),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z557,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z557,Z557⟩,⟨(R u21 Z1085 21),Z3829,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1712,(R (R Z4041 u90 90) u112 112),Z1712,Z1712⟩⟩,⟨⟨Z88,(R (R Z2646 u113 113) u123 123),Z88,Z88⟩,⟨Z722,Z3412,Z722,Z722⟩,⟨(R (R Z1312 u28 28) u58 58),Z3876,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u101 Z1898 101),Z4084,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R Z190 u100 100),(R u37 (R u21 Z2719 21) 37),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z806,Z3566,Z806,Z806⟩,⟨Z1507,(R Z3931 u112 112),Z1507,Z1507⟩,⟨Z2170,(R Z4124 u112 112),Z2170,Z2170⟩⟩,⟨⟨Z512,(R Z2880 u64 64),Z512,Z512⟩,⟨Z945,Z3665,Z945,Z945⟩,⟨(R u63 Z1563 63),(R Z3984 u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2332,(R Z4157 u124 124),Z2332,Z2332⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2562 u58 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z613 u108 108),(R (R (R (R Z3313 u112 112) u124 124) u126 126) u127 127),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u21 Z1144 21),Z3854,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1765,(R Z4053 u100 100),Z1765,Z1765⟩⟩,⟨⟨(R u65 Z116 65),Z2652,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z766,Z3508,Z766,Z766⟩,⟨(R (R Z1363 u28 28) u59 59),Z3881,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u37 Z1911 37),Z4096,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z459,Z2776,Z459,Z459⟩,⟨Z815,Z3575,Z815,Z815⟩,⟨Z1513,(R Z3949 u100 100),Z1513,Z1513⟩,⟨(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z4134 u112 112),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R (R Z2220 u105 105) u108 108) u123 123)⟩⟩,⟨⟨Z534,(R u57 Z2923 57),Z534,Z534⟩,⟨Z980,Z3758,Z980,Z980⟩,⟨Z1585,Z3998,Z1585,Z1585⟩,Z2349⟩⟩,⟨⟨⟨Z35,Z2601,Z35,Z35⟩,⟨(R (R Z617 u92 92) u108 108),Z3322,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1199,Z3861,Z1199,Z1199⟩,⟨(R u44 Z1829 44),(R Z4067 u100 100),(R u44 Z1829 44),(R u44 Z1829 44)⟩⟩,⟨⟨(R u65 Z129 65),Z2658,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z780,Z3517,Z780,Z780⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3896,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨(R u37 Z1970 37),(R (R Z4105 u100 100) u112 112),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R Z481 u42 42),(R u63 Z2814 63),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3615,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1519,(R Z3959 u126 126),Z1519,Z1519⟩,⟨(R u44 Z2240 44),(R (R Z4138 u112 112) u124 124),(R u44 Z2240 44),(R u44 Z2240 44)⟩⟩,⟨⟨Z543,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z543,Z543⟩,⟨(R Z1013 u28 28),Z3776,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R (R Z1629 u28 28) u64 64),Z4010,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u63 Z2388 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2630,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z684,Z3328,Z684,Z684⟩,⟨(R u57 Z1242 57),Z3868,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u101 Z1891 101),Z4072,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z172,Z2664,Z172,Z172⟩,⟨Z793,Z3525,Z793,Z793⟩,⟨Z1470,(R Z3916 u126 126),Z1470,Z1470⟩,⟨(R u101 Z1997 101),(R Z4109 u100 100),(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨Z496,(R Z2856 u127 127),Z496,Z496⟩,⟨Z906,Z3635,Z906,Z906⟩,⟨Z1553,Z3971,Z1553,Z1553⟩,⟨(R u37 Z2278 37),(R (R Z4145 u114 114) u124 124),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z548,Z3178,Z548,Z548⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3789,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z4025 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2421⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2459 u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z558,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z558,Z558⟩,⟨(R u21 Z1130 21),Z3830,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R Z1734 u42 42),(R (R Z4047 u90 90) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩⟩,⟨⟨(R u1 Z92 1),Z2647,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z723,Z3427,Z723,Z723⟩,⟨(R Z1313 u58 58),Z3878,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u101 Z1901 101),(R Z4085 u112 112),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z334,(R u37 (R u21 Z2720 21) 37),Z334,Z334⟩,⟨Z808,Z3568,Z808,Z808⟩,⟨Z1510,(R Z3932 u114 114),Z1510,Z1510⟩,⟨(R (R (R Z2217 u105 105) u108 108) u123 123),Z4128,(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R (R Z2217 u105 105) u108 108) u123 123)⟩⟩,⟨⟨Z518,(R Z2881 u64 64),Z518,Z518⟩,⟨Z956,Z3668,Z956,Z956⟩,⟨(R u63 Z1566 63),Z3986,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2339,(R Z4158 u126 126),Z2339,Z2339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2563 u58 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z614 u92 92) u108 108),Z3317,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u85 Z1168 85),Z3858,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1811,(R Z4056 u112 112),Z1811,Z1811⟩⟩,⟨⟨(R u65 Z118 65),Z2654,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z771,Z3509,Z771,Z771⟩,⟨(R (R Z1364 u28 28) u59 59),Z3882,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u37 Z1913 37),(R Z4097 u124 124),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z465,Z2795,Z465,Z465⟩,⟨Z820,Z3579,Z820,Z820⟩,⟨Z1516,(R Z3952 u112 112),Z1516,Z1516⟩,⟨(R u44 Z2228 44),(R Z4135 u112 112),(R u44 Z2228 44),(R u44 Z2228 44)⟩⟩,⟨⟨Z539,(R u57 Z2925 57),Z539,Z539⟩,⟨Z989,Z3762,Z989,Z989⟩,⟨Z1587,(R Z3999 u112 112),Z1587,Z1587⟩,(R u106 Z2362 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2616 u59 59),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z621,Z3323,Z621,Z621⟩,⟨Z1200,Z3862,Z1200,Z1200⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4069,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u65 Z130 65),Z2661,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z785,Z3519,Z785,Z785⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3897,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨(R u37 Z1972 37),(R (R Z4106 u100 100) u114 114),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨Z486,(R u63 Z2815 63),Z486,Z486⟩,⟨Z894,Z3616,Z894,Z894⟩,⟨Z1520,Z3962,Z1520,Z1520⟩,⟨(R u44 Z2241 44),(R (R Z4139 u112 112) u126 126),(R u44 Z2241 44),(R u44 Z2241 44)⟩⟩,⟨⟨Z545,(R u63 (R u57 Z3106 57) 63),Z545,Z545⟩,⟨(R Z1014 u28 28),Z3778,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z4011 u124 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u63 Z2390 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z705,Z3331,Z705,Z705⟩,⟨(R u57 Z1245 57),Z3873,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u101 Z1892 101),(R Z4076 u124 124),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z175,Z2667,Z175,Z175⟩,⟨Z797,Z3545,Z797,Z797⟩,⟨Z1500,Z3921,Z1500,Z1500⟩,⟨Z2029,(R Z4110 u100 100),Z2029,Z2029⟩⟩,⟨⟨(R u106 Z498 106),Z2859,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z936,Z3639,Z936,Z936⟩,⟨Z1559,(R Z3972 u112 112),Z1559,Z1559⟩,⟨(R u101 Z2304 101),(R Z4151 u124 124),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨Z550,(R (R Z3179 u58 58) u64 64),Z550,Z550⟩,⟨(R u21 Z1078 21),Z3810,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z4031 u124 124),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2490 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z565,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z565,Z565⟩,⟨(R u21 Z1131 21),Z3833,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u106 Z1756 106),Z4050,(R u106 Z1756 106),(R u106 Z1756 106)⟩⟩,⟨⟨(R u1 Z102 1),Z2649,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z724,Z3488,Z724,Z724⟩,⟨(R (R Z1314 u28 28) u58 58),Z3879,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4086 u112 112),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 (R u85 Z2742 85) 101),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z809,Z3570,Z809,Z809⟩,⟨Z1511,(R Z3937 u124 124),Z1511,Z1511⟩,⟨(R (R Z2218 u105 105) u108 108),(R Z4130 u124 124),(R (R Z2218 u105 105) u108 108),(R (R Z2218 u105 105) u108 108)⟩⟩,⟨⟨Z524,Z2907,Z524,Z524⟩,⟨Z959,Z3670,Z959,Z959⟩,⟨(R u63 Z1571 63),(R Z3993 u100 100),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2343,(R (R Z4165 u124 124) u126 126),Z2343,Z2343⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2565 u58 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z615 u92 92) u108 108),Z3318,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1182,Z3859,Z1182,Z1182⟩,⟨(R Z1814 u100 100),Z4058,(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨(R u65 Z127 65),Z2655,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z775,Z3512,Z775,Z775⟩,⟨(R (R Z1365 u28 28) u59 59),Z3883,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u101 Z1938 101),(R Z4098 u124 124),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨Z471,Z2806,Z471,Z471⟩,⟨(R u21 (R u1 Z836 1) 21),Z3591,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1517,(R Z3953 u114 114),Z1517,Z1517⟩,⟨(R u44 Z2229 44),(R Z4136 u112 112),(R u44 Z2229 44),(R u44 Z2229 44)⟩⟩,⟨⟨Z541,(R u57 Z2927 57),Z541,Z541⟩,⟨Z990,Z3763,Z990,Z990⟩,⟨Z1596,(R Z4000 u112 112),Z1596,Z1596⟩,(R u106 Z2373 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2618 u59 59),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z645,Z3325,Z645,Z645⟩,⟨Z1206,Z3864,Z1206,Z1206⟩,⟨(R u101 Z1889 101),(R Z4070 u112 112),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z141,Z2662,Z141,Z141⟩,⟨Z787,Z3521,Z787,Z787⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z3909 u112 112),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u101 Z1985 101),(R Z4107 u100 100),(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u106 Z489 106),(R u63 Z2823 63),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z897,Z3619,Z897,Z897⟩,⟨Z1529,Z3968,Z1529,Z1529⟩,⟨(R u44 Z2242 44),(R Z4141 u114 114),(R u44 Z2242 44),(R u44 Z2242 44)⟩⟩,⟨⟨Z546,(R u63 (R u57 Z3118 57) 63),Z546,Z546⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3783,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z4012 u124 124),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u63 Z2392 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z2641 u113 113) u123 123),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z719,Z3339,Z719,Z719⟩,⟨(R (R Z1310 u28 28) u58 58),Z3874,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u101 Z1894 101),(R Z4079 u100 100),(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨Z178,(R u37 (R u21 Z2710 21) 37),Z178,Z178⟩,⟨Z804,Z3563,Z804,Z804⟩,⟨Z1501,Z3927,Z1501,Z1501⟩,⟨(R u57 Z2083 57),(R (R Z4111 u100 100) u124 124),(R u57 Z2083 57),(R u57 Z2083 57)⟩⟩,⟨⟨(R u106 Z500 106),Z2863,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z941,Z3641,Z941,Z941⟩,⟨(R u63 Z1560 63),(R Z3978 u124 124),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u101 Z2317 101),(R Z4152 u126 126),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z551,(R (R Z3180 u58 58) u64 64),Z551,Z551⟩,⟨(R u21 Z1080 21),Z3820,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4037 u90 90),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2432 u112 112) u127 127)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2506352 ok2506352)
