import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12148056213) (lf 6510321697) (lf 3260715)) (node (lf 1220629) (lf 7084401006900703232156) (lf 7584161833) (lf 3375473)) (node (lf 88521357631633) (lf 7315529805) (lf 9445818463007429755056) (lf 138550679928886)) (node (lf 7315267629) (lf 1108007568553951382) (lf 68727732019293) (lf 7315267629))) (node (node (lf 7231862348606289805445) (lf 12282405033) (lf 107598678076773038304280644) (lf 3522875)) (node (lf 47832447049751) (lf 106115691372719) (lf 62129722662957) (lf 3187075)) (node (lf 55528894275589) (lf 7449731087) (lf 2056439) (lf 138553498501216)) (node (lf 7449600047) (lf 9224371956933029675162) (lf 210014909087838) (lf 7449600047))) (node (node (lf 2751537157) (lf 12819325083) (lf 13208364209916567371814) (lf 3227987)) (node (lf 120407194837147) (lf 1613893) (lf 130307497500845) (lf 126453501706256)) (node (lf 56628540137479) (lf 6510223377) (lf 7852564533) (lf 56628540137479)) (node (lf 62125695639569) (lf 15101305037) (lf 3162371) (lf 62125695639569))) (node (node (lf 927837191354310790) (lf 68723839311901) (lf 7047274597) (lf 3375461)) (node (lf 1302559) (lf 4765294601) (lf 132507192058031) (lf 100066161770526)) (node (lf 10920940888539839889416) (lf 14698602707) (lf 16577650871) (lf 10920940888539839889416)) (node (lf 3691405331) (lf 6376087639) (lf 3227927) (lf 3691405331)))) (node (node (node (lf 9798992004) (lf 1396149973036711974) (lf 1153045214564941984) (lf 3375413)) (node (lf 99516339626131) (lf 4362592315) (lf 128108608659625) (lf 3482023)) (node (lf 106113677893777) (lf 14027432133) (lf 1007715) (lf 126456722931776)) (node (lf 12685025453) (lf 794711) (lf 14020088513050675347516) (lf 12685025453))) (node (node (lf 2617368583) (lf 16711606441) (lf 107598678076773038304034852) (lf 3440961)) (node (lf 118208171532435) (lf 864796144299327662) (lf 68726792429613) (lf 3416479)) (node (lf 99517413499013) (lf 14966972615) (lf 2056419) (lf 136355548954736)) (node (lf 16040452263) (lf 68725987057741) (lf 1720442135247568958) (lf 16040452263))) (node (node (lf 92368171745412) (lf 1548349) (lf 128108608413863) (lf 3178845)) (node (lf 18143888236565) (lf 15369543813) (lf 1135037413527748780) (lf 1474612)) (node (lf 96218610196615) (lf 132505178595473) (lf 16712114357) (lf 96218610196615)) (node (lf 132503030849705) (lf 123709890863261) (lf 3252619) (lf 132503030849705))) (node (node (lf 7674638256168252850312) (lf 68723570745373) (lf 62129454243881) (lf 3539301)) (node (lf 122606352326799) (lf 663561) (lf 1974385) (lf 105564391079976)) (node (lf 11879653543) (lf 134155184259220) (lf 1153058410315284712) (lf 11879653543)) (node (lf 12550856883) (lf 6375989279) (lf 3227941) (lf 12550856883)))) (node (node (node (lf 4630683653) (lf 11437260579116744491030) (lf 1859683) (lf 3522869)) (node (lf 10537312389) (lf 4362592303) (lf 136905372803301) (lf 3539315)) (node (lf 864779649745649808) (lf 15906480325) (lf 811059) (lf 123159664394326)) (node (lf 15906349229) (lf 6376087635) (lf 139105067180253) (lf 15906349229))) (node (node (lf 13355786375) (lf 16711688361) (lf 9003074085041039229092) (lf 3547567)) (node (lf 118209782210711) (lf 35738221944865) (lf 13429788191944442740780) (lf 3359103)) (node (lf 1026915284316102788) (lf 14966972559) (lf 1859763) (lf 1026915284316102788)) (node (lf 35737416622121) (lf 12839366271999406604316) (lf 141304224686305) (lf 35737416622121))) (node (node (lf 112711552868493) (lf 33539064504349) (lf 9076870068535266394278) (lf 3277151)) (node (lf 51131384569877) (lf 6912925767) (lf 62129856897071) (lf 1835104)) (node (lf 127005875364007) (lf 132506252353681) (lf 2007269) (lf 127005875364007)) (node (lf 132503030833297) (lf 16980353181) (lf 3416479) (lf 132503030833297))) (node (node (lf 5570207763) (lf 139100906021021) (lf 66528037642341) (lf 3457383)) (node (lf 8191210140627843072142) (lf 745551) (lf 13577312605488510992432) (lf 131952670539816)) (node (lf 163831125229612) (lf 1761367) (lf 8389615675) (lf 163831125229612)) (node (lf 33538661720085) (lf 123710025162959) (lf 3375401) (lf 33538661720085)))) (node (node (node (lf 13221601413) (lf 16577454263) (lf 15436906723) (lf 3473719)) (node (lf 1237015) (lf 4228309039) (lf 1080992019110461608) (lf 3424633)) (node (lf 29139809902597) (lf 6376005711) (lf 2056437) (lf 138552827412566)) (node (lf 4228259887) (lf 16846151899) (lf 9445872513900345000124) (lf 4228259887))) (node (node (lf 13355901063) (lf 4228358203) (lf 9003074085041038983332) (lf 3244363)) (node (lf 50029859676187) (lf 1441187618913386528) (lf 139104396091597) (lf 3473791)) (node (lf 30239321546759) (lf 6510223437) (lf 8121131109) (lf 30239321546759)) (node (lf 62125695672361) (lf 139103322218715) (lf 141303956250817) (lf 62125695672361))) (node (node (lf 9961593105863934074886) (lf 35738221977629) (lf 9076870067985174806694) (lf 3490145)) (node (lf 121506840682637) (lf 127008023044231) (lf 7449927727) (lf 2031736)) (node (lf 1384489) (lf 1522266157846519826) (lf 16712130775) (lf 1384489)) (node (lf 3691421747) (lf 6510338139) (lf 3244303) (lf 3691421747))) (node (node (lf 12013707411) (lf 103915996946589) (lf 66527500738601) (lf 3342701)) (node (lf 35736342749201) (lf 1794255) (lf 132507057856689) (lf 105565330604086)) (node (lf 12483674284) (lf 52232641470487) (lf 16980598971) (lf 12483674284)) (node (lf 11363716796102272647188) (lf 122609976598687) (lf 3522857) (lf 11363716796102272647188))))) (node (node (node (node (lf 1106053) (lf 9002857884217955877012) (lf 12986944728738600452128) (lf 3309867)) (node (lf 29139004465171) (lf 9298023808194401697964) (lf 8121032745) (lf 3408241)) (node (lf 123705863954589) (lf 6241755205) (lf 1007733) (lf 117660629778496)) (node (lf 4094009381) (lf 1108003719927611542) (lf 68727329366109) (lf 4094009381))) (node (node (lf 1543577607) (lf 16711606453) (lf 107598678076773038304280612) (lf 3178813)) (node (lf 47832446984199) (lf 106115691372703) (lf 68727060930637) (lf 3219847)) (node (lf 10773348923201055662084) (lf 14027448519) (lf 2023651) (lf 136354743648356)) (node (lf 7449468943) (lf 1810525) (lf 210014909087806) (lf 7449468943))) (node (node (lf 2751602697) (lf 16845889723) (lf 13208337187768711561254) (lf 3277139)) (node (lf 837756402579759250) (lf 6778626117) (lf 139104127393965) (lf 1277980)) (node (lf 10847144907794660253702) (lf 7583965201) (lf 16980582645) (lf 10847144907794660253702)) (node (lf 62126769446929) (lf 16980386013) (lf 3187075) (lf 62126769446929))) (node (node (lf 97316511015049) (lf 33538661785629) (lf 57731273498665) (lf 3391845)) (node (lf 86441664369572614550798358) (lf 663623) (lf 132507191861423) (lf 105563719991326)) (node (lf 10920940892388331929608) (lf 14430134419) (lf 2039929) (lf 10920940892388331929608)) (node (lf 12282405043) (lf 6376087583) (lf 3162395) (lf 12282405043)))) (node (node (node (lf 1089541) (lf 1396149973036711958) (lf 9445746397716005126304) (lf 3391797)) (node (lf 10537312403) (lf 35738356211759) (lf 136905372803303) (lf 3539313)) (node (lf 123705863938193) (lf 14832771277) (lf 1007699) (lf 131954281152576)) (node (lf 12684992677) (lf 991319) (lf 14020088513050675216444) (lf 12684992677))) (node (node (lf 2617434119) (lf 12953493673) (lf 130307766132933) (lf 3473729)) (node (lf 118209782145171) (lf 864796144299262110) (lf 68726792233005) (lf 3441021)) (node (lf 125906229502117) (lf 16040714439) (lf 2056403) (lf 125906229502117)) (node (lf 16040583343) (lf 53332555702301) (lf 141304224751857) (lf 16040583343))) (node (node (lf 86321394720901) (lf 35738222026805) (lf 127008828350631) (lf 3293533)) (node (lf 51129237069845) (lf 125358017388676) (lf 1957999) (lf 1490998)) (node (lf 127005338443943) (lf 132506252353741) (lf 16980549861) (lf 127005338443943)) (node (lf 132504104607919) (lf 139103322218653) (lf 3293443) (lf 132504104607919))) (node (node (lf 7674638256168252833928) (lf 95507501207548606221221916) (lf 8121032807) (lf 3359079)) (node (lf 8191075032088930599054) (lf 12101532530699875680264) (lf 62129856946225) (lf 117659019165736)) (node (lf 11342766217) (lf 134154513055892) (lf 2056315) (lf 11342766217)) (node (lf 12282388627) (lf 105784551419033653416149022) (lf 3309861) (lf 12282388627)))) (node (node (node (lf 10000343173) (lf 12282388647) (lf 6913040483) (lf 3359031)) (node (lf 12147990677) (lf 4362592287) (lf 132506789388457) (lf 3252619)) (node (lf 1351717) (lf 13758931085) (lf 679987) (lf 125358687682646)) (node (lf 8707709976289488437388) (lf 14967087323) (lf 139105067049149) (lf 8707709976289488437388))) (node (node (lf 11208351879) (lf 105565331554472) (lf 8707908163813707907236) (lf 3408201)) (node (lf 118209782145159) (lf 1441187619047702576) (lf 139104396091621) (lf 3383707)) (node (lf 1368103) (lf 16040714383) (lf 1728691) (lf 1368103)) (node (lf 62125695688745) (lf 12839492374438441861148) (lf 141304224686273) (lf 62125695688745))) (node (node (lf 95118293049477) (lf 68723570860085) (lf 8781695141208057757862) (lf 3318163)) (node (lf 88521223397525) (lf 6912794631) (lf 7584211023) (lf 1867876)) (node (lf 127005338427527) (lf 1080987069898670284) (lf 16443547829) (lf 127005338427527)) (node (lf 132504104607913) (lf 139103053652125) (lf 3449251) (lf 132504104607913))) (node (node (lf 5570224147) (lf 139101174472885) (lf 7584161893) (lf 3539303)) (node (lf 1318945) (lf 181425459019852) (lf 13577312605488242360368) (lf 136350717116456)) (node (lf 1433773) (lf 6376054855) (lf 1007707) (lf 1433773)) (node (lf 11363464594523139899412) (lf 123710025162911) (lf 3408169) (lf 11363464594523139899412)))) (node (node (node (lf 11074183301) (lf 12282290327) (lf 1876069) (lf 3506487)) (node (lf 30238650327059) (lf 4228309023) (lf 1941613) (lf 3449251)) (node (lf 55528894308389) (lf 7449747535) (lf 2007267) (lf 125359358771296)) (node (lf 7449485359) (lf 14967070875) (lf 9445872513899808129212) (lf 7449485359))) (node (node (lf 13356032135) (lf 94905178124558541550665754) (lf 1892455) (lf 3260747)) (node (lf 10404369013426366930962) (lf 12953559217) (lf 139104396091565) (lf 3506559)) (node (lf 56628540153895) (lf 7583965261) (lf 8121131061) (lf 56628540153895)) (node (lf 62126769446957) (lf 123709890977949) (lf 141303956119745) (lf 62126769446957))) (node (node (lf 87420906365063) (lf 68723839311925) (lf 1908841) (lf 3514795)) (node (lf 8117288054694580748428) (lf 117661570228358) (lf 7449731119) (lf 2064508)) (node (lf 26940786663461) (lf 1761491) (lf 16712130743) (lf 26940786663461)) (node (lf 3959857203) (lf 6510338135) (lf 3178773) (lf 3959857203))) (node (node (lf 12013723795) (lf 139100905971885) (lf 7047258153) (lf 3211631)) (node (lf 53330676293663) (lf 14631420108) (lf 9445818464107210014896) (lf 117659958689846)) (node (lf 1417261) (lf 12617996332616565440534) (lf 16846119099) (lf 1417261)) (node (lf 11363716799950764670996) (lf 1008928926708908190) (lf 3162411) (lf 11363716799950764670996))))) (node (node (node (node (lf 1204357) (lf 1499191) (lf 1153045214564942032) (lf 3326251)) (node (lf 29139004465157) (lf 1564735) (lf 132506789404901) (lf 3441009)) (node (lf 123705863954577) (lf 7315497029) (lf 958563) (lf 123158187999296)) (node (lf 7315234853) (lf 1108007568553853078) (lf 68726792364093) (lf 7315234853))) (node (node (lf 2617319431) (lf 12953510057) (lf 107598678058756990325784612) (lf 3375425)) (node (lf 10256777031044682629126) (lf 105015911309471) (lf 68727060930605) (lf 3375485)) (node (lf 125905692598437) (lf 14966989007) (lf 2023635) (lf 131956831289446)) (node (lf 11879702695) (lf 68725987057755) (lf 210014908956734) (lf 11879702695))) (node (node (lf 92918464454791) (lf 12550824091) (lf 13208364209916567142438) (lf 3473751)) (node (lf 981886983952629915) (lf 15369609413) (lf 1080994217999302828) (lf 1294366)) (node (lf 10847144912193109417990) (lf 132506252353743) (lf 16712114405) (lf 10847144912193109417990)) (node (lf 91882494649641645491191824) (lf 15101304989) (lf 3195139) (lf 91882494649641645491191824))) (node (node (lf 7674566190327676371080) (lf 68723570810925) (lf 66528037642343) (lf 3424613)) (node (lf 86441664369572614550798350) (lf 663621) (lf 131407143362735) (lf 123155906297886)) (node (lf 10920940892388331913224) (lf 134155184259268) (lf 206716307144808) (lf 10920940892388331913224)) (node (lf 12550840499) (lf 6376054863) (lf 3244315) (lf 12550840499)))) (node (node (node (lf 1409359877) (lf 1396146124410372118) (lf 1153045214564843680) (lf 3424565)) (node (lf 12147925139) (lf 35738356211743) (lf 132506789404841) (lf 3359091)) (node (lf 123708011454621) (lf 15906513101) (lf 1007667) (lf 136352327729216)) (node (lf 11611185293) (lf 991329) (lf 141304224768237) (lf 11611185293))) (node (node (lf 4764917767) (lf 16711688373) (lf 130307497435301) (lf 3506497)) (node (lf 100615985488007) (lf 1581121) (lf 13429734148748914294828) (lf 3473789)) (node (lf 125906229436549) (lf 13893165199) (lf 2056371) (lf 125906229436549)) (node (lf 16040452239) (lf 68725987057693) (lf 141304224751841) (lf 16040452239))) (node (node (lf 95118293082253) (lf 35738222026781) (lf 131407143297191) (lf 3342685)) (node (lf 51129505521685) (lf 1630279) (lf 7584211047) (lf 1572928)) (node (lf 127005875314855) (lf 123709085556881) (lf 2072821) (lf 127005875314855)) (node (lf 132503030833321) (lf 16980353229) (lf 3326211) (lf 132503030833321))) (node (node (lf 1543675923) (lf 139101174472891) (lf 66527500754985) (lf 3408231)) (node (lf 8191210140627843104918) (lf 647245) (lf 62129856913457) (lf 125355600674856)) (node (lf 8560081976655523119240) (lf 1098999269451923604) (lf 1024123) (lf 8560081976655523119240)) (node (lf 837769598330101906) (lf 123710025195735) (lf 3211559) (lf 837769598330101906)))) (node (node (node (lf 13221568645) (lf 12282388631) (lf 194620404039779) (lf 3408183)) (node (lf 12147925125) (lf 4228341815) (lf 136904835899561) (lf 3375481)) (node (lf 29140078370853) (lf 15906611405) (lf 13651140117477859147826) (lf 131955757547606)) (node (lf 1433647) (lf 16846135515) (lf 141304224653533) (lf 1433647))) (node (node (lf 13355835527) (lf 136352328237236) (lf 9003056068993060733092) (lf 3162443)) (node (lf 819742003734659206) (lf 1441187619047702560) (lf 132507057823949) (lf 3408255)) (node (lf 30239724216359) (lf 1712209) (lf 9224480056518695862450) (lf 30239724216359)) (node (lf 62126769446959) (lf 12839492374438441746460) (lf 141304224555201) (lf 62126769446959))) (node (node (lf 918828891648401540) (lf 68723570860061) (lf 9076843046387410583718) (lf 3375457)) (node (lf 88521223348365) (lf 127008023109831) (lf 7584210991) (lf 1884262)) (node (lf 127005875298439) (lf 1080978823360118928) (lf 2007221) (lf 127005875298439)) (node (lf 132503030800529) (lf 9298167940976811278492) (lf 3547567) (lf 132503030800529))) (node (node (lf 10134659219) (lf 139101174472877) (lf 62129454227497) (lf 3178861)) (node (lf 35736342749213) (lf 1695949) (lf 13577312604388730732592) (lf 105565196386356)) (node (lf 1532077) (lf 6376054807) (lf 1007675) (lf 1532077)) (node (lf 11363716799950764785700) (lf 123710025097375) (lf 3424553) (lf 11363716799950764785700)))) (node (node (node (lf 13221666949) (lf 9076653868811560468630) (lf 59930162520101) (lf 3522871)) (node (lf 47832446984211) (lf 4228243487) (lf 68727060930661) (lf 3473785)) (node (lf 55528088969221) (lf 6375989319) (lf 2007251) (lf 126458870415456)) (node (lf 4228243495) (lf 14698569883) (lf 9335178535360133824700) (lf 4228243495))) (node (node (lf 1122313) (lf 12819341499) (lf 61029808136231) (lf 3293515)) (node (lf 87421711769747) (lf 12953559201) (lf 139104127590605) (lf 3539327)) (node (lf 56627600613383) (lf 62128917192781) (lf 8389566565) (lf 56627600613383)) (node (lf 35737416572945) (lf 16980353243) (lf 141303419248833) (lf 35737416572945))) (node (node (lf 96217938927759) (lf 35738221912093) (lf 62129454243941) (lf 3539297)) (node (lf 8117414157133615939732) (lf 126457663250566) (lf 13503521126143398363182) (lf 98966515908636)) (node (lf 57727649128485) (lf 1794259) (lf 16577781975) (lf 57727649128485)) (node (lf 3557187603) (lf 6510338127) (lf 3293461) (lf 3557187603))) (node (node (lf 12013756563) (lf 139100905971869) (lf 8121098345) (lf 3285391)) (node (lf 53330676293661) (lf 1679437) (lf 8892402629997261095088) (lf 123157516910646)) (node (lf 3288703013) (lf 1108007568553951430) (lf 138555311210682) (lf 3288703013)) (node (lf 12148170901) (lf 1843297) (lf 3195179) (lf 12148170901))))) (node (node (node (node (lf 1204359) (lf 11437260579116744491030) (lf 1013431976714698912) (lf 3178801)) (node (lf 1243008891726479364) (lf 35738356244535) (lf 136904835916005) (lf 3457393)) (node (lf 123708011454623) (lf 7315628109) (lf 958515) (lf 125357211287616)) (node (lf 7315365933) (lf 9076798001593970114710) (lf 14020088513050675347548) (lf 7315365933))) (node (node (lf 1543626759) (lf 16711688375) (lf 107598678076771388835266596) (lf 3408193)) (node (lf 100615985488019) (lf 105015642808479) (lf 68726792429645) (lf 3391869)) (node (lf 125906229469349) (lf 14027448463) (lf 2023603) (lf 136354877866086)) (node (lf 11745419407) (lf 68725718605853) (lf 210014103650366) (lf 11745419407))) (node (node (lf 92918464454789) (lf 16845856923) (lf 131407277777095) (lf 3539287)) (node (lf 1286173) (lf 125907840311429) (lf 1135039063399170220) (lf 1376296)) (node (lf 100617059377319) (lf 123709085573265) (lf 2040053) (lf 100617059377319)) (node (lf 97318524493969) (lf 139103322218701) (lf 3227907) (lf 97318524493969))) (node (node (lf 7674638247921714299016) (lf 68723570810909) (lf 7584161895) (lf 3457381)) (node (lf 86441664369572614550765582) (lf 860241) (lf 131957436039342) (lf 138549069316126)) (node (lf 11342766245) (lf 120960373522580) (lf 17249018101) (lf 11342766245)) (node (lf 12148170899) (lf 6376054815) (lf 3359007) (lf 12148170899)))) (node (node (node (lf 2483200005) (lf 1396149973036613654) (lf 1153045214430625952) (lf 3473717)) (node (lf 99516339626117) (lf 4362592311) (lf 136904835915945) (lf 3424627)) (node (lf 123708011454609) (lf 14832738501) (lf 811091) (lf 138551351017536)) (node (lf 15906218149) (lf 6376104027) (lf 141304224768221) (lf 15906218149))) (node (node (lf 10134560903) (lf 16711590057) (lf 9003074085041039229124) (lf 3522881)) (node (lf 118208171532423) (lf 35738356162593) (lf 13429788193594314162220) (lf 3539325)) (node (lf 810742502202318980) (lf 16040845519) (lf 1859795) (lf 810742502202318980)) (node (lf 1450033) (lf 68725718491165) (lf 141304224751809) (lf 1450033))) (node (node (lf 112710479126669) (lf 68723839311931) (lf 9076870068535266394310) (lf 3211615)) (node (lf 51131384602653) (lf 6912860231) (lf 62129856897103) (lf 1753174)) (node (lf 100617059360903) (lf 132505178579089) (lf 16980549813) (lf 100617059360903)) (node (lf 132504104607917) (lf 14832738461) (lf 3350935) (lf 132504104607917))) (node (node (lf 1812111379) (lf 103916399665309) (lf 7047274537) (lf 3424615)) (node (lf 8191210140627843104910) (lf 745549) (lf 13577312605488510992464) (lf 126455112319016)) (node (lf 385069) (lf 134155184144532) (lf 8389615707) (lf 385069)) (node (lf 1482805) (lf 123710025195679) (lf 3309863) (lf 1482805)))) (node (node (node (lf 11074117765) (lf 12819292311) (lf 15504023779) (lf 3424567)) (node (lf 810733704834072708) (lf 4228341791) (lf 136905372803241) (lf 3408249)) (node (lf 55528357437477) (lf 1695823) (lf 2023669) (lf 136353804124246)) (node (lf 3288719399) (lf 14832853147) (lf 9445872513900345131228) (lf 3288719399))) (node (node (lf 11208417415) (lf 136352328237224) (lf 9003074083391570215076) (lf 3195211)) (node (lf 32437673631771) (lf 1441187619047604256) (lf 132507057823917) (lf 3441023)) (node (lf 56628003282983) (lf 7583965263) (lf 8389599349) (lf 56628003282983)) (node (lf 35737416605737) (lf 15101305051) (lf 141303956250849) (lf 35737416605737))) (node (node (lf 918828892453707908) (lf 35738221977645) (lf 9076870068535266164902) (lf 3408225)) (node (lf 103914654638229) (lf 127007486173319) (lf 7449927759) (lf 1966192)) (node (lf 819750800968704134) (lf 1728595) (lf 16712130791) (lf 819750800968704134)) (node (lf 1466419) (lf 1826911) (lf 3383707) (lf 1466419))) (node (node (lf 10403094675) (lf 139101174472861) (lf 8121032805) (lf 3309933)) (node (lf 53328528793629) (lf 1794253) (lf 141303419363565) (lf 136351522422836)) (node (lf 1532079) (lf 5839052823) (lf 16980599003) (lf 1532079)) (node (lf 11363716799950764785684) (lf 122610245099679) (lf 3457321) (lf 11363716799950764785684)))) (node (node (node (lf 13221798021) (lf 12953510069) (lf 59930430971941) (lf 3440955)) (node (lf 30238650327047) (lf 106115691405495) (lf 62129722662989) (lf 3539321)) (node (lf 55528894341157) (lf 7449862223) (lf 2007219) (lf 131956428636256)) (node (lf 7449468967) (lf 16846119067) (lf 9445872510601273245884) (lf 7449468967))) (node (node (lf 2751537159) (lf 12685107355) (lf 13208364209916567371846) (lf 3342667)) (node (lf 102815008792731) (lf 9445602264933595480224) (lf 139104127590573) (lf 1179664)) (node (lf 56628540203047) (lf 7584096337) (lf 8389566517) (lf 56628540203047)) (node (lf 62126769446953) (lf 14832853149) (lf 1157563658807279808) (lf 62126769446953))) (node (node (lf 113810124972175) (lf 68723839311917) (lf 66527500755045) (lf 3228003)) (node (lf 8117414157133615890572) (lf 5436399685) (lf 132507192058063) (lf 138548935098396)) (node (lf 10920940892388331929636) (lf 1728659) (lf 16577781943) (lf 10920940892388331929636)) (node (lf 3959873587) (lf 6510338079) (lf 3211543) (lf 3959873587))) (node (node (lf 7748434236364146507923) (lf 139100905906333) (lf 66528037642281) (lf 3342703)) (node (lf 53330676293649) (lf 6241787981) (lf 9445818464107209818288) (lf 136351656640566)) (node (lf 4094042157) (lf 999917328870719638) (lf 2072701) (lf 4094042157)) (node (lf 12685058197) (lf 53332690051105) (lf 3244331) (lf 12685058197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cae07a828d0569 0xa6c396c56d0b49 0x142e28585a48e5f 0x1a0c331c6a90cc5) (w 0x15618980548e63 0x14662cf85190b35 0x166e22185110419 0x1cba2cfc6b30c25)) (q (w 0x1aa4353473387be 0x10cc28d84388e6b 0x149c29884508867 0x146e26685a28873) (w 0xda4259801d0595 0x15342bb859706ca 0x1dc061452786ba 0x1434105407781a6))) (q (q (w 0xbea069c5a50187 0x2239bc3f507de 0xda400e87398116 0x14741b3473b86ca) (w 0x14ac1b4436786de 0x1cf62a6859706df 0x28439fc1d90415 0xe042ae82dc8e83)) (q (w 0x1acc358474386fe 0xe123a3c6a50e8b 0x1a0a1bfc37f0a4a 0xe1627785870e6a) (w 0x10fa3a4c5210b2d 0x1acc34a474b8826 0x141421f474d8d62 0x1d4635486268e9f)))) (q (q (q (w 0x14523a9c6a30c6d 0x15a2346c5d70d1a 0x151c2b447558a86 0x1d6634d860c8eaf) (w 0x1ba438684950e0d 0x1b1c11286cc8dd3 0x196c32c475b8d96 0x196e3a8860a8cb3)) (q (w 0x1aee35d86590805 0x1b343aec2310db1 0x15b42d0475f8d8e 0x3600681f88ec3) (w 0x16923b1c56d0b45 0x1d9e2b68765851e 0xada3b4c6b30c49 0x1dae35885d70c4a))) (q (q (w 0x18923b6c6b30d49 0x177c052476f8b3e 0x1dc630982088bbf 0x7ce0fd850703e5) (w 0x100a0fdc6b30d01 0x12cc28c477387ae 0x180c329863c8eeb 0x16623bbc17105e6)) (q (w 0x18123bcc54f04e6 0xe0a302c1710b9e 0x1aa434b477b8a3a 0xd6c1b4477d8c16) (w 0x1e0628884248eff 0x9f613e854f0b31 0x169a2f0c6930bc1 0x15341b44783899a))))) (q (q (q (q (w 0xf3c17d478587a2 0x182a3c4c3bf0f0f 0x12e428c478b8d52 0x11c4369478d87a6) (w 0x1da4358478f8dae 0x1e463b585a68ed3 0x1b4a3c9c65b0571 0x14cc1c14427884e)) (q (w 0x1e5e24d85188f2b 0x18a43ccc69b0d31 0x1e7615b85650f37 0x16923cfc6b30cd5) (w 0x14342d247a18ae6 0x1e961e384048f47 0x1ac2301c60302e1 0xc3c17d41fb83f6))) (q (q (w 0xca43d4c3930f4f 0x165a3d5c40d081e 0xa3c10747ad8a3e 0xad23d7c5d70c26) (w 0x1d6435547b18ede 0x1cee3c4873a8eb3 0x162a3d9c69b0d55 0x1ed60f987598eb2)) (q (w 0x46c0df879303e5 0x1ede14782b48f27 0x16223dcc56d0b15 0x1ea41b447bb8ada) (w 0xe642be47a986d6 0x7f429a47bd82ee 0x81a0fec7bd0f52 0x1cae146872b0ede)))) (q (q (q (w 0x81c3b7c59f0d49 0x15b4147853d0b16 0x2541b582c90da6 0x1cac36280a90012) (w 0x1d0c13083ad0132 0xd6c39d81fd0d86 0x81415682330db6 0x175c358873283fb)) (q (w 0x10042c542078c4a 0x1acc31286a5056a 0x15b414782090c26 0x7f2395c53f04b6) (w 0x8220fec56702b2 0x15b4147858b0ede 0x162c3d786a48edf 0x1b6c3618261075a))) (q (q (w 0x14d43de83810132 0x141c286835b0e76 0x8140ab81fd03ae 0x159c0ac803b0266) (w 0x1ebe11186ca83fb 0x12d436947bd8d92 0x6bc19a811b09fa 0x183415c840303e6)) (q (w 0x17442e986270cae 0x16fc17d86a70d56 0xe642b5858b0102 0x3f41d683d70f52) (w 0x84c36187430a6a 0x1cec29f825b0436 0xff41ad86db0d96 0x7f43de8567055a)))))) (q (q (q (q (q (w 0xf5c3b241fd8076 0x82404c850d0e86 0x175c30986b1041e 0x195e14782b70c4a) (w 0xd943c982c50da5 0xe642c7808105f6 0x84c3a185350f52 0x1ef436582590436)) (q (w 0x1cec36180fd0cae 0x16ac36b81bf06b6 0xec099856703fa 0x159e147820883fb) (w 0x26404087a90e85 0x184c306820d03ee 0x1a9435585d70ba6 0x1b0c1d682670b16))) (q (q (w 0x1cec29f856d03b2 0x16bc36d86c90d96 0xd6c366822d044e 0xec09981fd0a8e) (w 0x113422586cf05aa 0x8220fec5570892 0x764225c28f0f62 0x1b2c36480fd04b2)) (q (w 0x1cec0a6822f0d86 0x1d7c1ad81330d8e 0xb5401d85630a8e 0x1a9a0fec1fd0d9e) (w 0x174e15a858f8ea2 0x11242ab81fd0ead 0x182c35485f283fb 0x17d434d86288c1b)))) (q (q (q (w 0x195e2bd85348c27 0x7f2354c75903e9 0x3ec36241fd8712 0xbcc3a9867a8e77) (w 0x57a3a8c4dd0e87 0x1a6c30b47598226 0x169410486178d6e 0x1efe02186be8f53)) (q (w 0x42ff86930b8d 0x10d40c784c68f83 0x1a6c2fa47c3885e 0x1744353858a8beb) (w 0x1f1e16487c28f8b 0x1dc23e4c1d903e9 0x144410445d78bae 0x1f2e0ec82088ee3))) (q (q (w 0x5e23e6c04f00c9 0xaa2138c27104fe 0x90607880eb0482 0x1fa13fc5cf0b99) (w 0x96c3de42a983ce 0x46c0af45cd840a 0x15b42c345cf88ea 0x1f4614787ca8f9f)) (q (w 0x15a23e9c5770a69 0x174c2c547d58a8a 0x1f6632d82b48faf 0x5a40ab47db83ee) (w 0x163c2c44169834a 0x96c29f82b9034b 0x1f7625285888b1f 0x23efc4eb0b11))))) (q (q (q (q (w 0x10ba2e3c5c90b8e 0x2fc07645c98a8a 0x1f8604c820e817f 0x161a32bc3610cad) (w 0x17542fc4305860a 0x1f8e2ea861c8bf3 0x18423f2c14b02f1 0x1f040b845d58baa)) (q (w 0x17fe2ff81708f83 0xbca3f3c5090841 0x9bc0bc46398c72 0x1a24343426f84f2) (w 0x173e0df85ce8d0f 0x1d9203ec07d03d9 0x12fc21841ed8a1a 0x170c2e080008fd3))) (q (q (w 0x170e34485f68b83 0x17de2e886a70f71 0xbea3f5c7b70c4e 0x64414047ed8182) (w 0x1fc60ec820c8fdf 0x1fce04083a306d1 0x1f5a3fac2c90869 0x15b4225828f0a0e)) (q (w 0x1ec63d887ca8fef 0x162a3fcc0bd01b9 0x1a9c0fb87fb8a1a 0x178a2e8c5d10c16) (w 0xb241b345e38d42 0xd7c0f585348c17 0x22c05e807e8d4f 0x1ffe35985f08ffb)))) (q (q (q (w 0x161a3ecc7d903e9 0xd6c1c04801893a 0x91c12285349007 0x12941328588848f) (w 0xbcc3a9864e900b 0xa0e11f82828c9f 0x13c23a9c1bd0571 0x1fb2403c5a103f6)) (q (w 0x1cdc07880ed065a 0x202616083668e6f 0x1982405c35b06d5 0xa4c2d2480d8d66) (w 0x1444211480f87ce 0x1994409c1f91023 0x1aac318869b0c22 0x13342d046118d5e))) (q (q (w 0x2dc05c8776902b 0x1ac640686b08173 0x16840fdc1fb09e5 0x205e34d86b6901b) (w 0x20660b981750555 0x155c243841708a9 0x16243d986649037 0x207e1f8837c903b)) (q (w 0x158405583630705 0x208e05580089043 0x1112412c5090b0d 0x1db43354827899a) (w 0x104c24e84410b12 0xcac273476d8a7a 0x135c26c87769053 0x20b620b84509057))))))) (q (q (q (q (q (q (w 0x19bc278869b0d09 0xa641f087768d0b 0xc6418084a5052a 0x13cc27885a30b42) (w 0x1acc34d86810d6e 0x4ec222866b0cde 0xdea417c4cd0ada 0x1a14220450f8a1e)) (q (w 0x1a1620984cd093a 0xdea418c3e70e5d 0x186432282110a26 0x16a4286821086f7) (w 0x1a6c34486b70c32 0x13c2289c66f0ce2 0x133421f45a98e62 0x20ce26684f08e63))) (q (q (w 0xdea41ac509087d 0xdee14d80a107ce 0x18c4288861d0421 0x20c428986bd0882) (w 0x84614d80a107ce 0x19ba289c69b0cc9 0x15b4406461d902e 0x19c634486708ccb)) (q (w 0x1032406c3450819 0xfc4206481787e6 0xeec2044831868a 0x1ffc33543bb87da) (w 0x1ffe24e85888cd7 0x199a41bc335081d 0x1ecc34c46678d12 0x1a6626686648d13)))) (q (q (q (w 0x84213fc27f0001 0xb442224211899a 0x17602e80f08f67 0x18ba41cc4130881) (w 0x104c221462f8c62 0x15ac2ce483b85a2 0x1afc0e086d6907b 0x19be34d866e8383)) (q (w 0xda241fc3430d7d 0xf5c20448418786 0x9d413681789087 0x211620b844e84db) (w 0x203a423c42b0b2d 0xa4c3b5480f8ada 0x634098476b901e 0x6402a4017802e))) (q (q (w 0x4c62ac875680ab 0x1fa203ec24500f9 0x15443fa418d8a96 0x1fa6230883a848b) (w 0x1cda308c5410c21 0x117434247378206 0x1f1e2a887c68d0b 0x20ba3b6c45d0ed9)) (q (w 0x172c00047f588d2 0x62e280008b97 0x5c22e2c5fb02e1 0x18040b845fb8bfa) (w 0x17f630f823a82e3 0xbca11dc6210475 0x18dc17946018c6a 0x188631d82f28c3f))))) (q (q (q (q (w 0xbca31ac63d05e5 0x19041ac42f38c7e 0xd6632183588c6f 0x145220ac65f0829) (w 0x1a4428a463b8d1e 0x179e35985e68a2b 0x8ea31dc69b0c75 0x1a842e2423b8c62)) (q (w 0x180635086008b8b 0x17ea000c6a30001 0x1a8c30f45fb8d46 0x17a634985e88c3f) (w 0x1052318c6930c6d 0x19f40b844158d26 0x188633e862082e3 0x192a2eec6530bb9))) (q (q (w 0x194c2e546378ca6 0x18d632986348b97 0x204a293c2f70a4d 0x46c214463d8236) (w 0x46c3c081f48c7f 0x190e149879c8c83 0x192e12c825b0dbd 0x194e0ee81db0f81)) (q (w 0x197e0f981f70232 0x15043c586630c81 0x144c40881f48c83 0x162435786ab0baa) (w 0x14fc08d8475093a 0x1a3e29e87fe8cfb 0x534348c55f08a9 0x13140c885988d27)))) (q (q (q (w 0xd9c188852b098b 0xf0c39e854d06d2 0x1a8614d87408d37 0x7642b2877d03ed) (w 0x15943cd82b48d47 0x1b7236fc2930d67 0x165a36ec25b04c2 0xd1420244c5898a)) (q (w 0x183c33384228e83 0x11d433e81f50a12 0x1df624e811b0a82 0xdb23c0c3d10b31) (w 0x14343be479b8582 0xcfc27a467d8cfa 0x11d415c862b0d0e 0x108a3bec1bf093a))) (q (q (w 0x14f43318735104a 0x4dc09e87c08f3b 0x133409d84408fff 0xf643d048118826) (w 0x204e29583828f43 0xae2412c13b1071 0x2a403f482f837e 0x22405e81e706c6)) (q (w 0x18d433b84b080ff 0x79e0f0820a817b 0x169202bc31300ad 0x12c61c0856b07ae) (w 0x169a41dc13b0885 0xda2424c29b07be 0x153c1e8884b8126 0x213e04a8368909b)))))) (q (q (q (q (q (w 0x822398c4130e61 0x4e410648518a1a 0x215614b85a490a7 0x19543f1874501a5) (w 0x127421040d38cba 0x19762b6868e8cab 0xafa135c62304d5 0x6416542bf850a)) (q (w 0x37c1b686238626 0x212a42bc5550126 0x162a42cc35b0aaa 0x12743e7485b8ae2) (w 0x2cc411485d8a7a 0x6640cd85a29047 0x80c0f1823690bf 0x180433a84ae90c3))) (q (q (w 0x7142e28606895f 0x181e2888442838b 0x110a431c24f10b5 0x65c41c402d805a) (w 0xac01648658336 0x219e2098420805b 0xa24434c5750b49 0x21b61ad836c90d7)) (q (w 0x21be254817f0b11 0x1a32438c2890569 0x162220ec581083a 0x7c00445818fce) (w 0x21d604c837e90e7 0xdfa43bc0b10439 0x169243cc2cd07ae 0x15d42d1487b87ba)))) (q (q (q (w 0x18d433b84ac90fb 0x19fe33f84dc90ff 0x1142438c24f10e1 0x58a440c4e102a2) (w 0xe02309c2b70c26 0x18bc15a48839046 0x21ae4358776910b 0x167c3a281ed0415)) (q (w 0x19ae335816283db 0x221e04c82cd06fd 0xda41b5830f0595 0xf5408080649113) (w 0x19617c805f0692 0xdaa1eac5d30f71 0x19ca2e9c3690f4e 0x9843eb47a78fc6))) (q (q (w 0x69415a47d7875a 0xf741ec8634834b 0xf741ec86389117 0x175e2eb85f087b3) (w 0x104c09d866b0885 0xc8c1a9466b88c6 0x73c0e5817886a7 0x18942cf820a839f)) (q (w 0x223e0468008911b 0x7b614683df03d9 0x115422781a902ad 0xa4c1ef87909123) (w 0x2256046836a9127 0xdfa44bc13b0c25 0x56c27848998fc2 0x226e34384231072))))) (q (q (q (q (w 0x1e4244ec3630011 0x14cc101489f8526 0x129c2104017802e 0xb2a161c53d0586) (w 0x96c2c448a18622 0x111c19582dc9147 0x22961db82fa888f 0x22a61b288a78782)) (q (w 0x22ae266856d0709 0x201e266856d100d 0x165a456c54706d5 0xf0c1b348af8b62) (w 0x22ce25985969163 0x1ad245ac49b0841 0xb723e2c56d0f8a 0x22de1c183810652))) (q (q (w 0x10fa45cc55906c6 0x10c245dc4cf059e 0x114245ec4b70256 0x10c245fc44f03fa) (w 0x105c2e448c1882e 0xd6c1c148c3890e 0x223e04a888e918b 0x22fa463c1551035)) (q (w 0x23262ab8487082e 0x14f432a48cb8dde 0xd6c1b246558826 0x233e1e18518919b) (w 0x2312468c61d0b45 0x117421148d38166 0x105c29a48d58826 0x151c1b448d78a8a)))) (q (q (q (w 0x236e147820a91b3 0xda246ec25b0cf9 0x151c00ec365003a 0x1f7e3ef85a291bf) (w 0x102a3dbc0fd0f6d 0x1a5a205c5b106a2 0x3c22fbc5650bee 0x15741c14327864e)) (q (w 0x238e34b856491c3 0x9dc28c48e58cc6 0x23a613b859891cf 0x19a2475c54d1081) (w 0xca41c148ed8baa 0x150c42048ef8702 0x150c1e8877e9083 0x23ce2ab856891e3))) (q (q (w 0x23d61b4830f06d5 0xada446c88d0569 0x122c2b448f7837a 0x121c47948f98aae) (w 0xdf401c838091f7 0x23fe2ac835b11fb 0x113c0a9832f09cd 0x2bc1c3415388aa)) (q (w 0x15642db85689203 0x241625984309207 0x4ba483c0370705 0x122c3ab44c18982) (w 0x149421585689213 0xb2a485c73d1162 0x1d9a486c4b30972 0x14fc0fb490f87b6)))))))) (q (q (q (q (q (q (q (w 0x9640fb491183b2 0xe741cb83689227 0xe762a588b2872f 0xa3c28d85030ac9) (w 0x24560ec81f69167 0xda2397c3d70e5d 0xa3c159491786be 0x246e29585969233)) (q (w 0x1534184830d06ca 0x1f7612f87dc923b 0x247e1e48103080d 0x1cc2490c1d911b5) (w 0xd0c279473188ba 0x155c48449238386 0x24960c884c69213 0x13ca48ec30b1239))) (q (q (w 0x138c27d4927837e 0x24a607e82b489c7 0xe02495c2dd06f9 0x16c43ba492d86c2) (w 0x24c62b0821c925f 0xd92499c2590dbd 0xfea49ac3c30a9a 0xb6444e493785ee)) (q (w 0x22762ae837f0702 0x24e614a82990eed 0x1a4a49dc01f025d 0x119c45d4693882e) (w 0x141e283820a9177 0x24f61af808d0551 0x162a329c65303ed 0x1224349493f84ca)))) (q (q (q (w 0x28c42981228d27 0x180c2ff85cb0bd2 0x250e2ac88029283 0x35603480d500cd) (w 0x251613080f50d65 0x20b24a3c0f50569 0x18841ac482d82a2 0x252630b85a28c43)) (q (w 0xf6e2b683db0b41 0x1e5a4a5c47f0ac9 0x14ac1b647978492 0x20260408808929b) (w 0x20b2192c325081d 0xd2c280482d8abe 0xd6c475494f8972 0xd9c2a8862292a3))) (q (q (w 0x1592311c36901be 0x187440a495388ca 0x1dfe2a3877e92ab 0x235a45fc557117d) (w 0x158446948d78aae 0x213e2aa884e91a7 0x2042293c3bd0a4d 0x150431f481188d2)) (q (w 0x21be29e886e8c7f 0x1f5a45cc0071171 0x3ec44947d781fa 0x22ce23288b29127) (w 0x160231ec5410c79 0x160c20e45818a7a 0x19617a8064883b 0x114e229852308ad))))) (q (q (q (q (w 0x1a8a22bc4631049 0x150421245238a76 0x9f22c1c4130236 0x15341e8809306de) (w 0x1b401687c084fb 0x7e40fa81990472 0x17543e5820d02be 0x4ec0ec87e30bf2)) (q (w 0x57c0bf81f48333 0x7642fc85d50332 0x175c0af41998276 0x4ec23188650342) (w 0x1b42e5436f88ae 0x10941068011005a 0x1e2c331859f03f2 0x7642a085f30be2))) (q (q (w 0x4ec231811b0826 0x175400681988023 0xb84212400d83b2 0x584006c00d0cd2) (w 0x110c2a086030022 0xdbc209813b08c6 0x32008c11b03b2 0x118c22181610a82)) (q (w 0x1d52006c4130276 0xc4428c41998b56 0x7e4476842485c3 0x1dc4220436f8a82) (w 0x12ec13d8518884b 0x1fa43d3820c8baf 0x1d5644783688d47 0x1dc604e81e10419)))) (q (q (q (w 0x1022395c1d90e55 0x67c2794325864a 0x198c31e47c1832e 0xd661c88358904b) (w 0x169a3a6c74d0ac9 0xf842d041fb83f6 0x41407548658ae6 0xf841f2877681d7)) (q (w 0x1abc31782b292af 0xd341a382fa92b3 0x6662ac819892b7 0x1f6a4aec3ab0805) (w 0x169428187a301f6 0x50a4afc29307be 0x1b624b0c5cb0bde 0x9c13f4963871a))) (q (q (w 0x32c04180e301ca 0xd044ae4965810a 0x179431c80590176 0x1b2a02cc5c70bb2) (w 0x232c37643418452 0x1bc07145d98682 0x178c2ed406f80da 0x176205dc0870176)) (q (w 0x2e4221811f022a 0xb9c19c82e30052 0xc840d184cb00b2 0x39c05d80cb0806) (w 0x3c28481ed01c6 0x179c07d806f0f3e 0x16942ba85a70f42 0x392014c29307be)))))) (q (q (q (q (q (w 0x32c4b282f30642 0x10842ec40598756 0x5bc0cd84af0c26 0x27c016802b09ba) (w 0x18e430f85c70cf6 0xb9c19c82e505d2 0x164201831b067e 0x140c26585db010e)) (q (w 0x1e842d2800f0a12 0x3ec03785a70e5a 0x1802016c29307be 0x32c201831b0672) (w 0x170401380e50176 0x1e7c0078029005a 0x1e842f380fb00de 0xf7c2d285750b4e))) (q (q (w 0x18b433186590526 0x3ec15a86250c4e 0x1f644b1895f0526 0x169428187a301f6) (w 0x110a013c29307be 0x1224228402985a6 0x1af2016c417029a 0xa4c0138059910a)) (q (w 0x172c2f5402781f6 0xcfc279406f8246 0xa644a487ca8173 0xb8205dc13f09b2) (w 0x14b43d640cb861e 0x39641f86d681c7 0x39e30086490761 0x7d40fb800f00dd)))) (q (q (q (w 0x68e18c84ee80df 0x1a543a284d30b42 0xa020f6c69d0d0e 0x13720bbc17302ee) (w 0x157c01642e18336 0xb9e16c890085cb 0x146a18dc13b0f95 0x1e642b243218ada)) (q (w 0x1cb41f1882a8673 0xd6c49543ab8b46 0x1dda221c55911fe 0x61c0084489894a) (w 0x76418d81f5052a 0x17c43cf859f0f16 0x46c2f986630846 0x57c008c4630826))) (q (q (w 0x13761c78776895f 0x7640b2860d03e9 0x10ba2ecc5410236 0x55a2f1c4311276) (w 0x3d432145e5806e 0x1cb429b874c8bcf 0x187e1ad89348c1b 0xf0c2a6835b0039)) (q (w 0x60c0c384228c5b 0x1bb61e288588cf7 0x12ba32dc65b0565 0x118c09d811b0a82) (w 0x1eb647e892a895f 0x1f8c09d86070acd 0x20fe34a879f0d3e 0x1592000c0010bbd))))) (q (q (q (q (w 0x181c10445df8a72 0x221601d89068c0f 0x1caa465c4d10eed 0x1b403749018276) (w 0x76418d81f70416 0x1f443ee868f0282 0x1f8c2b6853f04b6 0x1ad439a86bd0baa)) (q (w 0x226a3eec28f0642 0x1aac356879f0a26 0x1cc244dc4130d4a 0x127c3bb490785a2) (w 0x15040fa449f8942 0xa3c44b492b8236 0x24ee3d38444912f 0xaca4a4c9590d1d))) (q (q (w 0xb724acc3210ed2 0x6c0974035806a 0x257e0ed81f492bb 0xf761ee84d70b41) (w 0x59233ac5c50ce9 0x1ff24b2c117036e 0x1ff61af81eb014e 0x259e1f083e50c71)) (q (w 0x171a4b4c28910f9 0xaca09cc5ff0272 0xe3c2c3496b837e 0x94c2c4496d8ade) (w 0xfcc401496f8ae2 0x5fe0bf877692e3 0x188a4b9c56d1029 0x6ec15949758122)))) (q (q (q (w 0xbfc277497784be 0x1a5c39a84a30b0e 0x180a17fc69d0d0e 0x146a4bcc2910512) (w 0x244305451b906a 0x25ee28484408c17 0x17fa4bec4cd102a 0x6842204287850e)) (q (w 0x56c0fa45ff833a 0x1f8c2ea82b30f96 0xa3c18d497f8c5e 0x23de07f88f69303) (w 0x45e31a81170c05 0x16824c1c4a90b11 0x16222d0c59d0ad6 0xa3c2d149858ae2))) (q (q (w 0x95c08f81f2930f 0x260e12f89829313 0x26120adc15b1071 0x55422a4985849e) (w 0x45412b81f29317 0x15d62ba8854931b 0x21a242ac18102c9 0x94c4af4869852a)) (q (w 0x45413181f292bf 0x264609d8444931f 0x10ba4c9c529085d 0x2740f34995890a) (w 0x34406682b4813b 0x79e20b899481a3 0x1b2a4cac1df0d19 0x15c44ca4997843e))))))) (q (q (q (q (q (q (w 0x1b4408386c48ae3 0x26660df84f4932b 0x249a135c5c504d5 0x5c432845c5899a) (w 0x49425b84308ca3 0x104c211499b8926 0x267e28681f4933b 0x7d4037817d0565)) (q (w 0x267e4cf858a80df 0x5e24d0c49d0851 0x5e24d1c1c9039a 0x1462152c2a7054a) (w 0x23c00449a58316 0x7d2044c6c30112 0x5e24d3c257023e 0x126c21149a9853e))) (q (q (w 0x26a615089a89357 0xb24d6c4d50b45 0xb62af86931052 0xaca349c18503e9) (w 0x5e2170c5a305c2 0xaca05fc2a5017e 0x135427849af90be 0x12cc2a589929363)) (q (w 0x11124c9c39d0926 0x26ce26683210c3a 0x255a4dac1250319 0x138422849b783be) (w 0x16c41a8840e9373 0x26f62d8839c9377 0x5e241ac4cd1069 0x1f9c40049bf897e)))) (q (q (q (w 0x10c418884c68fcf 0x2706317868a9003 0x12224d8c85f1361 0x270415b44898946) (w 0x270e0cf85a29383 0x15e40bc87e51371 0xa444d747e58a52 0x18bc2ea806e935f)) (q (w 0x20e6468883880df 0x103a33ac6750959 0xf2417d49c58696 0x272630e8782938f) (w 0xf1e1dc83c705f5 0x5e24e5c2930f05 0x87429881e91372 0x13d2298c55f054a))) (q (q (w 0x1e7c00642b18562 0xcbc1998240939b 0x17e44e6424189ca 0x46c21186690cc2) (w 0x263c32f43338826 0x7cc3cb863c89cb 0xde01b84548c7b 0x1b4a32fc54b1209)) (q (w 0x11fc36b466188f2 0x1af44be447f8d8e 0x1e7c3a2897c920b 0x12ee25d817892fb) (w 0x1e8a4c7c4631339 0xa3c22582b50ed2 0x230624288c08ed3 0x10122d4c5a911a9))))) (q (q (q (q (w 0x15e44df499d87ea 0x12f41e98596937f 0xc6c30b878287a7 0x2f618080bc939b) (w 0x1462180c30d0989 0xc361388599137e 0x165a262c23d0501 0x2f449343018602)) (q (w 0x12fc4d2818c817b 0x62e0c58436831b 0x232a25fc3cb0619 0x4540fa44cf899e) (w 0xa3c32d81f69197 0x6402b49a583b2 0x23ee2a288fa80af 0x253a2c1c4630b05))) (q (q (w 0x14dc3e7494f8b62 0x245629d89148f9f 0xf4a440c55f1101 0x14fc49f43d38a96) (w 0x252e29b894a927f 0x20124dfc4651065 0x15044d348058a7e 0x268629e89a0934f)) (q (w 0xc32451c53f1145 0x152c25f430d8a96 0xcce2318332897f 0x322d4c45d0b51) (w 0x11a444d400d8236 0x462a080109137 0x210a199c5410665 0x11bc392484381e6)))) (q (q (q (w 0x15e425d47258902 0x9c425dc5990a32 0x1e7c2e1800c84e3 0x1484296821c939f) (w 0xa9402e80be8a5b 0x24841bb873080bb 0x1af435b87e30cde 0x10fc3d3892093a3)) (q (w 0x27443c1837306ea 0xa3c20984cd08ba 0x274607e86c286e7 0x209e168813b104d) (w 0x19143f186710c0d 0x1a1c30c46078c8e 0x191e2d588f88c8b 0x1022330c6610d8d))) (q (q (w 0xb24e9c3b907de 0x26449049d58356 0x1e2c331863c93af 0x484329463d8236) (w 0x26262a0898903e6 0x1d5a412c78b1049 0x940a249d98b5a 0x95c0ce85fb0bda)) (q (w 0x1e4c15b819d8496 0x15dc2cb49db837e 0xc9424d891d05f6 0xba40798999081e) (w 0x1a0c2e7816513b6 0xf0c31e86270be6 0x11d41c486d10b5a 0x191c08d86d7037e)))))) (q (q (q (q (q (w 0x1b6436486c70da6 0xbea174c54d0876 0x1b424edc3bd079a 0x121c4ec89dd8712) (w 0xba617486d90aae 0x1e16045835f0f09 0x1b32473c3d111cd 0x278636589df844e)) (q (w 0x6c1b342e985d2 0x1b624f1c2c9048a 0x1e0436142e985d2 0x12c04880de8f03) (w 0xfd402f80f08097 0xba61c582e893cb 0xb924f3c33b09dd 0x98c30149d593aa))) (q (q (w 0xc2416549e984a2 0x27b60ed81f693d7 0x1b2c1c582290db1 0x22c3fc42e985d2) (w 0x27be10282328ff3 0xbea4f8c38b0db1 0x274c192840f123a 0xf0c1fe86c5132a)) (q (w 0x18f430a86a113a7 0x123c36986c70466 0xf0c4ec88fb08b6 0x155c36482050b5a) (w 0x92412c87808d43 0x27c435089dc8f03 0x15343c042e985d2 0x102e085840a8f03)))) (q (q (q (w 0xbea4f9c1bd02c9 0x4544a049f5858a 0x23ec34d49418236 0x27de2a186470b5a) (w 0x21a4a0c1d91281 0x1f2a2e0c5c10bb6 0x27722edc299026a 0xba404089f113ee)) (q (w 0x165c0f487ee85d3 0x7a6296821d0b32 0x1e6a296c0a310a5 0x153431e86410102) (w 0x190440481f28f37 0x19fe302867e8fdf 0x202604180850b95 0x27a2429c2cb1269))) (q (q (w 0x152c46048099012 0x196e32d892a93d3 0x15341de835d06c9 0x170c338800c93f3) (w 0x20431e400d8c32 0x27f625e82fa93f7 0x165c46f88a106c9 0xf4447449ff8a9a)) (q (w 0x14944ff48e98a9a 0x15dc4fa49ff8a42 0x191a4c9c39d1326 0xef417d4a018a9a) (w 0x18fe160863e9407 0x2816295849b06da 0x14ac28889ab115d 0xf0c2a6879b1256))))) (q (q (q (q (w 0x16623cdc11b0cc6 0x1e6c12488cf140a 0xf0c2a6863d0102 0xd2c17d479b8cc6) (w 0xaf420783250a4e 0x14ac1b249ab8786 0x23b647681f2940b 0x257621b895d06d9)) (q (w 0x1e6e2a0878b0f35 0x12ea503c13b0fd1 0x138c0bc44bb84da 0x14a42bc89b51346) (w 0xbea271c4930966 0x268e293873d0972 0xf0c2a6801d10a5 0x138e271899290a7))) (q (q (w 0x1a8a4c9c075012d 0x274c36480a103b2 0x1e6c3368a068d47 0x1d7c09d86a30dea) (w 0x89c36546a38ac6 0x274e11686cc936b 0x153432386d50d46 0x8b4350464793c2)) (q (w 0x126434d80810d9a 0x27fc2b489e10c8e 0x214a323c54d0786 0x166425c86a18a56) (w 0xf0c2a689ab119e 0x26ae15e840e8d47 0x32a504c5990602 0x214c1b2891d1356)))) (q (q (q (w 0x15343518a090a56 0x14ac49a46a38786 0x233c2cc88a11357 0xdea504c1ff012a) (w 0xab44f7437b8ce2 0x17543c081f293df 0x263c42986690a56 0x46c2a0849b0972)) (q (w 0xb0433385828f03 0x14ac4c483650c1e 0x199e46788af0492 0x5840ed81dd0ffd) (w 0x17543df81f512ca 0x924198866900ce 0x263c00580150032 0x13e44508599080a))) (q (q (w 0x22c429583450936 0x15a442089a30e7a 0x15042a683c313fe 0x2e3cd85f30236) (w 0x19a334c3451339 0x101408880150662 0x19a427c88a100ae 0x1cf44588345064a)) (q (w 0xcc61e180579346 0xf0c27cc54d1411 0xcc62eb83308cd3 0x1534180891d0d41) (w 0x14844ec43018786 0xf0c248839d0baf 0x153448588408e7b 0x211c4fc48418786))))))))) (q (q (q (q (q (q (q (q (w 0x26aa423c54d0aee 0x153446785990856 0x246c49a48b18786 0xf0c2a689f513fa) (w 0x166445885d69217 0x20da2ebc3c30a9a 0x119c377483781e6 0x1c22377c7250de2)) (q (w 0x27ca378c70b08ce 0x24c36148b18086 0x9d413985e29237 0x12cc1ce87750a52) (w 0x153450285988eeb 0xafe0d782be92cb 0x37a4c4c13b12f9 0x7ca00bc857002e))) (q (q (w 0x57a067c0cf019a 0x1334432411d823a 0x263e041852290af 0x1b5a4cec2e90da9) (w 0x25724d1c6d508ca 0x9644a3418b8316 0xf0c27189bc928f 0x1b42e044e38b62)) (q (w 0x4b4164843692bb 0x16ac2d9870c9357 0x96407e87d893e7 0x4f409b866693f3) (w 0x19b404087e90f02 0x11bc323879b0016 0x16c436c86c70da6 0x2e1e1838b0a9a)))) (q (q (q (w 0x16b4323c9ff0ad1 0x153400584990db2 0x1b544ee83c30716 0x1bd44f787bc8017) (w 0x2c37b85ad0d46 0x2762005c38b13ba 0x19a44ff869b0662 0x2c13e89f1045a)) (q (w 0x20f2005c9dd0786 0x25e415985a30492 0xcdc24d84a10c6a 0x249c27888650676) (w 0x19c431786810d72 0x133448386730f3e 0x1c343778729037e 0x16c439186f30e4e))) (q (q (w 0xf0c00585ad0b6a 0x2e1c5854d13ba 0x16b44fb866905d1 0x2e4f889dd0016) (w 0x4842fd824b03e9 0x15040a189610bda 0x27410580a3134e 0x7643f185d50f96)) (q (w 0x50e34485648147 0x2112125c35b06f9 0x2c4401433189be 0x4e609a81388bdb) (w 0x171c31c83a70b81 0x168c27588a28bf7 0x18242ea87450d5e 0x14fc0ec81f7134a))))) (q (q (q (q (w 0x25040fa46678ada 0x19a60ec87e30baa 0xc9e1fa8327080d 0xb72344c4810171) (w 0x1bce1c0838307f2 0x4fe14c813f1071 0x1144227803b02ad 0xbe4293835482af)) (q (w 0x1024082840505ee 0x86c22846f58772 0x1c0e1c587028def 0x23ac1d0823f00ed) (w 0x16641dc857706ba 0xee420485770a9a 0xec10e40778dea 0x8fe13a85188077))) (q (q (w 0x16d413ac3ed00ed 0x89c36c43b98d9e 0xee43c0c38b0deb 0x18b404b88ea8773) (w 0x16d4351479b86b6 0x242c1f888829073 0x1b3c2b0835b0c5a 0x1e0441c85b50772)) (q (w 0x145e28b87488773 0x165a3a4c5211025 0x1dee3a485170ef6 0x108a3c0c0030169) (w 0x1adc331866f02b6 0x25cc26688070d6a 0x56e24e853d0826 0x12c2409c2651195)))) (q (q (q (w 0x1f92258c5210a56 0x14cc47a47e5891a 0x154c3aa483d8a3e 0xa3c2b689488eab) (w 0xce629c8338908b 0x1aac29c88e50b01 0x96401343398672 0x1e4e12c87928b03)) (q (w 0x9a441c4870869 0x133c27748cb84b6 0x23960df8958899f 0x23e2483c3d70ec1) (w 0x151c48148f98b6e 0x258625989e89293 0x168a1a6c34d123d 0x247e29b856d0e9a))) (q (q (w 0xfaa4d2c30701cd 0x269e26b864f8c9e 0x56a18ec31d0eed 0x270405c415b88c6) (w 0x270644589788173 0x224a43ec29510f9 0x1cd43e749e9899a 0x273c30749f78d2e)) (q (w 0x16fc47949cf8c12 0x27f614d89cc91e7 0x25924ffc30b0811 0x103c06b88cf1142) (w 0xf0c34d8301012e 0xede1db8408940b 0x127419c4a0987da 0xa3c3ef89188673)))))) (q (q (q (q (q (w 0x26823efc5370ada 0x2c402e41f183e2 0x2686266891e80bb 0xb7c210446588ca) (w 0x108645d877685bf 0x139a45dc55106d5 0x6a622a844f0352 0x24124c4c4691311)) (q (w 0x241630c87e30ce2 0x282e2a383c506c9 0x1dda4fbc9f70ac9 0xe9c12a82691362) (w 0xfc447e49b1875e 0x283e1f688fc941b 0xbea3b5c0f90ed5 0x105c16a8535073e))) (q (q (w 0x24f41af82469423 0x122413485889427 0x26c43474a158c0a 0x12742b687cf03da) (w 0x1a543a286970e6a 0x24aa4d8c69d0d0e 0x1fee3c587350ff6 0x267a3a9c0ff0ea5)) (q (w 0x1a6a495c78b0e6a 0xebc3bb469b9082 0x95612a8269074e 0x1fc2134c2d50661) (w 0x12d421743318276 0x267e1fb892c8fe3 0x1f6629f825b0fb1 0x2e60df84810171)))) (q (q (q (w 0x22b250bc35b1159 0x6e1ad801f0036 0xe0c1c9832913e9 0x28662ae835b113a) (w 0x1574227832f06f9 0xcac197837e9437 0xde01b8890943b 0x207e2ae82d5103d)) (q (w 0x1ae03380e900d5 0x2252074c41306dd 0xf044e2436f8aaa 0xdbe1af836e9123) (w 0x36e06d828301bd 0x76409d800d0419 0x3a608d80e8801b 0x2812141c90b0d45))) (q (q (w 0x4c424b848f1172 0x18b411a82330b5a 0x8740b580488d47 0x2064003806100ce) (w 0x1e6c0bb81110312 0x1eac2bc80d70502 0x15342cb851901c6 0x18b445088eb0786)) (q (w 0x214c189830905ea 0xe041f983830c3e 0xd6c41c86a30ac2 0x5ae1f6892c80c3) (w 0x5de2a284171105 0xda20c4c3f713e9 0x2341b44281877e 0x168a1dfc55506be))))) (q (q (q (q (w 0x1d142fd8767063e 0x189400780830056 0x1f643ed888d075e 0x76422587eb056a) (w 0x98429f828f0ada 0x1b743e287668a33 0x1b7646884568d47 0x92a1eac29307a9)) (q (w 0x167c3f0479b8ab2 0x58c16685f106fe 0x1e5410e466b8cd6 0x110421f8133059a) (w 0x4ec42886dc8f2b 0x115e22b86730fc6 0x2bc36ec0a90011 0xc04b47ab913a))) (q (q (w 0x1f664c988888f8b 0xd9400e88a111cd 0x1f862d7835b07a2 0x1fae3f1866f0849) (w 0x1a6c502808b1325 0x1862d6862d00c2 0x23522f6c5610bd9 0x14e425089bf02fa)) (q (w 0x144c16f874a90a3 0x104c35286ab0f3e 0x220e16c88d285bf 0x9aa09cc1df0271) (w 0x15a244ac2950532 0x1ada44ec5b90922 0x1fae2d186bd0fd6 0x3ba45cc2c1142d)))) (q (q (q (w 0x6e427a40ef8182 0xe7c2be48d18902 0x14d246ac2470a6a 0x1d403c83810732) (w 0x286403d853480f3 0x1e41b4836b072a 0x105c2ae855106b6 0x9a62ae826880f7)) (q (w 0xdae4fa84b503cd 0xe660588561070d 0x110a44ac28f1129 0x146a221c2f907da) (w 0x146e266879f0e8a 0x1e0a2fbc5370bed 0xb3421f492d8e9a 0x30e0618986937f))) (q (q (w 0x9a249bc2f5126d 0x40402e4269890a 0xe44038862080bb 0xe4616c88e08203) (w 0x22310c29b0c19 0x238647f894300ea 0x10a24e2c9370595 0x16f444841838306)) (q (w 0x1f1600387c48853 0x21b23ddc5370f75 0x1dfa436c5510592 0x28161ad88df11c2) (w 0x139a203c10b080d 0xc1c31a4a198356 0x16242c583e512f2 0x1abc43287610b46))))))) (q (q (q (q (q (q (w 0x15b430485d50e8a 0xed417783b290cb 0xaa610d82a885df 0x54441681ab0439) (w 0x2ac16d43b38abe 0x114410e832b076b 0x14d412180070d22 0x157c20b81e306be)) (q (w 0x234154482d8aa6 0x157c1af8247105a 0x80a154c553082e 0x4ac2188191011a) (w 0x78c20b815102f2 0x28620a8c2a90aa6 0x5e41008431096e 0x78c03a83b3043a))) (q (q (w 0x1a4419582a90aa6 0x157c20b815108a2 0x10c40c8820280eb 0xeca0c8c5530256) (w 0x1d40c88179076a 0x54434884510656 0x105c2af80070552 0x154c45e407583c6)) (q (w 0x27d43f882fa82a3 0x874121853506ba 0x78c22682db0072 0x22040a881790aa6) (w 0x80626f855f082e 0x22154c2450011 0x554154c2a9025a 0x1d4100845506bf)))) (q (q (q (w 0x1142100c55f082e 0x157c03a841706be 0xe41d9882886bf 0x105c15481550d22) (w 0x8041af807503c6 0x1d4154420186be 0xb644c54075882e 0x80403a835f8abe)) (q (w 0x12f42be4075882e 0x1f4a100c2f70486 0x23c010424386c2 0x23e10b83808043) (w 0x3ae06083ef01d5 0x87401c80a70011 0x78c096812b054a 0x1d424389f0814f))) (q (q (w 0xc5417d412b8d9e 0x154c43689ab072a 0xf3c05380c4872b 0xb14100836d086e) (w 0x284c4988a11073e 0xe5400480ab127a 0xb541ad888f0a6a 0x157c224812b05b2)) (q (w 0x1d42a981e3082e 0x2492055c821014f 0x26ac1018591062a 0x3162a9886d025a) (w 0x1164498832f1431 0x157c0598155070e 0x31604a80c4825b 0x4b406280ab0011))))) (q (q (q (q (w 0x105c2af835b0a6a 0x1d4242855303c6 0xe2c3674075814e 0x15f417c84e6814f) (w 0x3161e6859c8157 0x10ba03ac0750255 0x1f12095c55113ea 0x14cc41e8365079e)) (q (w 0x4ac2608176825b 0x806243841713ea 0x1d421b6c2930d89 0xe3c0cd84ed060e) (w 0x15943dc88a3063e 0x1abc2d285a30566 0x17543a286270d2e 0x15b429b86090f16))) (q (q (w 0xe3c3a8439584b6 0x168c0cd84eb063e 0x1a7c31782b30b4a 0x228c18386950e8a) (w 0x14dc12d87b90ada 0xbea1cfc6970e6a 0x130c11f43b38782 0xb841838742847f)) (q (w 0x15b429b85f70b12 0x18bc2b6858b071e 0x1d1434b87350d3e 0xc7c29b85650d2a) (w 0x1622170c91f0c1a 0xed612f82b30302 0x27921e0c3f30bd9 0xf2c2054437820a)))) (q (q (q (w 0x11262d688408817 0x25ba226c5ad0bad 0xd8450744558a7e 0x11662a2889c86c3) (w 0x22ea260c5ad0d35 0x158443b44c386b6 0x3162a680c489d7 0x211a25dc5b30975)) (q (w 0x14fc40944ed877a 0x175e29087e48b23 0x1dd22f6c2d51435 0x14fc49546918b66) (w 0x3a623180e88d37 0x1fea3a1c5470fc1 0x118416f47758a7a 0x62e2a8818a85bf))) (q (q (w 0x26c200bc093002d 0x15843ca47d388e2 0x1eec0c287c88f2b 0x1a7c2ea853704ca) (w 0x1f3a3f0c6970e6a 0x14dc2448a150762 0x180432482f30ada 0x1e3c0e986608c03)) (q (w 0x15bc1c7858a8c93 0x46c4e787c88adf 0x1f962d888ce8f9f 0x240a045c08b122d) (w 0x27fc40b47f18922 0x32c16547fb87e6 0x1e36124878c9027 0x10321dbc3ef076d)))))) (q (q (q (q (q (w 0x261a185c4090616 0x115a40bc4510996 0x13343f54457899a 0x8b436448218276) (w 0x20f616d81a8905b 0x130a419c4691065 0x1e7c2cd44c38592 0x166e34f86950fc6)) (q (w 0x9fa309c1bd0c25 0x92435948418232 0x12a433d87ba908f 0x110233dc7350cc6) (w 0x1fc2268c4d1026e 0x18bc41747f18a8a 0x21de2df88fa90db 0x1a22440c5511181))) (q (q (w 0x1294468489d8996 0x20fc443820e9177 0x1f8c147813b08da 0xf14203446d8d3e) (w 0x128c1588588880f 0xcb401a42b18676 0xcb61338914806b 0x20fe2a6894d11d1)) (q (w 0xc12139c2730d91 0x283417d43038606 0x12140a8430586c2 0xdc1c34361882e) (w 0xd6c15482d902a6 0x1e921c3c4170aba 0xa2c14347a58b62 0x17a42ee8087013a)))) (q (q (q (w 0x21e00781230bd6 0x205204ec3910011 0x78409c4123906a 0xa1e04887388273) (w 0x1022145c6110b0d 0xd9a204c10d078a 0x17761d185850c7e 0x1eea10fc21f0d91)) (q (w 0x99c36141438286 0x14ec13381428bd3 0x10341c9840e8bd7 0x13260b984c88727) (w 0x7ca308c4cb123d 0x61613287bb030a 0x5da39cc38b0e25 0x121c20b85451002))) (q (q (w 0x1bec1c486fc9003 0x20d42dd8232906b 0x20d63d7834111f6 0x22f616c80370721) (w 0xbec4fa836f0401 0x22f42f6800900f6 0x105c243834106b6 0x6c122407b8aae)) (q (w 0x20d4243841700f6 0x1b3c48387aa80f7 0x96c34d86b507b6 0x7ca100c8cb0d8a) (w 0xd7c04086cf10ca 0x1ff41ae887306d2 0xe8c1d686c30256 0x14fc46586c50402))))) (q (q (q (q (w 0x44c03a86c904b6 0x5ec20b8431003e 0x23ec27b85c90bc6 0x151426f86db0452) (w 0x105c45f84cb00ea 0xc544614201890e 0x105c4f187c70592 0x155c3538009090e)) (q (w 0x21da122c4170a8a 0x80610082ad07fa 0x221b7c4c70bc5 0x16342ca86a713c6) (w 0x17b427381730bc6 0x1514098835f06b6 0x105c24380750452 0xba436743db8aae))) (q (q (w 0x22fc1ed80750402 0x1ec1008487082e 0x80603d82011402 0x21cc0f5836311ad) (w 0x7ae243841706be 0x1b321afc21b0705 0xc41e42018402 0x1f0c0c7812f05ea)) (q (w 0x15142ab88c302ee 0x8021edc487082e 0x4ba100c07b044e 0x1d4461818f0036) (w 0x5cc1b7401b82ee 0xb5417d82431052 0x155c10a821b1036 0x1d424384170a8a)))) (q (q (q (w 0x155c41182c70dee 0x5de00d8487082e 0x27d4121816b0b7d 0x89c2a288fb0426) (w 0xb5422881770036 0x105c2438557089e 0x5cc4148748831f 0x151421885e303d6)) (q (w 0x7ae03a8487082e 0xdbc0d481731051 0x7ac18886d10b5a 0x5dc0c788fb143a) (w 0x105c2a285570036 0x1ec1008075090e 0x2ac46382448037 0x2ae0b981751052))) (q (q (w 0x105c2a285ad06de 0x5de47d8075090e 0x63e38882e90b7d 0x178a0bbc31102ed) (w 0x63c2d681770156 0x121c47d84170a8a 0xf6a055c075044e 0x16b4388417780ea)) (q (w 0x15f4122418f85d2 0xbd417c836f02ea 0x1d420b854505b6 0x1dac3624175890e) (w 0x6a636386bf0382 0x1144227815502e9 0x23ec0c781770156 0x1d424384170aae)))))))) (q (q (q (q (q (q (q (w 0x6e03d82010036 0x6c2a288f90da1 0x6e03d82290402 0x12e02587f90011) (w 0x1e7441280810bb9 0xe4203dc11b0cc6 0x237436340ab815e 0x1b2c3d786c913be)) (q (w 0x97c30241558682 0x6c0aa86d282eb 0x5de11186c882ab 0x2c367822300c1) (w 0x1b2c00d81550db6 0x1e2c3f741558682 0xe8c3ba418f8236 0x55436b41eb831e))) (q (q (w 0x276411809c82ab 0x8061e8878511be 0x1b3c46e82e90db5 0x1b5c00d86d313be) (w 0x84e36582230d92 0xd0410983890dd5 0x173c0ce81648427 0x189c2f9882f056e)) (q (w 0x6760df84750236 0x20c10ac8f10d85 0x21410a421b8102 0x20445c42438102) (w 0x1b6c12c8214848b 0x190410ac6d311ba 0x84c21d819d048a 0x1b4c23a82230d92)))) (q (q (q (w 0x1b1c36b89df0036 0x67604083410d96 0x1b6c121821b0b81 0x1b5c00d86d311ba) (w 0x1b2410983410d8e 0x277c0ce80fd0446 0x940b2419d8d96 0x85432085f30b9e)) (q (w 0x6fc36984750236 0x6c04088b9033a 0x84c1a086c70dae 0x1b2c4ef82230d92) (w 0x27443c986c2804b 0x5941ad820082cb 0x277c46e86db004a 0xd0400d86c70da6))) (q (q (w 0x1b2c11186c90dae 0x960aa86d10426 0xd3c03580130091 0x271c207405180a2) (w 0x16dc3ab41558726 0x9424585570da2 0x67626484fc82cb 0x5942ab81fd06bd)) (q (w 0x242401241fd8d96 0x84e3c4801c8403 0x85626f82d508a5 0x174c35f81d100a1) (w 0x14c43a9894305f6 0x1b1431380b1133e 0x1ef410a88cb03d6 0x151c1ad85cd03fa))))) (q (q (q (q (w 0x1b4c363847b1106 0x594245801b0aae 0x1b3c4f080250d96 0x8042d586db0682) (w 0x6e0b28389004a 0x14f433187350fcd 0x151c4664025893a 0x596109888880a3)) (q (w 0xabc0da80a3010d 0x1ee2043c7e30376 0x18bc39a82b50802 0xa3c48786bd0d6a) (w 0x1b2412d853f0036 0x5642b1875f045e 0xfdc3c3808a8147 0x85410987ab0012))) (q (q (w 0x1b1409986c30156 0xa3c013872b0fae 0x28c367835b0ada 0x123c00d853f04b6) (w 0x5642b1875f0a8e 0x1b6a051c22f0d92 0x22051c0a31402 0x74647887850122)) (q (w 0x1f6c00780830001 0x140c3b2400193f2 0x1d144a1800107ae 0x223431280990056) (w 0x1b0c4e889290896 0x9c36280ab03a2 0xa3c367835b03b2 0x185c42440018036)))) (q (q (q (w 0x114c362820b0996 0x221416c80ab0132 0x96436181d10722 0x1b3c1ad828f0002) (w 0x1b240ec855705d2 0xff405188f30036 0x158c3af8231091e 0x62a3822f02b2)) (q (w 0x1a940998745102d 0x28e2b687b90ede 0xacc068808703e9 0x76431785d5056a) (w 0x10542518966810f 0x145432e85890ece 0x28c04386af0d7a 0x76421d83570a5e))) (q (q (w 0xa3c333856d0a7e 0xde4490408784b6 0x1a9420887e30d1a 0x1ee405186a30d5e) (w 0x21c1b483a3078a 0x2042b6853f03b2 0x1b2412d828f0cce 0x28e47a88a4810f)) (q (w 0x1b3c1ad881f0efe 0xa3c3338081010e 0x16b436b86db04b6 0x436888f90eae) (w 0x1d7c11786c90a8e 0x56400d85570ac6 0x185c4904001891e 0xe0c1eb80990b4e)))))) (q (q (q (q (q (w 0x1d42043c28f06fa 0x16ec3ab40d1863e 0xafc27a41fd8da2 0x103c1eb83350e5a) (w 0x1ad436183c50812 0x92403d82670d06 0x4363849d0cfa 0x8062dd822d0d92)) (q (w 0x70436182670bb1 0x804087810d0f7e 0x1b1c369822d0d92 0x122c22d80010036) (w 0x122c36b86d1090e 0x20e2100c55703fa 0x1b6c36881fd090e 0x8ca0fec5570402))) (q (q (w 0xf0c26088fb09f2 0x23e400d82050b5a 0x6a436742018a8e 0x1bb400b810b0206) (w 0x92413086c3078a 0x1b240df801b108a 0x23e436b86d311ba 0x5e00086c70a8e)) (q (w 0x5cc09987591001 0x168c265815708a2 0x189431487450bea 0x121c20b82050aae) (w 0xd1c20341578036 0x64416b805502a6 0xaa41cb853313ea 0x37431180df06ce)))) (q (q (q (w 0x1b0c1e280930116 0xadc124826101e6 0x15b424081570566 0x105c2438233051e) (w 0x6fc10086db002e 0x155c2a388f90dae 0x1b1c366801b040a 0x5e0fe86d10002)) (q (w 0x1561058139041d 0x12b209cc1d912fd 0x19dc0b781b10cb6 0xc1c18f86350ea2) (w 0x54e3b385a3071e 0x55e1e18301081d 0x1af43dc81531145 0x7642b681390d5e))) (q (q (w 0x5a09cc53f04b6 0x246c46c41538712 0x1b3c1ad83a3075a 0x144c31f8a168323) (w 0x217414586ab0102 0x46c24e853d0ada 0xe8c055804a8353 0x42439981a90d8a)) (q (w 0x1a0c35a84f50382 0x924133807b0d86 0xd6c4e986c90cfa 0x1b3c366801b093a) (w 0x120400b833f02a6 0x12e00086c70dae 0xaec175806b0f7d 0x32c1898633059a))))) (q (q (q (q (w 0x2284024863d0ef6 0x264c16082cb0612 0x14450288df0102 0x1d0c1ad86c711b2) (w 0x1b3c2d7822d0836 0x1ae1fc879a8093 0xef41e682fb05aa 0xcfc36680ab0092)) (q (w 0x43638481002e 0x1260a986cf06b6 0x34c084c09911dd 0xef41e6840305f6) (w 0x2712069c35b0746 0x34c0288a0511be 0x6c2ab83df0536 0x1b141ad801707fa))) (q (q (w 0x12436280f701a7 0x1b3c3a1882d0d86 0x106c00b833f02a6 0x1b5c02586cd0db6) (w 0x1b342d788fa8093 0x139a025c0490da6 0x178c0b9835b0bda 0x1b3c2b683850936)) (q (w 0x1b1c240833f02a6 0x121c20b85450002 0x12436988c90996 0x14fc00b86d70746) (w 0x8b402586db0d92 0x1e4004404b8d9a 0x278c45e85ed13ea 0x155c1ad80510efe)))) (q (q (q (w 0x1514000801b040a 0x1b4c0258487082e 0x1260a986cf0092 0x12424585b90261) (w 0x12636681530d9e 0x1df2025c35d0501 0x1e636189d104c2 0x6a07bc1530d9d)) (q (w 0x27ba0a9c049051e 0x6a6024801b0002 0x6c1028487070d 0x920fec0f70002) (w 0xd6c45686830582 0x964cc81910126 0x1b4c24e8475067e 0x1b1c4e8807f03fa))) (q (q (w 0xdc402480170002 0x1b1436b81a901ee 0x127401280788353 0x96240833f06e2) (w 0x1b0c345826110d9 0x7f4265807f124e 0x12401286d31192 0x5c19f81a901ee)) (q (w 0x1b1c36b86c50902 0x1a1c44e40258002 0x20bc369862b1192 0x94364825b11ba) (w 0x6a436386d7037e 0x9602480170002 0x1b1c0df8207056d 0x3ec00d828d0002))))))) (q (q (q (q (q (q (w 0x1b5c01280170092 0x8c23d8162804b 0x83c2f081e1014a 0x6c409a83d90412) (w 0x161c4c1867f094e 0x1ccc39685a310f6 0x13a400d843b0ada 0x167c00086c702a6)) (q (w 0x18a42fa86250e8a 0x14f4313873510c6 0xdc401281910092 0x1792011c01701ee) (w 0x23bc4428169033a 0xbec26f82150692 0x1afc04988f50096 0x8c3eb88f70d86))) (q (q (w 0x1524363835b0ada 0x6c00082050aae 0x3dc02480170afe 0x106c01281530916) (w 0x4e436340238a7a 0x8c36484e90876 0x4024802502a6 0xdac17d40238036)) (q (w 0x13840bc81e50cae 0x232413486c902a2 0x1b4c09c8545082e 0x42ab843b0d8e) (w 0x3dc02480170036 0x940a9848b09d2 0x12f409540238046 0x121c20b82f505ee)))) (q (q (q (w 0x2e2012c0230db6 0xcac01b824101e6 0x27441eb80ee806f 0x120405c81fb01e6) (w 0x28640d681bf067e 0x1b1414782f909ce 0x16ac36b81bf1126 0x6c00080490d8e)) (q (w 0x23ec00b88c90996 0xbea025c0230db6 0x1b14012804b006e 0x16ac36b81bf1126) (w 0x121c46484cb11f6 0x1b1c36986db082e 0xab400b82050aae 0x6c14780230002))) (q (q (w 0x2c38940258092 0x108c19e8116806f 0x127c281850909ea 0x1a1c3d0876510d2) (w 0x135426987450cc6 0x1e4431286270c56 0x12e14781bf056e 0x24dc4e880ab03a1)) (q (w 0x741eb82cb0096 0x5c1fe8a0500a2 0x11ec2a1801b0092 0x1b5c367835b0d8e) (w 0x9420d800b1402 0x6e01186db0002 0x274416a806b01a5 0xef41e683d105f6))))) (q (q (q (q (w 0xcfc36780490036 0x106c0058a010dae 0x8c36d8001004a 0x15cc3274001802e) (w 0x1a3c12a885c802f 0x1a4c2c4401b8ada 0x1b22011c53f04ca 0x1d1c32e4025845e)) (q (w 0x3340fb404992e6 0x14fc0ec85190f72 0x16b403b404b84c2 0x1de1e2808a80d7) (w 0x1e61b180a90701 0x6ec250811f0b51 0x2964fa83648117 0x1d7a055c45d0ca9))) (q (q (w 0x142069c2ad0ac6 0x30a077c9db13ea 0x1a7c34a87e30e8a 0x1bb436440c3851e) (w 0x24e04986c881ef 0x174208bc34b0f49 0xd343f641398a7e 0x13ca0a8c43701da)) (q (w 0x1b220a9c4d510be 0x4a4364416984f2 0x64610186c88253 0x1b2204bc1ef012d) (w 0x7fc364408d811a 0x25604a86c8833b 0x1b220d4c5490d91 0x155436441ad8a9e)))) (q (q (q (w 0x6ee2a986c88363 0x1b220f0c22b0d91 0x78c36441fd8442 0x7960f286c883c7) (w 0x8ca093c1270d91 0x7bc11a41ff83de 0x4be0f7812e8403 0x1b22101c27b0d91)) (q (w 0x7bc03e420784de 0x84e42686c880fb 0x1b2203fc07f0d91 0x223c364421590c2) (w 0x88642c86c88437 0x1b22111c7790d91 0x9f4364422b909e 0x8be4cb86c8845b))) (q (q (w 0x7a2044c0890d91 0x7bc26241e983de 0x8d60f7899c8467 0x1b220c5c1ef0315) (w 0x7bc17442418eaa 0x9160f789928487 0x36a12ac3bf0d91 0x7bc3ec40db83de)) (q (w 0x1860f7806084df 0x1b22096c1ef0259 0x7bc3e240218042 0x1d603a86c883df) (w 0x1b2213cc3610d91 0x4540f9427b9096 0xa062a1864684fb 0x70e0e1834303f5)))))) (q (q (q (q (q (w 0x25b411c885f02fd 0x1cd40a181ed09e2 0x247c34e86870d2e 0xbfc34a87450ec2) (w 0x5fe2b685370aca 0x193c14b829d0c01 0x24ca0f6c3e307d2 0x1e3c19c42398a76)) (q (w 0x292145c6d30dae 0x5d2146c35b0aa2 0x4ec3fb4175849e 0xabe2b683aa8553) (w 0x269a15dc1bd112d 0x17dc48f860d074e 0xafc1d785f6857f 0x144441d42bf84c2))) (q (q (w 0x1a543f1879f0412 0x6043dd42c78d3e 0xb5608a826502be 0x1f94316890d0c3d) (w 0x1c641e0870085af 0x1c0a16cc7210dce 0xb6e1dc86e30782 0x9d419280cb05f5)) (q (w 0xf0c083826d0b6a 0x1bec37086f90c3e 0x11f43a642db85b6 0xd94188871f0b42) (w 0x276c17d83d70976 0x9b4477899f0702 0x14ec2a6835b0ac2 0x1b9437e80b1043e)))) (q (q (q (w 0xb6416d87110e0a 0xa7414c81a10716 0x27d20cac1950522 0xd6c30f88ef02d6) (w 0xb3421e88988343 0xa7609d82c684db 0x115a163c11510a9 0xc1c25642d9851e)) (q (w 0x96c29f858b1146 0x1fac338897a85b7 0x1f4426682e98c32 0xa3c3f542eb851e) (w 0x96c3d842f98276 0x4ec174831a8603 0x1444268865285d3 0x7cc0fb81150232))) (q (q (w 0xee01c803a8627 0x175409e813709c9 0x162c33686af088a 0x14fc266856d0272) (w 0x224417d432b84ce 0xce629d8912866b 0x201219ec6bb1395 0x15b42ea88650d5e)) (q (w 0xa4c02c43418a7e 0x1f2202cc0f5101e 0x1f044bd434382fa 0x1d143cf84cd02a6) (w 0x54e34e86870d2a 0xd1e1f183e905e5 0x65e42f819712f5 0x10821a4c0010885))))) (q (q (q (q (w 0xac39f434d8bfe 0x22d42ce402b8f96 0x60a1a7c56b0a12 0x143c04183830e) (w 0xd5e122837e800b 0x20e419282bd0899 0xd5a1aec3c30b6a 0x102420283690646)) (q (w 0x1b3c1f8862d06b6 0x15341ae86d90716 0x253a191c5b50786 0x1c521abc78f0c92) (w 0xd761c5873909c6 0x9d4485835705f5 0x11dc23e86c706ba 0x116c19185b50906))) (q (q (w 0x1c9c2eb86c686af 0x118423d85970e52 0x1c8c450823f08e6 0x4c413a890b05f6) (w 0xf0c2a6861f0c5a 0xc8c1ab845b0b6a 0x411886ee847f 0x119c121872686bb)) (q (w 0x8fc1ae87290e2e 0xf1c348424386ae 0xd5e2a684e308b6 0x74c4a7852705f5) (w 0xc8c121845b0b6a 0x1b1c23d803686bb 0x8fc121835706ba 0x27d40c540378646)))) (q (q (q (w 0x26f4294852b0aee 0xf0c00584b3125e 0x1d7a0c5c3230d9e 0x1d740c5423f855a) (w 0x13fc223877a8317 0x91448e84b9129e 0x9dc0e582fb03de 0xb5c25d827511d6)) (q (w 0xf1c2a6862d06b6 0x62e0c583230b6a 0x16d4504842905f5 0xe2c36782d7057a) (w 0x148a0c5c3230316 0x20417d80cb0492 0x187c1ad88eb04ea 0x1b3c01b83230b6a))) (q (q (w 0x32c4b240378716 0x55a0e5c5b50786 0x72c2da82bd1216 0x72e0c5832305ee) (w 0x8d201bc0370db1 0x1b1c36b86c513fa 0x8c415e83b707ae 0x15dc2cc803700d6)) (q (w 0x16d436781cb05f6 0x15341e1818b0646 0xdc13a8282806f 0x78401bc3230b6a) (w 0x2c22686d880d7 0x9cc03586cf0716 0xc14004406b806e 0x187c31680cb04aa)))))))))) (q (q (q (q (w 0x88c290852b00d6 0xdc13985b50786 0x62e01286d880d7 0x25942cc80cb0d41) (w 0x1b5a065c54d0786 0xf0c140849706e6 0x1b6411a86d30b5a 0x1b3c1c5818b0d9a)) (q (w 0x67402b418b80d6 0x7fc24c822d0406 0x42d682810196 0x8141e1800b0e2e) (w 0x2e053818b00d6 0x1cc202bc4cd0385 0x270c3e5418b92aa 0x70e14c859f0e8a))) (q (q (w 0x72e4d180750f1d 0x1982101c46b0da9 0x88e101807503fa 0x6b444488830435) (w 0x1b42116c07506b6 0x8b43168231871a 0x8d616b8230845b 0x90e36b838b0d9e)) (q (w 0x1064139c2c91045 0x164c17d853511de 0x202c1b488f5077a 0x86c121835b0ac2) (w 0x1b3c11681ad03c6 0xa9c498422d8716 0x280a0a7c0b3029e 0x15841b488f511de)))) (w 0x8b4059835b035a 0x116c38b0d9e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(2,100066162565253),(5,1139536065151549495),(6,3800484172986658922518),(8,10957829906074121445417),(11,37178011155901248191430686),(13,114852565058370487449927709),(14,134155184259205),(16,59243416400315122732539956),(17,114859316620756203868667949),(18,16711491636),(19,436884902009806879),(20,13208337187768711299079),(21,1396149973036736519),(22,8855477612800871088297),(26,15436669071),(27,1139534413735321653),(29,9076694405056833142919),(36,4612194981816908365884),(37,114859316620724867921518621),(40,136903963369668),(42,93694038664121072536961028),(43,34155991790803048800436241),(44,4612077867333123825693),(46,67103315912816914783772817),(48,76473745650163272652611637),(50,5111763974927156791759565879345288),(53,139103321989175),(55,589388335341406211309560119138526701961222),(58,127008962437172),(59,134155519369363),(60,1108007568553533587),(61,1032479775680835256239520129065),(62,100067571884085),(63,968361341596360756),(67,609131486839735665730242666549),(68,81922609283100),(69,287236245327359959558202499117),(70,10000425012),(71,9076798001593970057399),(73,10537312308),(74,10000310324),(75,702643465285042229),(78,8523364151434700537988),(81,9003024539396548968596),(82,9003042553245839540430),(83,1753209),(85,13134644792563942072388),(92,34156213124694392430731296),(93,549495783079452719),(94,4103505915361204218941152709762555478475636777),(95,549700692219197856098387468438),(97,1697917537020731414),(98,1139548160517578940),(101,1153060608130425020),(103,11363613213309903577117),(104,33854018585813375246762030),(105,16711688232),(106,62870636581021727692275848),(109,5111711971772292256281481385705525),(113,1153060608667254963),(114,16107307089),(115,3542193746400837730332),(116,31133566403653505653219348),(117,68010157743385838343037070),(119,9335174023512961245390),(123,123709487816756),(128,3505268729207736336405),(132,1108003719927685143),(139,1139543211977195725),(142,89464348029139843910254597),(145,115465624150917801633890374),(147,125905424130100),(148,95118829854772),(149,8707908163813708087502),(150,9002934453658025254965),(151,774711505958502453),(152,140754200363223),(156,15385147558008749203476),(159,36876296250373398803701807),(161,4612231017761222754364),(167,7932924208295196221575),(168,557140120071893146995522715793),(169,13909353995516412297263),(170,9445746390018483814557),(171,9445872508401713160352),(173,4612194981816908365865),(178,9003038044147848290452),(180,103915459944500),(181,1108009218089869462),(184,220455974060076),(186,1842040971433844782),(187,16711606324),(191,4612231016112089563240),(193,107598678058756988312461357),(194,114859316620755654112813076),(196,8449613206687204286623),(197,4501514517374651056198),(198,77380587552798587014054061),(199,126038633730647414276530217),(200,9002857882567748780084),(202,558512880690389039),(203,115465624137407002751410223),(204,1139547611097530583),(206,12684795956),(208,9335160512714548895894),(209,111225344864161882050388047),(210,309521886338974364513270726688),(212,16712114228),(214,16980549684),(216,2007092),(221,16443547700),(224,131951059410985),(225,1860053720004730927),(226,33852284393686771224117264),(229,1080964524003893300),(231,132504104681649),(232,1139547609352085638),(240,12953395252),(241,12282388532),(242,12550823988),(243,9003096605238333579460),(244,2854839792045954074922703708873042622504157237),(245,126035128849273409461723177),(246,63140865400599605625402719970435522591),(247,85771907293237),(248,7220847338065807797775501864902677),(249,1387141674136010772),(253,34156213156235533949059120),(254,12282306612),(255,105565331456053),(256,136352328237109),(257,15436030057),(259,103915527053364),(264,309519165813135867924619509791),(265,139102315061300),(266,614092011044941602134019964980),(269,10000318516),(271,12953509940),(272,120960708747316),(273,100613434974260),(277,120960373006388),(278,9334876741400823463988),(279,12952453172),(280,1835129),(281,7084410015748688412725),(282,1139543211305828473),(284,36573843258872979106553885),(285,130870721258093759498174490),(287,12952993832),(288,1031445275040858164),(290,702644564997996597),(291,9076897086833086128283),(293,135254830145734),(298,14765154356),(308,1085494519158989007),(309,19345063877848428137775132),(310,767589927672524290240012599351),(311,73752887657631685001904181),(312,77380587606848379209236637),(313,1031442525389774999),(314,1153060607929049303),(316,1085494519158644788),(317,1098999269451604020),(318,11363464594522804396052),(319,224851335888900),(320,9445872513349783945436),(323,10537312390),(325,8855464044823222714428),(326,1031445275578392782),(334,113945095885355379990126633),(338,105015642783903),(340,309516143055693821953406476320),(343,945823972746265074029241401375),(344,63145794036039534116643751904680615969),(349,257522660409538623984149602312),(351,20771641863224013919619664273029185565),(353,13134644787616005505101),(355,89464532510094128935411720),(362,7708048547674288149649196516188198),(363,1139543211977138364),(364,4169428086949677555753),(365,7708216907519667890909367100678188),(367,115154464458373869058433105),(368,309521583959927514208957612092),(370,1071983720276615337),(371,74357461301979076927676551),(372,33249297426074484062199849),(373,34155991790787105210671142),(375,1567320846489067548),(377,224306412503116),(380,36876296250373396387782697),(383,933444573054567718107344601165),(384,37781330218940160975093792),(385,14020088513050675093573),(386,9076811512392852275335),(389,1153045214564819104),(390,9445872502353861918877),(393,487335527061660918849003109038781385310214),(397,11437445230550093045801),(398,28715308972093318854197292),(400,1720443784716410942),(402,1153045214430617760),(403,68010194853064910488985750),(405,20771479603947184558610255912825495572),(406,93091900341310668878880788),(408,11437445226701668032534),(409,3984960646211910934569),(410,9445818456959176261792),(412,93091752515155400356765716),(414,2292167330180651074158434042773535),(416,765084727379687571499856134197),(417,93091568025197764837515309),(419,224306748031007),(420,136904298946775),(422,59485244981182859578384650066412912684),(423,59155777866239717244710829840044695620),(425,1080987069898653895),(428,1801492083522560018),(435,14765555860),(438,10603733055),(445,13245154096577637564447),(447,122060220711062),(458,93394131796240165501386805),(460,8191322758108935544991),(462,9445872513900143747292),(463,113945870729688861471391797),(473,123709890969806),(474,940931148534693700615275003949),(475,1153045214363123871),(476,139103321989303),(477,9445746396066401747101),(480,123709488029855),(483,139103322218702),(489,9445872513899338244253),(490,37783211921949166198325279),(494,1720442134777831503),(515,1013431975908974737),(517,9335137992517186986129),(526,1022576255403432186992226877477),(530,886458763938104537795170590758),(531,107602810183476545084489764),(537,1062977070777794724),(540,1071984270166614182),(548,1139547610292166804),(550,1139547610292166844),(554,1711436585125765173),(556,1121531563320582337),(562,563016481458937918),(566,933473892936810283072366239785),(575,131952670613609),(580,37783101318059662709833774),(599,3800484172986658979881),(600,1720513060794449982),(605,9335151512112028197038),(607,9445872502354197463197),(608,1139547611030364308),(609,125908510998661),(615,61146779985817827149719797685241200684),(622,28715419661567709145317420),(629,7932955736241568268447),(630,1153060608466002139),(643,1396180210076278806),(645,210013029818430),(647,12618018854463328534550),(649,3449189),(651,1153060609405583580),(653,15237519568823499931710),(659,140754468872411),(662,11437373169107428777991),(664,596757225156310956348273844374),(691,1396151622304153638),(695,14020088509750731038780),(696,124826203083700328024465463),(698,210013029621791),(704,436884901539864605),(705,13134545706772720951337),(711,37783433354935644281241632),(712,11363757328498919055401),(717,113945095885355379520225302),(719,3383607),(737,3481897),(738,111225344837137533896237097),(739,218254266122244),(741,222652312633348),(745,1098998169940377748),(746,3547445),(749,1396146124611772457),(751,206716307046501),(755,36574286156377731746750493),(756,85770296074293),(757,4612231013362907389981),(763,563016480854868028),(764,3547433),(765,309513120224685469469543284740),(766,126941712344346214680379418),(767,13208337187768711503919),(769,222105241501740),(770,224854020571180),(771,103669226418631032005124134),(773,125908846616709),(774,563016480854884414),(776,1076429038539309118),(777,257511175503508768520681955336),(782,3137895),(783,139103322169540),(784,4612231011163213062175),(785,8117513251718782230676),(790,139103322169477),(791,3547457),(792,1787978535861379090),(795,3318109),(796,217709342736460),(797,15532708012996233412658),(801,36574286156377731746758687),(802,3023159),(805,1134992872366907445),(808,192968183365676),(809,6247269378149671555080554283057156),(811,74357940935341591244529842),(812,3514721),(814,1711436585461653564),(815,9335137996365948010660),(816,125355600846953),(817,3416421),(818,37783101322570959992520752),(820,589388335077722505852585262766898217631748),(821,302206466937805720125092042900195741319176),(823,3449191),(824,3481959),(826,33853944789819433645621292),(829,1032479776160504647003449081901),(831,33854018585804027250196524),(834,4612194981816907989030),(835,3481969),(836,13577312605487772336169),(844,37783101295548812472483888),(845,15385147558008749203492),(852,309521886338902304169849667620),(856,3137893),(857,36574286156377732686512160),(878,968361341193601156),(879,36574286156377732552065055),(884,8597047495454515265576),(888,1080990367291875392),(889,74357424376962979915284614),(890,12953510008),(914,131956831232041),(917,4612122903329062166566),(918,210015110283326),(919,1720497661591085087),(920,1612350795918647366),(921,1720443783642275871),(922,3416445),(923,68009604521225754697244822),(925,86867928686625),(926,9445872513350387933409),(927,1396149973036736534),(928,9445818456959444811983),(929,9335174022963003924637),(930,3383679),(933,13208364209916567396422),(935,13208395738412560998470),(936,33854018585810625662386222),(939,140754200477928),(940,10921215642752396894246),(941,4295409704),(943,8053588008),(944,210015110414430),(945,210015110414398),(946,1720442134173589559),(947,1720443783441031223),(948,3468280652822214918176),(950,309521886228302928163606331430),(951,309520072064607569498224345126),(952,1396163716931960851),(953,12987512183940916576288),(955,3320765255823988736044),(959,136903963369620),(961,1720437186975481918),(962,16979828883),(965,3416373),(966,9445872508949924913213),(967,131956697145449),(970,7261635009754919340917610303512674),(971,1153060607592603709),(972,3449209),(973,136904097587398),(975,3383655),(977,210013029646387),(979,2941239),(980,4501428926438655279142),(981,1040453574142976132),(982,9076834034239615418574),(985,13208364209916567281702),(986,309521886338902304169849552916),(987,11806353092076122857501),(988,1711436585662906428),(989,1711436585998581820),(990,16710549556),(991,9664012297),(996,11363716799950899028004),(998,62871706505693199774892168),(999,35062649252999981638787113),(1001,13909408048058460839965),(1002,1153058410315186405),(1006,4612194981814492127285),(1007,7748821399743472791143216371433527),(1008,13909408048054568132653),(1009,3547447),(1012,1612345298226176038),(1013,36876296250373396186456102),(1016,1121528813736173783),(1017,134154512211989),(1018,309519165776170312837313724457),(1021,9445746393866707402911),(1023,31131979875570177766735876),(1025,135254830145686),(1026,14020088513050473570349),(1027,37783101313563761341874224),(1028,2250741493063529701382),(1029,134154848600212),(1030,9445818456959444705440),(1031,1720443782971269151),(1032,13208377720165559099433),(1033,9445872501802562715780),(1034,1720442135448969310),(1036,105565935476894),(1038,13171538285660035973180),(1039,1040455223410835663),(1040,36876406930837838443765801),(1041,118209782145156),(1043,108203030288100961429151785),(1045,4095641104608263618604),(1046,16711688244),(1047,11806425149670160670752),(1048,9445818456958974943392),(1049,13577312604388663361577),(1051,1153045214429585441),(1053,108202698242201285109932073),(1055,77380587498737247328641172),(1056,15089675365617135403014),(1057,1153045214429700129),(1059,57126209611331801958563872),(1064,111234310031324049505558573),(1065,1139536065151516876),(1067,1720437186975457367),(1069,14020088509750529458235),(1070,1711436585461653596),(1071,210014908588079),(1075,107598678076773038438522948),(1077,945814603091556729632995000364),(1079,14020088513049668231213),(1080,1441220604597854240),(1082,122060220710935),(1084,118207567093831),(1086,210014103363639),(1087,33853944789827131569438764),(1088,1085497268072390820),(1089,127008022913159),(1091,122060219670551),(1092,1099003667498041476),(1093,222657614962764),(1096,1153054010859167904),(1098,2324564503104732889116),(1101,943345372953688209717109497897),(1103,4058707070318423572511),(1104,130307430326404),(1105,14020088513050138124341),(1107,15101305038),(1108,1099002018231075012),(1109,309520072839564499570479824976),(1110,136903292125332),(1111,76473782561672966145056988),(1112,10920940901734180749329),(1113,115466288269738199998799927),(1115,9076834030390988685446),(1117,13577366650331427348521),(1122,135254360244374),(1125,563003284097769503),(1126,134155184300228),(1129,118210789040263),(1130,76171403532808471092543643),(1133,1396151622304153622),(1134,4612194980714980483113),(1135,136903963328645),(1136,1121518367435563140),(1137,228706539700328),(1138,37783101291024319976538153),(1139,1153060608667033757),(1142,1607818055877165076),(1143,1108003719927685270),(1144,1139547609352085652),(1146,134154513129620),(1150,1108007568553951367),(1151,136904097587335),(1152,37782732329121247551463465),(1153,9187577559523157352663),(1154,11474383777786751598630),(1157,9445872502354197823694),(1160,11363757332347545362452),(1162,11363739317949035880468),(1164,1441187618913443888),(1167,563016481257619518),(1168,1396151622304178198),(1169,13577312605488242237457),(1171,111225344864159681416273961),(1174,36574286196931572561330238),(1176,7932955736241568268438),(1178,139103322128580),(1179,123160269267102),(1180,3320765255824324354092),(1181,11474370266987869290534),(1183,14020088513049064284205),(1184,51509349549918677013035279974718914564),(1185,136904097587350),(1186,309521584107501446457467330589),(1187,11806208975238309601309),(1188,1121528813937500375),(1189,1693422187489140777),(1191,9335137996365679403184),(1192,139103322169492),(1193,1693419988130340967),(1194,1616859344019447902),(1195,3505273228957730586668),(1196,37783101291024319976538160),(1197,123709689569425),(1198,126113435359428612),(1199,11363757363134139375652),(1200,1139543212379906212),(1201,2031713),(1204,210014103412795),(1205,11806425149670295044137),(1206,14020088509751603486811),(1208,1108009217820975254),(1209,1720443784716410974),(1210,8117513251718782230661),(1211,11806479219254303899693),(1212,222105711403052),(1214,15237519568823500128294),(1216,11437445232199360487465),(1218,14020088509751603241019),(1219,1720442135247331383),(1220,15237519568273140015145),(1222,11363487112520941248532),(1223,36573843236356081890598931),(1224,108202919607636518030991401),(1226,106113677393950),(1229,9003096601389706879145),(1231,1108005919286091926),(1232,4612231016111686869054),(1233,131956831363177),(1234,4021822604766240948252),(1236,106115691372716),(1238,1720442135448633391),(1239,14094753691269427855407),(1241,37783101295548810861723686),(1242,16711688246),(1243,28715198291620080034103340),(1244,74357830281905344559308966),(1245,9335137992517052792977),(1247,13208765033582005379170),(1248,3579096234050057658412),(1252,1616854395545960510),(1254,34155954856764911877791785),(1256,85768417058849),(1258,8855477612801408032937),(1259,1396198901975277621),(1260,1139547611433074913),(1261,16980353230),(1262,1835095),(1263,16711606336),(1264,16710631478),(1267,13577312605488510992461),(1268,4169428084750654242847),(1269,125358352932996),(1270,11363716799951167463444),(1272,2031703),(1273,1157564208629350464),(1274,125908712800453),(1275,4612231017761222754396),(1277,8458398706495536010598005502025769),(1278,34155954856761063452778527),(1282,136904097628375),(1283,13208332683068834242601),(1284,1153045214363574432),(1285,1121520016367845533),(1291,136903627669652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5c116819d0469 0x1d3a116c38b0d9e 0x1a5435b89530cde 0xa14266851b0f06) (w 0xb3401d86d507ae 0x86c469888311fa 0x72c1ad856103c6 0x2544118403b89d2)) (q (w 0x1b3c116803b0397 0xe3437a403b8716 0x8d61dc822d8da2 0x1b3a009c0131015) (w 0x18341eb83e71006 0x85c10c86d90cc2 0x1b141428227044a 0x85e11a86db0546))) (q (q (w 0x258a10cc4770da5 0x9cc45442438002 0x1b3c1ad881f1006 0x11fc30683d707ce) (w 0x1b642af8551005a 0x120c308402d8002 0x266c24286c709f6 0xb42de81cf096e)) (q (w 0x105c36c82430da2 0x1eb2016c5510002 0x1b3c1a2856106b6 0x132c1eb83e709fe) (w 0x12dc235891f0c1a 0x1b6436a85bd039e 0x268c4d041cf844e 0x89c36c81cf0dae)))) (q (q (q (w 0x1b6c10b802d0daa 0x26a415186c5046a 0x8b414282a1053e 0xd6c1eb808e805b) (w 0x80c367860d0ac2 0x23e21d82850716 0x7f410a87590d8d 0x19fc049885f033e)) (q (w 0x17e43a281b10d86 0x924130824f04be 0xc7c34f8695073e 0x183448f856505c2) (w 0x15b436685370ac6 0xc1c23b887e833f 0x169445187b90ade 0x189431387450e6a))) (q (q (w 0x5bc0cd84db0566 0x73e12d856d0a6e 0x126c20f88810da5 0x32411d41138226) (w 0x44c45181a50d5e 0x14dc0ed895f0672 0x107c06740c984b6 0xad445187b905b6)) (q (w 0x1af435a862f0e6a 0x181418f86790b4a 0x15b429b80c90cfe 0xe5412d86d50dae) (w 0x1b1c17282188193 0x1abc31782b302ba 0x96c2b681131146 0xad420083b082bb))))) (q (q (q (q (w 0x1af435a862f0d36 0xbc418f864d0b4a 0x257c33f860505da 0x15b429b80c902ba) (w 0x132c12d86d50dae 0x109a064c395039e 0x1aac363851305ca 0xacc1da81b70302)) (q (w 0xc1c18f80e6834b 0x1a6c2d288a30ade 0x189431387450e6a 0xf141b382c1034a) (w 0x96c2b685370d86 0x1692073c6d10996 0x1d141d383af01a2 0x251c07a862507aa))) (q (q (w 0x34612d856d0a6e 0x7cc288808101cd 0x232c068815d03ea 0x3240bd82a50d8a) (w 0x1b5429b84cb039e 0x67c111839504b6 0xa1401686cd0dae 0x8f406e40c9811e)) (q (w 0x6ac17d82ab0736 0x13c20384fd065e 0x206435f80db06a2 0x3cc36680e101f2) (w 0x3461e080a6809f 0x204361804f0d8a 0x10040f980cf0da2 0x6bc24d81130746)))) (q (q (q (w 0xacc15a88a30f72 0x1af435a862f0e6a 0x96c1ca80c90b46 0x1b540cf845b0446) (w 0x15fc14286d7011e 0x15b401686cd0a6e 0x268c4ea847e809f 0xea4368408f8f1e)) (q (w 0x26144b680f70eee 0x6c24e885d0d86 0x1d44bb86cf0da6 0x1b5431787350716) (w 0x135434f8697073e 0x247c2b2831f099a 0x13c274808f0c1a 0xb43668537050a))) (q (q (w 0xb641188028037 0x2512027c7f30b15 0x10c30940758a6e 0xc4c3ff8028811f) (w 0x14440ed81dd0232 0xa623781f703e6 0x7aa064c28f073d 0x49c36340cf88f6)) (q (w 0x3763d3883a81b7 0x386234813b0421 0x11a44b9861d1321 0x13c48840e7899a) (w 0x13e29f878b0e6a 0x149a089c37b0fd1 0x6544d6412793e6 0x20141a6832082bb)))))) (q (q (q (q (q (w 0x1cd43cf874508aa 0xea41d286830d02 0x127420988ab09de 0x133419f856d0a7e) (w 0xea4455419f88ce 0x3c4ae41a58946 0x3d4362400f8056 0x1cec36841ab8d86)) (q (w 0x80e4e886d0839f 0x73c1c580f70d9d 0x3fe07f86d08423 0x5dc10180d10db1) (w 0xf2439b839881a3 0x14c0c880df0a3a 0x2410380bf0252 0x3c401981a70112))) (q (q (w 0x24c403f80c707e6 0x82029c0b103c6 0xc54187819300c6 0x2417d80df0252) (w 0x3040b4804d0112 0x3b402e803300be 0x24c403f80c701e2 0x882010c0b103c6)) (q (w 0xfdc1fc82fb079e 0x14c07f86bf0042 0x1b6405380f30036 0x1b6a010c0d102ee) (w 0x5dc36c80210076 0x1b6410881aa8043 0x20fa010c1770042 0xf4404b403387a2)))) (q (q (q (w 0xee2a688ad06ca 0x257a026c0ff0d7d 0x6c413d40538a7e 0x17e26c813e80bb) (w 0x19ea031c51f0259 0x1504045407f8a72 0x22e07a82388113 0x44a04bc19b032d)) (q (w 0x15b44d740a785a2 0x346281834e8183 0x7aa06fc1191281 0x125c363407b80f6) (w 0x3fe0e686c681db 0x1b1a089c1d30d8d 0x124c3634119892a 0x4b624686c68253))) (q (q (w 0x1b1a09fc2290d8d 0x7843634169844a 0x64e0ea86c68323 0x1b1a0cbc1c90d8d) (w 0x11c363419b838e 0x11602286c6808f 0x1b1a0d3c1fd0d8d 0x5243634147828e)) (q (w 0x52e0a586c68293 0x1b1a0a6c14d0d8d 0x59c3634125824a 0x9601286c682cf) (w 0x4ba0b6c16d0d8d 0x56411b412f82b2 0x7260ac8498838f 0xcaa0acc15903fd))))) (q (q (q (q (w 0xb1c3dd41cd88d2 0x36c21a41d384ca 0xe8206dc1290376 0x436a41d58af6) (w 0x3fc0cb817883c3 0x65e12d891081ff 0xbea0f1c0ed1291 0x16dc18588310692)) (q (w 0x16f4094850083fb 0x44e1a584b50226 0x7b203dc49d00f5 0x1334232897305fe) (w 0x1a543a286970e6a 0xdfa0f6c56d0aca 0x2641eb8509137e 0xa6c39f892d0b46))) (q (q (w 0x1d143cf869f0fc6 0x133429d85650d2a 0x80e1dc86ca83ff 0x14e412d81eb11c5) (w 0x24447041eb88f2 0x23d40f782dc840f 0x74122421185ea 0xe0c16680e6842b)) (q (w 0x156447f80af07ae 0xb3449d421786b6 0x61c02181c48443 0x12bc199801102c2) (w 0x4609d811b0f9e 0x10e1bf803501e1 0x146a078c0dd0635 0x5863a2878310f2)))) (q (q (q (w 0x58a0c3c0f3108d 0x272439841c58be2 0x23144a182cd07ae 0x56407642238ab2) (w 0x3643bf42258332 0x19e034806701aa 0xfec13880e3029d 0xb2c187831103de)) (q (w 0x23fc01d888911de 0x156400380030166 0x664248854706b6 0x22da001c5ab0a4e) (w 0x21c37e400786b6 0xc446240398072 0x4e00a80128063 0x71200ac02f0061))) (q (q (w 0x26ca017c46912fa 0x13341a0403188ce 0x1a612989ec8077 0x128c029884105e5) (w 0xc1c33a40538912 0xa4426c87628167 0x11a409d82ea81ab 0x1d842ff831c81b3)) (q (w 0x104c41585a30e96 0x47c21140e38ada 0x12a440e853f0952 0x26e20a7c53f04ca) (w 0x10920a5c12d0296 0x1e7c34f87e30276 0xfc43a041c58d2a 0xa7413681c48453))))))) (q (q (q (q (q (q (w 0x71634f87e30536 0x63400fc01f025d 0xedc41882fa825f 0xcd20c6c1070ff6) (w 0xbea116c8311412 0x220211ac3b707ea 0x1b4a092c125096e 0x166a006c6d5001a)) (q (w 0x8de169809f0282 0x133a101c2030db5 0x8e61d283a90b0a 0x18e4128898f0b8d) (w 0x11f436b423b8eee 0x7960f28656847b 0x216a121c1d90b21 0x96c354425184a6))) (q (q (w 0x245412480c484db 0x23d41b280810622 0x22062c54d079a 0xa2022c045008e) (w 0x1a419f88bb0472 0x1a605886c4808f 0x1a22058c33f0b89 0x6620d9c4d50366)) (q (w 0x9ce36c823981da 0xa3c13bc13f0d95 0x24dc36980af0446 0x9ee00086d5058a) (w 0xd4c35f81af00cd 0x21c02b81fb006a 0x9ec09f86cb051e 0xff436a84cd067e)))) (q (q (q (w 0x541eb835b0002 0x74436b80158ab2 0x1b641398a0500a2 0x119c36a40358746) (w 0x9cc01a86d700af 0x1a01ac6d90002 0x237c033c24503de 0x42ac835b0efe)) (q (w 0xe8c01a86d9010f 0x6be02786b4806b 0x4fc36581ef8eca 0xd6c502854707ae) (w 0x1b641d1856d04b6 0x160a01ac0350db6 0x14a0fdc11b11da 0xcfc34c4053827a))) (q (q (w 0x62209ec6d7037e 0x916362818987f2 0x1b540fd86d31196 0x1443bf82c10102) (w 0x1b64000825b140a 0x1b62139c0350746 0x2043bf427b83c2 0x62a141c6d90746)) (q (w 0xb3436980e90a1a 0x914156815911a6 0x6fc4f482c107ae 0x1443bf82870dae) (w 0x21a0c5c3a3140a 0xa0c0c582458746 0xd613d86d9006a 0x14a432f801f085d))))) (q (q (q (q (w 0xc112401f873a 0xff436d818b83a2 0xab413986d9006a 0x9ce2488198806b) (w 0x1b641d18035010d 0x1244259801e806b 0xb5a00fc5ab0a86 0x1c6c4a8822d01ae)) (q (w 0x2043c681fa8507 0x1dfc46f82c10596 0x5cc00f835b00a2 0xa0c2a185ab04e2) (w 0x150c1388173003e 0x3b4098401f8b56 0x436a85ab003e 0x3bc19488d2803f))) (q (q (w 0x4c40e484ed02b2 0x227c37241738002 0x6240df84cd039e 0xf5c2d6871b0e3e) (w 0x1443bf828702e6 0x436a82ad140a 0x106c03086d082e7 0x18438d417382e6)) (q (w 0x4644ec86d0839f 0x208c01c42718ab2 0x133404489790446 0x9c403081cf0e3e) (w 0xd6c3bf88df050e 0x5cc00086d50ab2 0x15fc1778637003e 0x7e06380350746)))) (q (q (q (w 0xe636887f10da5 0x116c08588b10d81 0x240c2db822d0b86 0x7ec0f9871d0c1e) (w 0xb0404080390236 0x4028877f0a8e 0x15b40f7403984b6 0xf5c481813f0dfa)) (q (w 0x96c1ad8a050a8e 0x1b5201cc03901da 0x96c36986d70092 0xfc41f689f507ae) (w 0x450280510da2 0xe636d80390db6 0x7e01a83a3003e 0xa3c2cf89d702c1))) (q (q (w 0x199419b8488806b 0x2392024c4cd100e 0x22636b86c50526 0x8b200fc01f0489) (w 0x254416b85b101ae 0x7e00f86d882e7 0xbea0e7c8190465 0x16c408b82750452)) (q (w 0x7be10a8368822f 0x76436980e903c1 0x16e409880ed0d96 0x2044ef86cd08b2) (w 0xe8c028877f0582 0x1d0a074c01f0ab2 0x16bc47381310856 0xe8c02880870d9a)))))) (q (q (q (q (q (w 0x1e5c3e741f3803e 0x1ba20fdc5410666 0x19bc34380ab008e 0x1adc35c85d50cc6) (w 0x116c40a86bd0d6a 0x4c41eb82c10102 0x15b450280510efe 0x1c2c38485bf0a7e)) (q (w 0x7c1d187050e1e 0x241419842158002 0x19bc34380468447 0x1af435b86b90baa) (w 0x1b5c234853f12e6 0x7cc00086d50db6 0x20450283d701d2 0x11e36883a30efe))) (q (q (w 0x34a0cfc19f0da5 0x3a40f98215008e 0x3a6132827c808f 0xb9a023c0470db1) (w 0xfc414641f38aba 0xb3c1f5421587da 0x8ce086822c8453 0x9c64ec811900c1)) (q (w 0x142122c2450db1 0x103c1dd82fb0612 0x16ec122810d064a 0x1b3402383a30db2) (w 0xf7c4fe401f803e 0xf0c10a8116808f 0x267c4ed80a4848b 0x6ca052c35b11de)))) (q (q (q (w 0x1eda0d9c5db0c8a 0x9d612c80350c4a 0x3ee07d83df0679 0x26e04f809b0b8d) (w 0x25e09b809702c5 0xd9204fc1190fa9 0x7441e88207002a 0x436b805711e2)) (q (w 0x561ad86d90a86 0x276c365806911dd 0x54361808704ea 0x15c36a855906b6) (w 0x3ec36c80010dae 0x1b5c19f823f0d9a 0x7c36c80010daa 0x1b6c04f819e802b))) (q (q (w 0x1b5436b80150b7e 0x1b642ac8001047e 0x244261401587fa 0x1e6c11083308123) (w 0x3bc05283f90132 0x4ec02384ed0d8a 0x89c2d786cb0262 0x1b5c26685590a8e)) (q (w 0x292077c0010daa 0x3ec36586c500d2 0x156407786cd01b2 0x151c36b80010daa) (w 0x1e52052c0010e4a 0x1a43cf8161050a 0x133405880fb0d02 0x104c2d786cd02b2))))) (q (q (q (q (w 0x2940e486d30ad2 0x436a87250ab2 0x2962a386d7067e 0x1c44580990445) (w 0x1b1414a82170c06 0x4ec02381b305d2 0x1b540d284cd0ab2 0x11e19f853f0002)) (q (w 0x96c09e89c112b1 0x1b2c11386cd037e 0x69445584a5008e 0xcfc00086d50e4a) (w 0x29436d853f0dae 0x1441e78210808f 0x11c00a40a585f6 0x9c200ac6d9003e))) (q (q (w 0x1032023c6d10ab2 0x5402340b192b6 0xb7c45540478db2 0x366266849d10ba) (w 0x1d1436282930641 0x1ee436586a50782 0x34c366825b0fba 0x14fc00086d50da2)) (q (w 0x1b6400f86d70db6 0x2382023c047002a 0x3be31683c3042a 0x3ee1f883b30429) (w 0x1abc08a85d50051 0x4e42c587b50cda 0x1b2a014c53f0ada 0x1abc41187e30662)))) (q (q (q (w 0x15b4040858b0986 0x1b6c13381cd0a7e 0xf0c04c82cd0d86 0x28144a1824b078a) (w 0x1b4436b855901f6 0x1b6a09bc0010daa 0x1b4c030854101b2 0x1b5c3688349026e)) (q (w 0x1c9400a801f0daa 0x5636c8001008e 0xbea023c0790011 0x49c1e6800d0212) (w 0x436986db03f6 0xd6c00a85b90ab2 0x42006c75f0db2 0x1f3c2b6825300be))) (q (q (w 0x784006853f0da6 0x1b64248845b09d2 0x1b62006c75f002a 0x16e4098800d136a) (w 0x3636686d9002a 0x1bc490806d032d 0x13c35786150baa 0x76414787b90282)) (q (w 0x14fc12d872b0ada 0x8e409f86db0d96 0x1b542a2841b06b6 0x463f886d10002) (w 0x267c47781890149 0x1b140348943118a 0x6640ac86db1196 0xab42ac800106b6)))))))) (q (q (q (q (q (q (q (w 0x1fc436885450922 0xb0c08040118022 0x484285865307ba 0x50435a85d50a26) (w 0x1abc355826d0c76 0xa3c39580bb009e 0x15b43dc814f03b2 0x4fc36d86cb04b6)) (q (w 0xdc41ad85470472 0x1b5423084130a82 0x78c36840618002 0x18600886d300c2) (w 0x1b60b983c3010d 0xe636c83c50071 0xc2c08069000d 0x40c582250d86))) (q (q (w 0x3415680150ab2 0x174a001c3fd0db2 0x1a4040899f11de 0x232c36587b50d8a) (w 0x1b6c12d89010ada 0x436a85590006 0x1b4c2a080610236 0x7c00a800d0022)) (q (w 0xe36c854706b6 0x192c1e083d50d89 0xe407981590db6 0x1b442db822d00da) (w 0x150403082ad0006 0x5400680110da6 0x1ea2001c01f0db2 0x2352003c0f10a12)))) (q (q (q (w 0x26942c4400d80fa 0x14c2008c56d0f72 0x4ec0034015829a 0x1e0ec82d108de) (w 0x7e200fc481104d 0x1b3a01cc1f51012 0x1b44030c0030712 0x2644281895480db)) (q (w 0x1dc406f83770072 0xa6414a820d0a5a 0x26244e689050c12 0x11a426681d90276) (w 0x1b6c01b82028073 0x2c2037c6cd006f 0x26541eb81c1076e 0x38401c87f50d8a))) (q (q (w 0xb442dd875f07fa 0x1b640f080030d9e 0xe6036806f0d96 0x21f42c483e50911) (w 0x1d14357897310ae 0x2ec0fb86090baa 0x15b426681d90a7e 0x21414a866880f3)) (q (w 0xc405d86730106 0x14fc2b6801f00f2 0x1d7c09d82d104ce 0x1b640f080030d9e) (w 0x1b403780390df2 0xe44ef86d88073 0x2f441940398dae 0x1be0df84cd10ae))))) (q (q (q (q (w 0x13ba03cc13f0db1 0x189434082b5106e 0x126c266828f0a36 0x1b2c005809f0a2e) (w 0x78423385ad0786 0x56203ec1e105a2 0x1b6436d807d055a 0x1f600186cf04b2)) (q (w 0x21e0f087dd0d95 0x1e7c3a289570245 0x163c31284a50946 0xa242b681bf105e) (w 0x1f2052c8e50522 0xe403686d9010e 0x1a1c4c6806e80fb 0x189c31587450f16))) (q (q (w 0xc94079882f0c4a 0x13b420d890b062e 0x13043ab80810392 0x9ec09f80570786) (w 0x96400086db0b5a 0x1b642ad80030d9e 0xebc4ab804880af 0xa601480e9074e)) (q (w 0x20cc493831900a5 0x1a1c09187b310ae 0x1a94356879f0e8a 0xa404180cd0f72) (w 0xec05282890522 0x14fc12c84cd11ca 0x1b3c0f082d1037e 0x1b6400087250006)))) (q (q (q (w 0x1b403e805700f2 0xa636186d70072 0x5b201cc9dd0d9d 0xee08c830d0336) (w 0x12606580d702ad 0xd5421680450075 0xc9420783d31416 0x52429085250a2e)) (q (w 0x113425f809f01ae 0x1e142d683cb0092 0x242a01dc4c1050e 0x113427680d7064a) (w 0x27640e485ad0796 0xec01b81590ab6 0x1b436d80010982 0x1b5201dc0290db2))) (q (q (w 0x1d7c13b80010fba 0x872022c03b0db2 0xbec4fa813300c6 0xbe1eb83ef005e) (w 0x256c17d803d0f99 0x16c0a880eb005e 0x40c1e280ad064e 0x122434089e6805f)) (q (w 0x1e7c0dc82951272 0x1fd401883e107ca 0x133407380bb003e 0x784168813b0ada) (w 0x7a018c9e1003f 0x4200fc0010e4a 0x1a0c1f083e50e6a 0x1afc07289230cca)))))) (q (q (q (q (q (w 0x23940448285005e 0xff429f80c7099a 0x237436981bf04b6 0x1b4c2ad860b0012) (w 0x151c03b83c50d96 0x1c94018801f11ba 0x11436781e10002 0x1b436c803b0006)) (q (w 0x8d200fc6d70052 0xd44082840d1122 0x8d440682fa8053 0x6ba017c891076e) (w 0xc63b3825b0ada 0xad201dc5b70e79 0x26ec079810506da 0x189c2f988b10d7e))) (q (q (w 0x924369811b031e 0xec140845b0196 0x1b6400f85b70786 0x1b4436d80370d9a) (w 0xe8c4218300806f 0x14fc147876f000e 0x1e09d825b03b2 0x203c35f80290d89)) (q (w 0x33c2f986b51162 0x15a424886d30236 0x1b54365846f0ab6 0x151c00186cf0002) (w 0x16dc4da86cd04b6 0xba014c6d9003e 0xf62dc86c5132a 0xa6c07886070a1d)))) (q (q (q (w 0xf4050813b07ce 0xb4423786d1136a 0x7c36680d30712 0x1b640f080030d9e) (w 0xee01d800a808b 0xc430a83751241 0x1b6c2b6825b009e 0x151c3ab85250076)) (q (w 0x1b2c02280030d9e 0x3b403685b7027e 0xa2018c6d9003e 0xc40228037000e) (w 0x16dc36780010daa 0x1b6400180610da2 0x1e1188003803e 0xcdc19d80170f05))) (q (q (w 0x11f40a9819502ba 0x8a200bc6950e8a 0xa3c4c3851b0ae6 0x27200fc4cd0e8a) (w 0xa61ad862d0f0a 0xa018c1f30011 0x1ac36d403783a6 0x25d43d540458406)) (q (w 0x1261f983c506b6 0x158431688230341 0x2404886c280a7 0x13c05780a904ce) (w 0x15b41ad85510086 0x1b1439788fc8087 0x4343118049050e 0xcb448a86c30492))))) (q (q (q (q (w 0x207c453855d0006 0x1d1434f85d506b6 0xa2a024c0450d2a 0xb042a886d303e2) (w 0x124040836706d2 0x207c45386d7008a 0x159434b866306b6 0x126001823d0a76)) (q (w 0x68425880c50595 0x1b6c04c89350c5a 0x1b34064828f11b6 0x15741ad81d90092) (w 0x1a7c2ea87e30daa 0x14ec2b286950e8a 0x1b6a024c003047a 0xa4c361839f0052))) (q (q (w 0xf04362875b0116 0x14ec2b280490d96 0x1c36a8003047a 0x13e001838b0d9e) (w 0xa1424e80430da5 0x41c022832102fe 0xd436286cd07e6 0x1a5c266843b03fe)) (q (w 0x14ec2b286950e8a 0x208c0b040358006 0x1b6c366862d0526 0xf0436281ed008a) (w 0x159434a80350d96 0xc36783fd0a76 0x1c1c5804f006b 0x10e36b8003047a)))) (q (q (q (w 0x154410a801d0059 0x1ec40f86d3114e 0x762ae86d706b6 0x1b34014808b0d85) (w 0x1a5c00e80450db6 0x1b2c1e086c50aca 0x1b3c01a80490daa 0x8f436b80430716)) (q (w 0x1e001853b000e 0x153413781cf03d1 0x5cc16b83c30c5a 0xd6c00385b100a6) (w 0x15e407f401d8782 0x22844f588af0a02 0x187c1e1862d048a 0x116c367854d0b62))) (q (q (w 0x99425487ba8053 0x2694128402d8006 0xd6001853b08aa 0xd2021c3c3022d) (w 0x94c2ba856f07d2 0x8ca01ac0030a76 0xcb436140498b7a 0x175411880450092)) (q (w 0x1b2c29d85650d3e 0x1c36786cd02d2 0x75417d404f8006 0x44c0bc800d042a) (w 0xd6c0928551114e 0x105c0a582310052 0xc027821904d2 0x1b3c36681690aba))))))) (q (q (q (q (q (q (w 0x802006c0070daa 0xc1568563040a 0x75c03489308053 0x6c0fb8293009f) (w 0xc29d825b073e 0x8c202bc69f0baa 0x53402b86db003a 0x14ec2b280290d96)) (q (w 0xc15686d50aba 0x27d412381d4803b 0x1544466821502f2 0x8c41ad88a7024a) (w 0x86413484170296 0x15740038003003a 0x3600686d50d9e 0x52c09583bd0975))) (q (q (w 0x4b413484170966 0x8ea00ec54d0aba 0xc1c2b783e90056 0x17ac310829b0b16) (w 0x26540e18267010a 0x124116856d0d86 0xe3411880450b7a 0x1a5c34a87e30e6a)) (q (w 0x3429d85650d3e 0x1b3c36681690d96 0xda2014c003000e 0x8c41ad8551114e) (w 0xa4015c21904d2 0x1b3c36a80070006 0xca014c00d0102 0x98c0c186c30582)))) (q (q (q (w 0x74369811f0f92 0x175433186db0b66 0x159434f86970fc2 0x1c0b486cb0a76) (w 0x1b34014802b0006 0xc36786d5000e 0x1b3a00ec00d0102 0xc00680810396)) (q (w 0x1d8403883588053 0x10e40fa84cb083a 0x53433a84eb03ae 0x1b2c18381710d8a) (w 0x17dc14282930512 0xe7c06488a30182 0xa436d856d04b6 0x1c36a812d09d2))) (q (q (w 0x1a7c2ea862f001a 0x1a543a286970e6a 0x74367853b0aca 0xd0c48c40298006) (w 0xce12b80030a76 0x4b436280690029 0xf5c20586da802b 0x1afc0fa87a3073e)) (q (w 0x1b0c36880f902fa 0x22c01386df0566 0xcc36580150526 0x1d14014817b04ae) (w 0x1a7c34a862f0baa 0x1b54003853b0aca 0xac001801d0d9e 0xc367800d0102))))) (q (q (q (q (w 0xc1c586d5000e 0x560228230801b 0x9e366801d8006 0x8dc310827f068d) (w 0x20c362858b060e 0x99c19680850bd6 0x1242de86c3031a 0x1a5c2ea87350462)) (q (w 0x1c29d85650d3e 0x15b4366800d08d6 0x1d6c00186cf004e 0x214c25880c4804f) (w 0xd6c1478003048a 0x1d142ea80070462 0x1b3c49080990d2a 0x14ec2b2869f0fc6))) (q (q (w 0x9c001800d08d6 0x5cc31680668053 0xc015c23112a2 0x1b6c006843b000e) (w 0x1b6c01486cb0ac2 0x3c3e440298d9e 0xa3c490804b032e 0x3e12d80030a76)) (q (w 0x21ac3bb83ff10e1 0x12e2b683dd074a 0xa4c0458035055d 0x1a543a283c10d8a) (w 0x228c12d85f7060e 0x159434b87350ada 0xd636880030a76 0xc1c00786cb0096)))) (q (q (q (w 0x15b412d85f71146 0x1cd43a2802901aa 0x1a5431787e30baa 0x9c2b2869f0d2e) (w 0x1b3c006846b0a76 0xac00340298006 0xcc36585610876 0x1a7c31780290baa)) (q (w 0x34235853b0aca 0x12e3678003004e 0x59c05f81890865 0x33427586c3028e) (w 0x4a4362806901e6 0x1b4c0eb82930572 0x6c1da849b0302 0x50c0c2802d0046))) (q (q (w 0x12c36d856d0bee 0x175439a80330d96 0x159434f86970c5e 0xa40bd802704ae) (w 0x11ac003853b0d9e 0xc1c58003001a 0x5600a86cc801b 0x152c0f383c7025d)) (q (w 0x105c24289610966 0x2542011c5b104d2 0x8c36983c313f6 0x159434b80070b62) (w 0xc00684830a76 0xc36d80238462 0xa61c68002804f 0x229c0f782151005)))))) (q (q (q (q (q (w 0x1c1ad80490aa2 0x1242f480ce805b 0x14ec2b28697000e 0xce001800d0906) (w 0xb6019802d0da5 0x17dc06082890165 0x96c17088a303d6 0xd6c40f802d0d9a)) (q (w 0x9c2b680290da2 0x1c27486d50aba 0x1a5c39a869f0c5e 0x14ec2b286950e8a) (w 0x9e001800d0906 0x260436585610055 0x1c36d801d0d9a 0x14ec2b2869f0fc6))) (q (q (w 0x10ec001800d0906 0x17f200ec6cf004e 0x19d40ed8297016e 0x1efc2c58307012e) (w 0x265408782670bd6 0x124019822d0d86 0x1e6400384e90b7a 0x1a5c39a869f0bf2)) (q (w 0x159434a87450f3e 0x9c00684830a76 0x1b2a003c0030ada 0x1c366800f006a) (w 0x9c00e838d0462 0x1cd434f85d50fc6 0x14ec36785650d2e 0x1e001800d0906)))) (q (q (q (w 0x1b6c00180230d9d 0xa4c099804e801f 0xacc0af81f5050a 0x26040db82570d96) (w 0x17542fc87e30c5e 0x14ec36785650d3e 0x1c08a80030906 0x3c36a8015001a)) (q (w 0x135c3b0400f8006 0x1b141a385fb028a 0x9fc27584ab0bde 0x24fc2c4801b0b96) (w 0x1b2c0eb81dd0266 0x15b4132803f0082 0xdc121859105aa 0x1c0b7800f01d2))) (q (q (w 0x17e42ea87350e8a 0x159434f86970d2a 0x34241853b0d9e 0xe001838b0006) (w 0x253c1f981930221 0x16c40218173045a 0xd6c22d878f10a6 0xc0c2538866800f)) (q (w 0x3e0018176801b 0x27d40bc800303c9 0x9e4134814b01b6 0xc0dd855d082e) (w 0x6e0018190802b 0xe2c36782450461 0x30c04c8160803b 0x8e266828f0d2a))))) (q (q (q (q (w 0x19bc2838887087d 0x141435e86b70fc6 0x133401185651166 0xa3c182855d0daa) (w 0x86c36682c5042a 0x72c03589350786 0xe2c367835b0462 0x8f4011c0030dae)) (q (w 0x1b2a00ec6db003a 0x76001801d034e 0xc2013c003034d 0xa61ad82c90312) (w 0x14c12280230d95 0x120c36d838d0da2 0x761c586cf003a 0x1b64011c0030049))) (q (q (w 0x130a016c01d0057 0x133405c4031812a 0x1b544e887bd051e 0x2542019c0030002) (w 0x1b5c01986d101de 0x1b64366821304e6 0xb436d835b003a 0x7436c402d8006)) (q (w 0xc016882d003b 0x11240ce844c805b 0x1b6c00e80390006 0x1d415f401d805a) (w 0x1b5423580f70d86 0x7400a86d90da2 0x1f7a00ac0030d9e 0x98431787350e8a)))) (q (q (q (w 0x1b0c34f86970d2a 0x1b5c11e80f70aca 0xa3c4b180150da2 0x1b3c36c85370d9a) (w 0x27c400d8003003a 0x98407e82a8802b 0xce26682f8805b 0x1b0c236826105c1)) (q (w 0xf5c1c686d101ee 0x13a424185650c1a 0x1b3c147801d0a6e 0x222c36840358006) (w 0xac4361860301ee 0x25ac15b8261049e 0x18bc39a8687076a 0x1a7c34b869d09aa))) (q (q (w 0x252c0df860d123e 0x1b3c01a86d70906 0xa3c00e85370ada 0x1b64366838b0006) (w 0x229c1204035802a 0x1b542ae826911fa 0x1b1431083d7038a 0x159411885bd031a)) (q (w 0xd6c00e85370906 0x83201bc0030d9e 0xf5c166851110ea 0x13344c489910882) (w 0x1e7c34f87e30276 0x2d201cc94b0d2a 0x95440188fd0052 0x207c45388cd042a))))))))) (q (q (q (q (q (q (w 0x1b542ae838d0da2 0xdc36b84830072 0x740dd86cf06b6 0x1b641c58003040a) (w 0xc200ac015006a 0x5ac07d40298006 0xeb401640319006 0x15844118030805b)) (q (w 0x1b3c11880290d96 0x5636c838b002a 0xf5c36288ff008d 0xc62ac872d0e66) (w 0x144446282cd1075 0x19bc10782090132 0xc435e86b70fc6 0x1b54147813b08de))) (q (q (w 0xc2ac80010f7a 0x156422c86cc8063 0x85c36e86f2806b 0x13343f5829b0d8a) (w 0x15641ad80010ada 0x1b5c0f0813b08de 0xa400e86cb006a 0x1b4201ac0150046)) (q (w 0xa400e87f10062 0x1b5a014c0150046 0x1c9436586d50066 0x742b680290063) (w 0xd400a80230002 0x9400a40298d9e 0xf1402e40258006 0x1efc15d40338006)))) (q (q (q (w 0xbc07981050d7e 0x1b0c13080590d8a 0x1b54292846f0066 0xe2436885b70eae) (w 0x7401280290002 0xc2014c0150922 0x15b401280150002 0x543de8029003a)) (q (w 0x20b4366401d8006 0x5dc00e8003002a 0x20b200ac003002a 0xc10f401d8006) (w 0xa60018092804b 0x672017c0030119 0xc04a40318006 0xd600181a88067))) (q (q (w 0x6c201bc0030359 0xc3de40398006 0x1060018212807f 0x8ba021c0030455) (w 0xc13540478006 0x12e00180f68093 0x172027c0031129 0xc01040538006)) (q (w 0x8607c808e8007 0x1b3202ac09b00a9 0x1c9a02bc6d9003a 0x1b4202cc709003a) (w 0xcc004405b92c6 0xd1c3b24009805e 0xce011805a805f 0xd41ad80291111))))) (q (q (q (q (w 0xb4365405d802a 0x1b3436d86d50d86 0x23c35f402d8002 0x118c147813b009a) (w 0x1b5436b86cb00ca 0x400286cd0da6 0x23bc00a803300b6 0x59400780130032)) (q (w 0x104029805d142e 0xd6c2ac80350052 0xb2002c01500b6 0x4e02d8033001e) (w 0x14446f80311025 0x541ad803506d2 0xb8c3b9879a8033 0x19c432c883b059a))) (q (q (w 0x26410786190c36 0x641d189db11de 0x4ec4e8841308c6 0x1b4c36a85ab051e) (w 0x436b803f0d9a 0x4c00a835b0ab2 0x7402d8033000a 0x374107400580b6)) (q (w 0xe041be8099059a 0x1436840138276 0x1b4c16c86d4800b 0x400cc0150d9a) (w 0xcc0028029807e 0x1602d801d00b6 0x208434281b9009d 0x19742b684630276)))) (q (q (q (w 0x14f4266849d1136 0xe2400286ce805b 0xc416b40058da2 0x54369403392a2) (w 0x10607986b2807f 0xb5c1168007030d 0x5415685b10d9e 0x92423c8040800f)) (q (w 0x1b3c16b8007045a 0x1e29c86d70b62 0x3622f85390019 0xf8c1a381750021) (w 0x183400283fd00ea 0x462b286970e6a 0x1b0c020c04b0d9d 0x3400882bf009b))) (q (q (w 0x1a5c26b86630e6a 0x117c02f8565123e 0xa3c29c800507fa 0x86403a40118ada) (w 0xb82027c0150d86 0x10436182610432 0xa3c00386db0022 0x1e00a8005007e)) (q (w 0x1b6c36b80330d9d 0x1b14149804e8023 0x1b3c002804b0782 0x1400380110d96) (w 0x460198004800f 0x1afc3df81bd0cd5 0x116c1f981fd020a 0x1b5409d80351206)))))) (q (q (q (q (q (w 0x8c00786cb0002 0x42c41881548067 0xf5c009404186a2 0x6ac130876906b6) (w 0x8435f80410d86 0xcc36280110db6 0x1b2c209813b051e 0x3c01186d508b6)) (q (w 0x401a85591206 0x1b3c36b86d90b6e 0x1e01f8005000e 0x15c410580730c61) (w 0x1fc071863903be 0xfa42b68413001a 0x1f8c14d860d07c6 0x1a5c39a86630d3e))) (q (q (w 0x159434a87450f3e 0x47402a400d8a72 0x18e40b7813510be 0x4614d803f0ea2) (w 0xebc009c04b0d85 0x14e400284a713ee 0xf8c00680108043 0xa6c310891f07d2)) (q (w 0x1a7c2fc87e30ada 0x14e42b286950e8a 0x11400d84790042 0x1c36780050d9a) (w 0x2654116400d807e 0x16f436783fd001a 0x1400386cd0dae 0x15c00386cd008e)))) (q (q (q (w 0x28c0214007800e 0x7cc3d5881f0012 0x261ad803907e6 0x3636c838b000d) (w 0x3544db40118046 0xb0c1da85670ece 0x1cd435c856d0a7a 0x1b6c31787e30cc6)) (q (w 0xec339866d0ce2 0x104c503813b051e 0xfc23d86d50d96 0x34000800706e2) (w 0x1b32019c011000a 0xfc1fe80a7007a 0x78409d8005000e 0xcc3658011001a))) (q (q (w 0x1c007800c800f 0x3601880ca800f 0x12003c0070dad 0x540054011809a) (w 0x34417e802e8017 0x18b430f82c10596 0x5401b80050786 0x6d433187450c0a)) (q (w 0x1a54124825d049a 0x177c36f85e70d2e 0x1b4c36c84710a72 0x3d400380050016) (w 0x1b6c00886cb002a 0x7a017c6c50023 0x214400b89690ca2 0x141fe84cd125a))))) (q (q (q (q (w 0x1d1434b8663051e 0x159434e86870d2a 0x5e00384710a72 0x1b6400b80090da9) (w 0x1b6c002800b0da6 0x1b2c00a802f0022 0x93c12f84dc8013 0x8430684d509a6)) (q (w 0x11c44fb817f0286 0x1b4c36c8539093a 0x24365828f0d9e 0x1b12004c015000e) (w 0x6fc321806912e2 0x158429c8471004e 0x1436786d30db2 0x540048003000e))) (q (q (w 0x1b2c00c80228007 0xc0008007055a 0x2aa001c003001e 0x1ac36640098d62) (w 0x1b32005c6db000a 0x1b6c00586cb0772 0x4a005c003000a 0x11c42b280050fa6)) (q (w 0x2c01f80070a6e 0x1c8c00e87068023 0x244b94013802a 0x281446683d70582) (w 0x3641d18035000e 0x1c3400080590de2 0xc009853d09d2 0x2c008801b000e)))) (q (q (q (w 0xebc0d189388013 0x21bc02480178d02 0x1a144b6879f10ba 0x17c44d82950eda) (w 0x208409d815b1022 0x1be40008059099a 0x127429e856d0e1a 0x4e003801308ea)) (q (w 0x1e7c42e886f002d 0xb444d868512da 0x208409d815b1022 0x127429e856d099a) (w 0x1b6200bc00708ea 0x440048013003a 0x1b32004c00b0006 0x1b3c0018009004a))) (q (q (w 0x2601580038716 0x1b62005c029000d 0xab400580118006 0x16b4006400b8012) (w 0x1c27481c70982 0x1b6c0358015000a 0x1c22002c009000a 0x240058707002e)) (q (w 0x540088001000a 0x1be2000c011003a 0x2c00086ff003a 0x3c00840018006) (w 0x2 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h28 h44 h59 h63 h64 h76 h92 h100 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u36 := (R (R (R Z3928 u12 12) u76 76) u100 100)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u92 Z1328 92),(R u44 Z2448 44),Z3522⟩,⟨Z459,Z1547,(R u36 Z2666 36),Z3826⟩,⟨Z805,(R u37 Z1908 37),Z2911,Z4063⟩,⟨(R u21 Z1080 21),(R Z2219 u108 108),Z3166,(R u21 Z1080 21)⟩⟩,⟨⟨Z87,(R u92 Z1422 92),Z2562,Z3596⟩,⟨Z531,Z1584,Z2766,Z3866⟩,⟨Z903,(R u37 Z1974 37),(R u121 Z2935 121),Z4139⟩,⟨(R u21 Z1144 21),Z2325,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1487 85),(R Z2616 u59 59),Z3701⟩,⟨Z648,Z1712,Z2798,Z3911⟩,⟨Z956,(R u36 Z2029 36),(R u57 Z2955 57),Z956⟩,⟨Z1201,(R u106 Z2366 106),Z3317,Z1201⟩⟩,⟨⟨(R Z352 u69 69),Z1516,(R u36 Z2650 36),Z3775⟩,⟨Z724,(R u36 Z1822 36),Z2839,Z3965⟩,⟨(R Z1013 u28 28),(R u121 Z2102 121),(R u121 Z3041 121),(R Z1013 u28 28)⟩,⟨(R u57 Z1251 57),(R u63 Z2394 63),Z3425,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1363 u28 28) u59 59),(R Z2484 u108 108),Z3563⟩,⟨Z491,(R u63 Z1557 63),Z2677,Z3830⟩,⟨Z817,(R u101 Z1932 101),(R u57 Z2923 57),Z4072⟩,⟨(R u85 Z1104 85),(R u44 (R u36 Z2228 36) 44),(R Z3180 u64 64),(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z100 1),(R u92 Z1429 92),Z2567,Z3616⟩,⟨Z551,(R Z1601 u127 127),Z2771,Z3875⟩,⟨Z926,(R u101 Z1995 101),(R u121 Z2939 121),Z4162⟩,⟨(R u85 Z1168 85),Z2343,(R u63 (R Z3237 u59 59) 63),(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1500,Z2630,Z3742⟩,⟨Z672,(R u106 Z1758 106),(R Z2804 u117 117),(R (R Z3923 u12 12) u76 76)⟩,⟨Z968,Z2047,(R u121 Z2976 121),Z968⟩,⟨Z1215,Z2370,Z3322,Z1215⟩⟩,⟨⟨Z404,Z1520,Z2654,Z3783⟩,⟨Z759,(R u44 (R u36 Z1836 36) 44),Z2859,Z4019⟩,⟨(R u92 Z1020 92),(R (R u106 Z2166 106) u108 108),(R Z3099 u108 108),(R u92 Z1020 92)⟩,⟨(R u121 Z1274 121),(R u63 Z2402 63),Z3491,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1367 u59 59),Z2488,Z3570⟩,⟨(R u106 Z503 106),(R u63 Z1562 63),Z2684,Z3841⟩,⟨(R Z824 u76 76),(R u101 Z1937 101),(R u57 Z2927 57),Z4124⟩,⟨(R u85 Z1111 85),(R u37 Z2287 37),Z3192,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1438 92),Z2589,Z3620⟩,⟨Z557,Z1620,(R Z2778 u53 53),Z3880⟩,⟨(R Z932 u81 81),(R u101 Z1999 101),(R u121 Z2943 121),(R Z932 u81 81)⟩,⟨Z1187,(R Z2351 u42 42),Z3304,Z1187⟩⟩,⟨⟨Z289,Z1506,Z2642,Z3754⟩,⟨Z690,(R u36 Z1773 36),Z2813,(R (R Z3931 u12 12) u76 76)⟩,⟨Z980,Z2057,(R u121 (R u106 Z2980 106) 121),Z980⟩,⟨Z1224,(R u106 Z2374 106),Z3331,Z1224⟩⟩,⟨⟨(R u1 Z415 1),Z1536,Z2658,Z3789⟩,⟨Z775,(R u37 Z1879 37),(R Z2881 u64 64),Z4030⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2170,(R u57 Z3112 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1305,Z2413,Z3508,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1374 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3577⟩,⟨Z512,(R u63 Z1571 63),(R Z2696 u100 100),Z3860⟩,⟨Z897,(R u37 Z1960 37),(R u121 Z2931 121),Z4131⟩,⟨(R u21 Z1131 21),(R u101 Z2316 101),Z3207,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),Z2593,Z3665⟩,⟨Z622,(R (R Z1632 u28 28) u64 64),Z2793,Z3884⟩,⟨Z944,(R u36 Z2022 36),(R u57 Z2948 57),Z944⟩,⟨Z1195,Z2358,Z3308,Z1195⟩⟩,⟨⟨(R Z323 u5 5),Z1512,Z2646,Z3762⟩,⟨Z712,Z1811,(R u63 Z2824 63),(R (R Z3937 u12 12) u76 76)⟩,⟨Z989,(R (R Z2086 u33 33) u42 42),(R u121 Z3028 121),Z989⟩,⟨(R u57 Z1239 57),(R u63 Z2385 63),Z3385,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z440 65),Z1543,Z2662,Z3817⟩,⟨Z785,(R u101 Z1895 101),Z2898,Z4050⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2183,(R u121 Z3138 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1312 u28 28),Z2426,Z3515,(R Z1312 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1339,(R Z2459 u64 64),Z3524⟩,⟨Z465,Z1548,(R u36 Z2667 36),Z3827⟩,⟨Z807,(R u37 Z1910 37),(R u57 Z2915 57),Z4069⟩,⟨(R u21 Z1081 21),(R Z2220 u108 108),Z3175,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1424 92),Z2563,Z3598⟩,⟨Z532,Z1585,Z2767,Z3868⟩,⟨(R Z906 u17 17),(R u101 Z1985 101),(R u121 Z2936 121),Z4145⟩,⟨(R u21 Z1145 21),Z2329,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u21 Z1145 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1488 85),(R Z2618 u59 59),Z3703⟩,⟨(R Z665 u69 69),(R u36 Z1724 36),Z2799,(R (R Z3918 u12 12) u76 76)⟩,⟨(R Z959 u17 17),(R u36 Z2030 36),(R u121 Z2973 121),(R Z959 u17 17)⟩,⟨Z1202,(R u106 Z2367 106),Z3318,Z1202⟩⟩,⟨⟨Z385,Z1517,Z2651,Z3776⟩,⟨Z747,(R u44 (R u36 Z1823 36) 44),Z2842,Z3966⟩,⟨(R Z1014 u28 28),(R u121 Z2106 121),Z3052,(R Z1014 u28 28)⟩,⟨(R u121 Z1265 121),(R u63 Z2398 63),Z3441,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1364 u28 28) u59 59),Z2485,Z3564⟩,⟨(R u106 Z492 106),Z1558,Z2678,Z3832⟩,⟨Z818,(R u101 Z1933 101),(R u57 Z2924 57),Z4075⟩,⟨(R u85 Z1107 85),(R u44 (R u36 Z2231 36) 44),(R Z3181 u64 64),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1431 92),Z2579,Z3617⟩,⟨Z554,(R Z1603 u127 127),Z2773,Z3876⟩,⟨Z927,(R u101 Z1996 101),(R u121 Z2940 121),Z927⟩,⟨(R u85 Z1170 85),Z2344,Z3301,(R u85 Z1170 85)⟩⟩,⟨⟨Z284,Z1501,Z2636,Z3747⟩,⟨Z678,(R (R Z1761 u97 97) u100 100),Z2806,(R (R Z3924 u12 12) u76 76)⟩,⟨Z969,Z2051,(R u121 Z2977 121),Z969⟩,⟨Z1217,Z2371,Z3325,Z1217⟩⟩,⟨⟨Z405,Z1521,(R u36 Z2655 36),Z3784⟩,⟨Z772,(R u36 Z1841 36),Z2863,Z4024⟩,⟨(R u92 Z1023 92),(R (R u106 Z2167 106) u108 108),Z3105,(R u92 Z1023 92)⟩,⟨(R u121 Z1277 121),Z2404,Z3495,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 Z1369 92),(R u57 Z2490 57),Z3572⟩,⟨(R u106 Z504 106),(R u63 Z1563 63),Z2686,Z3854⟩,⟨Z883,(R u101 Z1938 101),(R u57 Z2928 57),Z4125⟩,⟨Z1128,(R u101 Z2304 101),Z3194,Z1128⟩⟩,⟨⟨(R u65 Z126 65),(R u92 (R Z1441 u76 76) 92),Z2590,Z3653⟩,⟨Z558,(R (R Z1628 u28 28) u64 64),Z2790,Z3881⟩,⟨Z936,(R u101 Z2000 101),(R u121 Z2944 121),Z936⟩,⟨Z1189,(R Z2352 u42 42),Z3305,Z1189⟩⟩,⟨⟨Z290,Z1507,Z2643,Z3756⟩,⟨Z698,(R u36 Z1775 36),(R u63 Z2814 63),(R (R Z3932 u12 12) u76 76)⟩,⟨Z981,(R Z2058 u100 100),(R u121 Z2981 121),Z981⟩,⟨Z1226,Z2375,Z3333,Z1226⟩⟩,⟨⟨(R u1 Z421 1),Z1539,(R u36 Z2659 36),Z3792⟩,⟨Z777,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2884 u64 64),Z4031⟩,⟨(R u85 Z1060 85),(R u44 Z2175 44),(R u63 (R u57 Z3117 57) 63),(R u85 Z1060 85)⟩,⟨(R Z1309 u28 28),Z2415,Z3509,(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u92 Z1375 92),Z2541,Z3578⟩,⟨Z524,(R u63 Z1572 63),Z2753,Z3861⟩,⟨Z898,(R u37 Z1961 37),(R u121 Z2932 121),Z4133⟩,⟨(R u21 Z1133 21),(R u101 Z2317 101),Z3208,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1470,Z2594,Z3666⟩,⟨(R Z643 u5 5),(R u92 Z1643 92),Z2794,Z3885⟩,⟨Z945,(R u36 Z2023 36),(R u57 Z2950 57),Z945⟩,⟨Z1197,Z2359,Z3309,Z1197⟩⟩,⟨⟨Z331,Z1513,Z2647,Z3763⟩,⟨Z719,(R (R Z1813 u97 97) u100 100),(R u63 Z2826 63),(R (R Z3938 u12 12) u76 76)⟩,⟨Z990,(R u121 (R u106 Z2093 106) 121),(R u121 Z3029 121),Z990⟩,⟨(R u57 Z1242 57),(R u63 Z2388 63),Z3412,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z446 65),Z1544,(R u36 Z2663 36),Z3820⟩,⟨Z787,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2907,Z4055⟩,⟨Z1076,(R Z2196 u59 59),(R u121 Z3150 121),Z1076⟩,⟨(R Z1314 u28 28),(R Z2432 u127 127),Z3517,(R Z1314 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1341,(R Z2482 u108 108),Z3525⟩,⟨Z476,Z1553,Z2674,Z3828⟩,⟨Z812,(R u37 Z1911 37),(R u57 Z2916 57),Z4070⟩,⟨(R u21 Z1083 21),(R Z2221 u108 108),Z3178,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u92 Z1425 92),Z2565,Z3614⟩,⟨(R Z534 u12 12),Z1591,Z2768,Z3873⟩,⟨Z922,(R u101 Z1986 101),(R u121 Z2937 121),Z4150⟩,⟨(R u85 Z1156 85),Z2332,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u85 Z1156 85)⟩⟩,⟨⟨Z173,(R u85 Z1490 85),(R Z2619 u59 59),Z3721⟩,⟨(R Z668 u69 69),(R u106 Z1755 106),(R Z2802 u117 117),(R (R Z3919 u12 12) u76 76)⟩,⟨(R Z962 u17 17),Z2045,(R u121 Z2974 121),(R Z962 u17 17)⟩,⟨Z1206,(R u106 Z2368 106),Z3319,Z1206⟩⟩,⟨⟨Z401,Z1518,Z2652,Z3778⟩,⟨Z748,(R u44 (R u36 Z1829 36) 44),Z2851,Z3972⟩,⟨(R Z1015 u28 28),(R (R u106 Z2164 106) u108 108),(R (R (R Z3074 u28 28) u59 59) u64 64),(R Z1015 u28 28)⟩,⟨(R u121 Z1268 121),(R u63 Z2399 63),Z3445,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1365 u28 28) u59 59),(R Z2486 u108 108),Z3566⟩,⟨(R u106 Z495 106),Z1559,Z2680,Z3833⟩,⟨Z819,(R u101 Z1934 101),(R u57 Z2925 57),Z4076⟩,⟨(R u85 Z1108 85),(R u44 (R u36 Z2240 36) 44),Z3186,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1433 92),Z2586,Z3618⟩,⟨Z555,Z1606,(R Z2776 u53 53),Z3877⟩,⟨Z929,(R u101 Z1997 101),(R u121 Z2941 121),Z929⟩,⟨(R u85 Z1171 85),Z2345,Z3302,(R u85 Z1171 85)⟩⟩,⟨⟨Z287,Z1503,Z2639,Z3749⟩,⟨Z684,Z1765,(R u63 Z2811 63),(R (R Z3925 u12 12) u76 76)⟩,⟨Z971,Z2052,(R u121 (R u106 Z2978 106) 121),Z971⟩,⟨Z1221,(R u106 Z2372 106),Z3327,Z1221⟩⟩,⟨⟨(R u1 Z408 1),Z1530,Z2656,Z3786⟩,⟨Z773,(R u37 Z1873 37),Z2866,Z4026⟩,⟨Z1038,(R u106 Z2168 106),(R u63 (R u57 Z3106 57) 63),Z1038⟩,⟨(R Z1282 u81 81),Z2409,Z3500,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u92 Z1370 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3574⟩,⟨(R u106 Z505 106),(R u63 Z1566 63),Z2688,Z3858⟩,⟨Z894,(R u101 Z1939 101),(R (R u57 Z2929 57) u59 59),Z4129⟩,⟨Z1129,(R u101 Z2310 101),Z3198,Z1129⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R Z1443 u76 76) 92),Z2591,Z3661⟩,⟨(R Z559 u76 76),(R (R Z1629 u28 28) u64 64),Z2791,Z3882⟩,⟨Z941,Z2011,(R u121 Z2945 121),Z941⟩,⟨Z1191,(R Z2355 u42 42),Z3306,Z1191⟩⟩,⟨⟨(R Z296 u69 69),Z1510,Z2644,Z3758⟩,⟨Z708,Z1808,(R u63 Z2815 63),(R (R Z3933 u12 12) u76 76)⟩,⟨Z982,(R Z2060 u100 100),(R u121 (R u106 Z2982 106) 121),Z982⟩,⟨Z1227,Z2379,Z3339,Z1227⟩⟩,⟨⟨(R u65 Z434 65),Z1541,Z2660,Z3810⟩,⟨Z780,(R u101 Z1889 101),(R Z2885 u64 64),Z4035⟩,⟨(R u85 Z1062 85),(R u44 Z2177 44),(R u63 (R u57 Z3118 57) 63),(R u85 Z1062 85)⟩,⟨(R Z1310 u28 28),Z2417,Z3510,(R Z1310 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1393,Z2548,Z3579⟩,⟨Z528,(R u63 Z1573 63),Z2764,Z3862⟩,⟨Z899,(R u37 Z1969 37),(R u121 Z2933 121),Z4134⟩,⟨(R u21 Z1140 21),(R u101 Z2320 101),Z3209,(R u21 Z1140 21)⟩⟩,⟨⟨Z141,(R u85 Z1475 85),Z2613,Z3668⟩,⟨Z645,(R u92 Z1644 92),Z2796,Z3886⟩,⟨Z946,Z2025,(R u57 Z2951 57),Z946⟩,⟨Z1199,(R u106 Z2361 106),Z3310,Z1199⟩⟩,⟨⟨Z334,Z1514,Z2648,Z3764⟩,⟨Z720,(R (R Z1814 u97 97) u100 100),(R Z2829 u53 53),Z3944⟩,⟨Z1002,(R u121 (R u106 Z2096 106) 121),(R u121 Z3039 121),Z1002⟩,⟨(R u57 Z1245 57),(R u63 Z2390 63),Z3418,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z449 65),Z1545,(R u36 Z2664 36),Z3823⟩,⟨Z793,Z1905,Z2908,Z4056⟩,⟨(R u21 Z1077 21),(R Z2217 u108 108),(R (R Z3155 u117 117) u127 127),(R u21 Z1077 21)⟩,⟨(R u92 Z1317 92),Z2435,Z3519,(R u92 Z1317 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1362 u28 28),(R Z2483 u108 108),Z3545⟩,⟨(R (R Z481 u12 12) u42 42),Z1554,Z2675,Z3829⟩,⟨Z813,(R u37 Z1913 37),(R u57 Z2918 57),Z4071⟩,⟨(R u21 Z1085 21),Z2222,(R Z3179 u64 64),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u92 Z1427 92),Z2566,Z3615⟩,⟨Z550,Z1596,Z2770,Z3874⟩,⟨Z924,(R u101 Z1988 101),(R u121 Z2938 121),Z4151⟩,⟨(R u85 Z1167 85),Z2339,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u85 Z1167 85)⟩⟩,⟨⟨Z179,(R u85 Z1493 85),Z2626,Z3724⟩,⟨Z671,Z1757,(R Z2803 u117 117),(R (R Z3922 u12 12) u76 76)⟩,⟨Z967,Z2046,(R u121 (R u106 Z2975 106) 121),Z967⟩,⟨Z1214,Z2369,Z3321,Z1214⟩⟩,⟨⟨Z402,Z1519,(R u36 Z2653 36),Z3780⟩,⟨Z749,(R u44 (R u36 Z1835 36) 44),(R (R Z2856 u117 117) u127 127),Z3979⟩,⟨(R u92 Z1017 92),(R (R u106 Z2165 106) u108 108),(R u92 Z3091 92),(R u92 Z1017 92)⟩,⟨(R u121 Z1271 121),(R u63 Z2401 63),Z3460,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1366 u28 28) u59 59),(R Z2487 u108 108),Z3568⟩,⟨Z502,(R u63 Z1560 63),Z2682,Z3837⟩,⟨Z823,(R u101 Z1936 101),(R u57 Z2926 57),Z4077⟩,⟨(R u85 Z1109 85),(R u37 Z2278 37),Z3187,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1435 92),Z2588,Z3619⟩,⟨Z556,Z1614,(R Z2777 u53 53),Z3879⟩,⟨(R Z930 u81 81),(R u101 Z1998 101),(R u121 Z2942 121),(R Z930 u81 81)⟩,⟨Z1182,Z2349,Z3303,Z1182⟩⟩,⟨⟨Z288,Z1504,Z2641,Z3752⟩,⟨Z687,(R u36 Z1771 36),Z2812,(R (R Z3930 u12 12) u76 76)⟩,⟨Z979,Z2053,(R u121 Z2979 121),Z979⟩,⟨Z1223,(R u106 Z2373 106),Z3328,Z1223⟩⟩,⟨⟨(R u1 Z411 1),Z1532,(R u36 Z2657 36),Z3787⟩,⟨Z774,(R u37 Z1875 37),(R Z2880 u64 64),Z4027⟩,⟨(R u21 Z1044 21),(R (R u106 Z2169 106) u108 108),(R u57 Z3111 57),(R u21 Z1044 21)⟩,⟨Z1288,Z2412,Z3505,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u92 Z1373 92),(R u121 Z2516 121),Z3575⟩,⟨(R Z506 u76 76),(R u63 Z1569 63),Z2691,Z3859⟩,⟨Z896,Z1958,(R u121 Z2930 121),Z4130⟩,⟨(R u21 Z1130 21),(R u101 Z2311 101),Z3205,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R Z1445 u76 76) 92),Z2592,Z3663⟩,⟨Z621,(R (R Z1631 u28 28) u64 64),Z2792,Z3883⟩,⟨Z943,(R u36 Z2017 36),(R u57 Z2947 57),Z943⟩,⟨Z1193,(R u106 Z2356 106),Z3307,Z1193⟩⟩,⟨⟨(R Z298 u69 69),Z1511,Z2645,Z3759⟩,⟨Z709,Z1810,(R u63 Z2823 63),(R (R Z3936 u12 12) u76 76)⟩,⟨(R Z983 u81 81),Z2064,(R u121 Z3027 121),(R Z983 u81 81)⟩,⟨Z1235,Z2382,Z3341,Z1235⟩⟩,⟨⟨(R u65 Z437 65),Z1542,(R u36 Z2661 36),Z3816⟩,⟨Z781,(R u101 Z1891 101),Z2887,Z4047⟩,⟨(R u85 Z1066 85),(R u44 Z2179 44),(R u121 Z3137 121),(R u85 Z1066 85)⟩,⟨(R Z1311 u28 28),Z2421,Z3512,(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u92 Z1421 92),Z2554,Z3593⟩,⟨Z529,Z1580,Z2765,Z3864⟩,⟨Z901,(R u37 Z1972 37),(R u121 Z2934 121),Z4137⟩,⟨(R u21 Z1142 21),(R u101 Z2322 101),Z3210,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1481 85),(R Z2615 u59 59),Z3670⟩,⟨Z647,Z1656,Z2797,(R (R Z3895 u12 12) u76 76)⟩,⟨Z954,(R u36 Z2028 36),(R u57 Z2953 57),Z954⟩,⟨Z1200,(R u106 Z2362 106),(R Z3314 u127 127),Z1200⟩⟩,⟨⟨Z335,Z1515,Z2649,Z3769⟩,⟨Z723,(R u36 Z1819 36),Z2838,Z3959⟩,⟨(R Z1011 u28 28),(R u121 (R u106 Z2100 106) 121),(R u121 Z3040 121),(R Z1011 u28 28)⟩,⟨(R u57 Z1248 57),(R u63 Z2392 63),Z3424,(R u57 Z1248 57)⟩⟩,⟨⟨Z455,Z1546,Z2665,Z3825⟩,⟨Z797,(R u37 Z1907 37),Z2909,Z4062⟩,⟨(R u21 Z1078 21),(R Z2218 u108 108),Z3158,(R u21 Z1078 21)⟩,⟨(R u92 Z1326 92),Z2439,Z3521,(R u92 Z1326 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
